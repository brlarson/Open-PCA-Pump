import PO
import RVT_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# RVT:  Reservoir_Volume_Tracker.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `RVT_0.po` .. `RVT_2.po`, its obligations
proved in `RVT_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Reservoir_Volume_Tracker.i's state machine as `PO.Machine` sees it:  11 states, 4 of them complete,
  and 18 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `RVT_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace RVT

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Reservoir_Volume_Tracker.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  LOW_RESERVOIR : KerML.Root.Element
  iPCA_Assertions : Occurrence
  volume : KerML.Root.Element
  Reservoir_Volume_Tracker : Occurrence
  Low_Reservoir_Volume : KerML.Root.Element
  iPCA_Properties : Occurrence
  EMPTY_RESERVOIR : KerML.Root.Element
  Empty_Reservoir_Volume : KerML.Root.Element
  num_samples : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  upstream_flow_rate : Occurrence
  Period : ℝ
  UPSTREAM_FLOW_RATE : KerML.Root.Element
  PCA_Period : KerML.Root.Element
  myRx : KerML.Root.Element
  initial_volume : KerML.Root.Element
  vial_loaded : Occurrence
  period_s : KerML.Root.Element
  prescription : Occurrence
  low_reservoir : Occurrence
  empty_reservoir : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get Reservoir_Volume_Tracker volume condNow)) (realOf (Get
    iPCA_Properties Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Assertions EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    Reservoir_Volume_Tracker volume condNow)) (realOf (Get iPCA_Properties Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get Reservoir_Volume_Tracker
    num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn upstream_flow_rate itm
    value condNow)) ((fun (condNow : Time) => realOf (Get iPCA_Assertions UPSTREAM_FLOW_RATE
    condNow)) (ago Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    iPCA_Properties PCA_Period condNow)) (5e-3 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get iPCA_Properties Low_Reservoir_Volume condNow)) (1e-6 : ℝ)) (Assert.DSLEq.eq (realOf (Get
    iPCA_Properties Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_compare`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >> -/
def M_compare (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator (fun (s : ℕ)
    => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period condNow))

/-- `M_measure`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >> -/
def M_measure (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator (fun (s : ℕ)
    => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period condNow))

/-- `still_none`s guard. -/
def X_still_none (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `load`s guard. -/
def X_load (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem

/-- `take`s guard. -/
def X_take (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem

/-- `unload`s guard. -/
def X_unload (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `enough_left`s guard. -/
def X_enough_left (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))
    (1 / 36000000000 : ℝ)) (Assert.DSLLe.le (1e-6 : ℝ) (realOf (Get e.Reservoir_Volume_Tracker
    e.volume condNow)))

/-- `is_low`s guard. -/
def X_is_low (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ) (realOf (GetIn
    e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (1e-6 : ℝ))) (Assert.DSLLe.le (5e-7 : ℝ) (realOf
    (Get e.Reservoir_Volume_Tracker e.volume condNow)))

/-- `is_empty`s guard. -/
def X_is_empty (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ) (realOf (GetIn
    e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (1e-6 : ℝ))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (5e-7 : ℝ))

/-- `take_low`s guard. -/
def X_take_low (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem

/-- `unload_low`s guard. -/
def X_unload_low (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `still_low`s guard. -/
def X_still_low (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))
    (1 / 36000000000 : ℝ)) (Assert.DSLLe.le (5e-7 : ℝ) (realOf (Get e.Reservoir_Volume_Tracker
    e.volume condNow)))

/-- `low_is_empty`s guard. -/
def X_low_is_empty (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ) (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get e.Reservoir_Volume_Tracker e.volume
    condNow)) (5e-7 : ℝ))

/-- `still_empty`s guard. -/
def X_still_empty (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem

/-- `unload_empty`s guard. -/
def X_unload_empty (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `enough`'s assertion, a history, at the dispatch that leaves it:  AGED, each shift a period longer. -/
def D_enough (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator (fun (s : ℕ)
    => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))

/-- `each_enough`'s condition (its source's occurrence `o`). -/
def X_each_enough (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Reservoir_Volume_Tracker e.period_s condNow))
    condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get
    e.Reservoir_Volume_Tracker e.period_s u)) u))

/-- `low`'s assertion, a history, at the dispatch that leaves it:  AGED, each shift a period longer. -/
def D_low (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator (fun (s : ℕ)
    => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))

/-- `each_low`'s condition (its source's occurrence `o`). -/
def X_each_low (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Reservoir_Volume_Tracker e.period_s condNow))
    condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get
    e.Reservoir_Volume_Tracker e.period_s u)) u))

/-- `look/serban`:  << (not (I[[vial_loaded::itm::value,now]] = true)) or (I[[vial_loaded::itm::value,now]] = true) >> -/
def «look/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value
    condNow) trueItem)) (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `measure/serban`:  << (I[[vial_loaded::itm::value,now]] = true) or (not (I[[vial_loaded::itm::value,now]] = true)) >> -/
def «measure/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)
    (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem))

/-- `compare/serban`:  << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000)) or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001)) or (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001)) and (realOf(I[[Re ... >> -/
def «compare/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.upstream_flow_rate e.itm
    e.value condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLLe.le (1e-6 : ℝ) (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ) (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get e.Reservoir_Volume_Tracker e.volume
    condNow)) (1e-6 : ℝ))) (Assert.DSLLe.le (5e-7 : ℝ) (realOf (Get e.Reservoir_Volume_Tracker
    e.volume condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 /
    36000000000 : ℝ) (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (1e-6 : ℝ))) (Assert.DSLLt.lt (realOf
    (Get e.Reservoir_Volume_Tracker e.volume condNow)) (5e-7 : ℝ))))

/-- `compare_low/serban`:  << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000)) or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) or ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >> -/
def «compare_low/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.upstream_flow_rate e.itm
    e.value condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLLe.le (5e-7 : ℝ) (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 /
    36000000000 : ℝ) (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (5e-7 : ℝ)))

/-- `load/P`:  << I[[vial_loaded::itm::value,now]] = true >> -/
def «load/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem

/-- `load.1/Q`:  << I[[Reservoir_Volume_Tracker::myRx,now]] = I[[prescription::itm::value,now]] >> -/
def «load.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Reservoir_Volume_Tracker e.myRx condNow) (GetIn e.prescription e.itm
    e.value condNow)

/-- `load.1/W`:  << I[[prescription::itm::value,now]] = I[[prescription::itm::value,now]] >> -/
def «load.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (GetIn e.prescription e.itm e.value
    condNow)

/-- `load.2/Q`:  << I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >> -/
def «load.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Reservoir_Volume_Tracker e.num_samples condNow) (0 : Set Item)

/-- `load.2/W`:  << 0 = 0 >> -/
def «load.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (0 : ℕ) (0 : ℕ)

/-- `load.3/W`:  << ((realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) - (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) = realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) - (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that (realOf(I[[iPCA_Assertio ... >> -/
def «load.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) -
    realOf (GetIn e.upstream_flow_rate e.itm e.value condNow) * (5e-3 : ℝ)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator (fun (s : ℕ)
    => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period condNow))

/-- `take/P`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) and (I[[vial_loaded::itm::value,now]] = true) >> -/
def «take/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow))
    (realOf (GetIn e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))) (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)

/-- `take.1/Q`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >> -/
def «take.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow) + (1 : ℕ))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))

/-- `take.1/W`:  << ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) - (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) = realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) - (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1) that (realOf(I[[iPCA_Assertions::UPST ... >> -/
def «take.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow) - realOf (GetIn
    e.upstream_flow_rate e.itm e.value condNow) * (5e-3 : ℝ)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow) + (1 : ℕ))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))

/-- `take.2/W`:  << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) = realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) - (sumof s~Nat in 0 .. valNat((I[[Reservoir_Volume_Tracker::num_samples,now]] + 1)) that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties ... >> -/
def «take.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow)) (realOf (GetIn
    e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow + (1 : Set
    Item)))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get
    e.iPCA_Properties e.PCA_Period condNow))

/-- `is_low/P`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >> -/
def «is_low/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow))
    (realOf (GetIn e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ)
    (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (1e-6 : ℝ))) (Assert.DSLLe.le (5e-7 : ℝ) (realOf
    (Get e.Reservoir_Volume_Tracker e.volume condNow))))

/-- `low_reservoir/M`:  << I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >> -/
def «low_reservoir/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem

/-- `is_empty/P`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >> -/
def «is_empty/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow))
    (realOf (GetIn e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ)
    (realOf (GetIn e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (1e-6 : ℝ))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (5e-7 : ℝ)))

/-- `is_empty.1/Q`:  << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >> -/
def «is_empty.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem

/-- `low_is_empty/P`:  << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000)) and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >> -/
def «low_is_empty/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Reservoir_Volume_Tracker e.volume condNow))
    (realOf (GetIn e.Reservoir_Volume_Tracker e.myRx e.initial_volume condNow) - (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.Reservoir_Volume_Tracker e.num_samples condNow))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s) * realOf (Get e.iPCA_Properties e.PCA_Period
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (1 / 36000000000 : ℝ) (realOf (GetIn
    e.upstream_flow_rate e.itm e.value condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Reservoir_Volume_Tracker e.volume condNow)) (5e-7 : ℝ)))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `load.1`:  `assign myRx := prescription.itm.value` does. -/
def «sem:load.1» (e : Env) (a : Occurrence) : Prop :=
  ((«load.1/W» e) (birth a) → («load.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `load.2`:  `assign num_samples := 0` does. -/
def «sem:load.2» (e : Env) (a : Occurrence) : Prop :=
  ((«load.2/W» e) (birth a) → («load.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `load.3`:  `assign volume := myRx.initial_volume - upstream_flow_rate.itm.value * iPCA_Prope` does. -/
def «sem:load.3» (e : Env) (a : Occurrence) : Prop :=
  ((«load.3/W» e) (birth a) → (M_compare e) (effectiveEnd a))

/-- What a performance `a` of `load`:  `first start; then assign myRx := prescription.itm.value { @Assert{k=AssertKind::` does. -/
def «sem:load» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («load/P» e) a a1 ∧ Carry («load.1/Q» e) a1 a2 ∧ Carry («load.2/Q» e) a2 a3 ∧ CarryDone (M_compare e) a3 a ∧
    «sem:load.1» e a1 ∧ «sem:load.2» e a2 ∧ «sem:load.3» e a3

/-- What a performance `a` of `take.1`:  `assign volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Pe` does. -/
def «sem:take.1» (e : Env) (a : Occurrence) : Prop :=
  ((«take.1/W» e) (birth a) → («take.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `take.2`:  `assign num_samples := num_samples + 1` does. -/
def «sem:take.2» (e : Env) (a : Occurrence) : Prop :=
  ((«take.2/W» e) (birth a) → (M_compare e) (effectiveEnd a))

/-- What a performance `a` of `take`:  `first start; then assign volume := volume - upstream_flow_rate.itm.value * iPCA_` does. -/
def «sem:take» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («take/P» e) a a1 ∧ Carry («take.1/Q» e) a1 a2 ∧ CarryDone (M_compare e) a2 a ∧
    «sem:take.1» e a1 ∧ «sem:take.2» e a2

/-- What a performance `a` of `is_low.1`:  `send new AadlEvent() via low_reservoir` does. -/
def «sem:is_low.1» (e : Env) (a : Occurrence) : Prop :=
  ((«is_low/P» e) (birth a) → («is_low/P» e) (effectiveEnd a)) ∧ Occurs e.low_reservoir (effectiveEnd a)

/-- What a performance `a` of `is_low`:  `first start; then send new AadlEvent() via low_reservoir { @Assert{k=AssertKind:` does. -/
def «sem:is_low» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («is_low/P» e) a a1 ∧ CarryDone (M_compare e) a1 a ∧
    «sem:is_low.1» e a1

/-- What a performance `a` of `is_empty.1`:  `send new AadlEvent() via empty_reservoir` does. -/
def «sem:is_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«is_empty/P» e) (birth a) → («is_empty/P» e) (effectiveEnd a)) ∧ Occurs e.empty_reservoir (effectiveEnd a)

/-- What a performance `a` of `is_empty`:  `first start; then send new AadlEvent() via empty_reservoir { @Assert{k=AssertKin` does. -/
def «sem:is_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («is_empty/P» e) a a1 ∧ CarryDone («is_empty.1/Q» e) a1 a ∧
    «sem:is_empty.1» e a1

/-- What a performance `a` of `take_low.1`:  `assign volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Pe` does. -/
def «sem:take_low.1» (e : Env) (a : Occurrence) : Prop :=
  ((«take.1/W» e) (birth a) → («take.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `take_low.2`:  `assign num_samples := num_samples + 1` does. -/
def «sem:take_low.2» (e : Env) (a : Occurrence) : Prop :=
  ((«take.2/W» e) (birth a) → (M_compare e) (effectiveEnd a))

/-- What a performance `a` of `take_low`:  `first start; then assign volume := volume - upstream_flow_rate.itm.value * iPCA_` does. -/
def «sem:take_low» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («take/P» e) a a1 ∧ Carry («take.1/Q» e) a1 a2 ∧ CarryDone (M_compare e) a2 a ∧
    «sem:take_low.1» e a1 ∧ «sem:take_low.2» e a2

/-- What a performance `a` of `low_is_empty.1`:  `send new AadlEvent() via empty_reservoir` does. -/
def «sem:low_is_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«low_is_empty/P» e) (birth a) → («low_is_empty/P» e) (effectiveEnd a)) ∧ Occurs e.empty_reservoir (effectiveEnd a)

/-- What a performance `a` of `low_is_empty`:  `first start; then send new AadlEvent() via empty_reservoir { @Assert{k=AssertKin` does. -/
def «sem:low_is_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («low_is_empty/P» e) a a1 ∧ CarryDone («is_empty.1/Q» e) a1 a ∧
    «sem:low_is_empty.1» e a1

open RVT_2.Reservoir_Volume_Tracker.i in
section
theorem «tri:load.1» (e : Env) (a : Occurrence) (h : «sem:load.1» e a) :
    Triple («load/P» e) a («load.1/Q» e) :=
  reduce_assignment h (fun t h => («load.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:load.2» (e : Env) (a : Occurrence) (h : «sem:load.2» e a) :
    Triple («load.1/Q» e) a («load.2/Q» e) :=
  reduce_assignment h (fun t h => («load.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:load.3» (e : Env) (a : Occurrence) (h : «sem:load.3» e a) :
    Triple («load.2/Q» e) a (M_compare e) :=
  reduce_assignment h (fun t h => («load.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:load» (e : Env) (a : Occurrence) (h : «sem:load» e a) :
    Triple («load/P» e) a (M_compare e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:load.1» e a1 hs1)) hc1 («tri:load.2» e a2 hs2)) hc2 («tri:load.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:take.1» (e : Env) (a : Occurrence) (h : «sem:take.1» e a) :
    Triple («take/P» e) a («take.1/Q» e) :=
  reduce_assignment h (fun t h => («take.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:take.2» (e : Env) (a : Occurrence) (h : «sem:take.2» e a) :
    Triple («take.1/Q» e) a (M_compare e) :=
  reduce_assignment h (fun t h => («take.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:take» (e : Env) (a : Occurrence) (h : «sem:take» e a) :
    Triple («take/P» e) a (M_compare e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:take.1» e a1 hs1)) hc1 («tri:take.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:is_low.1» (e : Env) (a : Occurrence) (h : «sem:is_low.1» e a) :
    Triple («is_low/P» e) a (M_compare e) :=
  (reduce_send_event_port (M := («is_low/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («is_low.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:is_low» (e : Env) (a : Occurrence) (h : «sem:is_low» e a) :
    Triple («is_low/P» e) a (M_compare e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:is_low.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:is_empty.1» (e : Env) (a : Occurrence) (h : «sem:is_empty.1» e a) :
    Triple («is_empty/P» e) a («is_empty.1/Q» e) :=
  (reduce_send_event_port (M := («is_empty/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («is_empty.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:is_empty» (e : Env) (a : Occurrence) (h : «sem:is_empty» e a) :
    Triple («is_empty/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:take_low.1» (e : Env) (a : Occurrence) (h : «sem:take_low.1» e a) :
    Triple («take/P» e) a («take.1/Q» e) :=
  reduce_assignment h (fun t h => («take_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:take_low.2» (e : Env) (a : Occurrence) (h : «sem:take_low.2» e a) :
    Triple («take.1/Q» e) a (M_compare e) :=
  reduce_assignment h (fun t h => («take_low.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:take_low» (e : Env) (a : Occurrence) (h : «sem:take_low» e a) :
    Triple («take/P» e) a (M_compare e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:take_low.1» e a1 hs1)) hc1 («tri:take_low.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:low_is_empty.1» (e : Env) (a : Occurrence) (h : «sem:low_is_empty.1» e a) :
    Triple («low_is_empty/P» e) a («is_empty.1/Q» e) :=
  (reduce_send_event_port (M := («low_is_empty/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («low_is_empty.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:low_is_empty» (e : Env) (a : Occurrence) (h : «sem:low_is_empty» e a) :
    Triple («low_is_empty/P» e) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:is_low.1@is_low.1» (e : Env) (a : Occurrence) (h : «sem:is_low.1» e a) (hP : («is_low/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.low_reservoir (effectiveEnd snd) ∧ («low_reservoir/M» e) (birth snd) :=
  ⟨a, h.2, («is_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:is_low.1@is_low» (e : Env) (a : Occurrence) (h : «sem:is_low» e a) (hP : («is_low/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.low_reservoir (effectiveEnd snd) ∧ («low_reservoir/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:is_low.1@is_low.1» e a1 hs1 p1

theorem «out:is_empty.1@is_empty.1» (e : Env) (a : Occurrence) (h : «sem:is_empty.1» e a) (hP : («is_empty/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) :=
  ⟨a, h.2, («is_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:is_empty.1@is_empty» (e : Env) (a : Occurrence) (h : «sem:is_empty» e a) (hP : («is_empty/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:is_empty.1@is_empty.1» e a1 hs1 p1

theorem «out:low_is_empty.1@low_is_empty.1» (e : Env) (a : Occurrence) (h : «sem:low_is_empty.1» e a) (hP : («low_is_empty/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) :=
  ⟨a, h.2, («low_is_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:low_is_empty.1@low_is_empty» (e : Env) (a : Occurrence) (h : «sem:low_is_empty» e a) (hP : («low_is_empty/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:low_is_empty.1@low_is_empty.1» e a1 hs1 p1

end

/-! ## Its state machine -/

inductive State | powerOn | no_vial | look | compare | enough | measure | low | empty_ | measure_low | compare_low | look_empty

inductive Trans
  | begin
  | each_no_vial
  | still_none
  | load
  | each_enough
  | take
  | unload
  | enough_left
  | is_low
  | is_empty
  | each_low
  | take_low
  | unload_low
  | still_low
  | low_is_empty
  | each_empty
  | still_empty
  | unload_empty

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .no_vial => (fun _ => True)
  | .look => (fun _ => True)
  | .compare => (M_compare e)
  | .enough => (M_compare e)
  | .measure => (M_measure e)
  | .low => (M_compare e)
  | .empty_ => (fun _ => True)
  | .measure_low => (M_measure e)
  | .compare_low => (M_compare e)
  | .look_empty => (fun _ => True)

/-- What holds of a state when a transition leaving it is taken:  its assertion, but AGED for a
history, which held at the state's entry, a period before. -/
def dispatch (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .no_vial => (fun _ => True)
  | .look => (fun _ => True)
  | .compare => (M_compare e)
  | .enough => (D_enough e)
  | .measure => (M_measure e)
  | .low => (D_low e)
  | .empty_ => (fun _ => True)
  | .measure_low => (M_measure e)
  | .compare_low => (M_compare e)
  | .look_empty => (fun _ => True)

def source : Trans → State
  | .begin => .powerOn
  | .each_no_vial => .no_vial
  | .still_none => .look
  | .load => .look
  | .each_enough => .enough
  | .take => .measure
  | .unload => .measure
  | .enough_left => .compare
  | .is_low => .compare
  | .is_empty => .compare
  | .each_low => .low
  | .take_low => .measure_low
  | .unload_low => .measure_low
  | .still_low => .compare_low
  | .low_is_empty => .compare_low
  | .each_empty => .empty_
  | .still_empty => .look_empty
  | .unload_empty => .look_empty

def target : Trans → State
  | .begin => .no_vial
  | .each_no_vial => .look
  | .still_none => .no_vial
  | .load => .compare
  | .each_enough => .measure
  | .take => .compare
  | .unload => .no_vial
  | .enough_left => .enough
  | .is_low => .low
  | .is_empty => .empty_
  | .each_low => .measure_low
  | .take_low => .compare_low
  | .unload_low => .no_vial
  | .still_low => .low
  | .low_is_empty => .empty_
  | .each_empty => .look_empty
  | .still_empty => .empty_
  | .unload_empty => .no_vial

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .each_no_vial, _ => (fun _ => True)
  | .still_none, _ => (X_still_none e)
  | .load, _ => (X_load e)
  | .each_enough, o => (X_each_enough e o)
  | .take, _ => (X_take e)
  | .unload, _ => (X_unload e)
  | .enough_left, _ => (X_enough_left e)
  | .is_low, _ => (X_is_low e)
  | .is_empty, _ => (X_is_empty e)
  | .each_low, o => (X_each_low e o)
  | .take_low, _ => (X_take_low e)
  | .unload_low, _ => (X_unload_low e)
  | .still_low, _ => (X_still_low e)
  | .low_is_empty, _ => (X_low_is_empty e)
  | .each_empty, _ => (fun _ => True)
  | .still_empty, _ => (X_still_empty e)
  | .unload_empty, _ => (X_unload_empty e)

def complete : State → Prop
  | .powerOn => False
  | .no_vial => True
  | .look => False
  | .compare => False
  | .enough => True
  | .measure => False
  | .low => True
  | .empty_ => True
  | .measure_low => False
  | .compare_low => False
  | .look_empty => False

def execution : State → Prop
  | .powerOn => True
  | .no_vial => False
  | .look => True
  | .compare => True
  | .enough => False
  | .measure => True
  | .low => False
  | .empty_ => False
  | .measure_low => True
  | .compare_low => True
  | .look_empty => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, _ => True
  | .each_no_vial, _, _ => True
  | .still_none, _, _ => True
  | .load, _, a => ∃ eff : Occurrence, CarryTest («load/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:load» e eff
  | .each_enough, _, a => (M_measure e) (birth a) → (M_measure e) (effectiveEnd a)
  | .take, _, a => ∃ eff : Occurrence, CarryTest («take/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:take» e eff
  | .unload, _, _ => True
  | .enough_left, _, a => (M_compare e) (birth a) → (M_compare e) (effectiveEnd a)
  | .is_low, _, a => ∃ eff : Occurrence, CarryTest («is_low/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:is_low» e eff
  | .is_empty, _, a => ∃ eff : Occurrence, CarryTest («is_empty/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:is_empty» e eff
  | .each_low, _, a => (M_measure e) (birth a) → (M_measure e) (effectiveEnd a)
  | .take_low, _, a => ∃ eff : Occurrence, CarryTest («take/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:take_low» e eff
  | .unload_low, _, _ => True
  | .still_low, _, a => (M_compare e) (birth a) → (M_compare e) (effectiveEnd a)
  | .low_is_empty, _, a => ∃ eff : Occurrence, CarryTest («low_is_empty/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:low_is_empty» e eff
  | .each_empty, _, _ => True
  | .still_empty, _, _ => True
  | .unload_empty, _, _ => True

/-- Reservoir_Volume_Tracker.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := dispatch e
  invariant := (fun _ => True)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open RVT_2.Reservoir_Volume_Tracker.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> no_vial
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- each_no_vial:  no_vial -> look
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- still_none:  look -> no_vial
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- load:  look -> compare
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.load o t → («load/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:load» e eff hs (hc (hpre _ hP))
  · -- each_enough:  enough -> measure
    exact triple_no_effect hp (fun t h => (each_enough _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- take:  measure -> compare
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.take o t → («take/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:take» e eff hs (hc (hpre _ hP))
  · -- unload:  measure -> no_vial
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- enough_left:  compare -> enough
    exact triple_no_effect hp (fun t h => (enough_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- is_low:  compare -> low
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.is_low o t → («is_low/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:is_low» e eff hs (hc (hpre _ hP))
  · -- is_empty:  compare -> empty_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.is_empty o t → («is_empty/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:is_empty» e eff hs (hc (hpre _ hP))
  · -- each_low:  low -> measure_low
    exact triple_no_effect hp (fun t h => (each_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- take_low:  measure_low -> compare_low
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.take_low o t → («take/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:take_low» e eff hs (hc (hpre _ hP))
  · -- unload_low:  measure_low -> no_vial
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- still_low:  compare_low -> low
    exact triple_no_effect hp (fun t h => (still_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- low_is_empty:  compare_low -> empty_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.low_is_empty o t → («low_is_empty/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:low_is_empty» e eff hs (hc (hpre _ hP))
  · -- each_empty:  empty_ -> look_empty
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- still_empty:  look_empty -> empty_
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- unload_empty:  look_empty -> no_vial
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)

open RVT_2.Reservoir_Volume_Tracker.i in
/-- Reservoir_Volume_Tracker.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · trivial
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («look/serban» e) t := (look_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.still_none, rfl, fun _ => h⟩
      · exact ⟨.load, rfl, fun _ => h⟩
    · have h : («compare/serban» e) t := (compare_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.enough_left, rfl, fun _ => h⟩
      · exact ⟨.is_low, rfl, fun _ => h⟩
      · exact ⟨.is_empty, rfl, fun _ => h⟩
    · exact hs.elim
    · have h : («measure/serban» e) t := (measure_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.take, rfl, fun _ => h⟩
      · exact ⟨.unload, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · have h : («measure/serban» e) t := (measure_low_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.take_low, rfl, fun _ => h⟩
      · exact ⟨.unload_low, rfl, fun _ => h⟩
    · have h : («compare_low/serban» e) t := (compare_low_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.still_low, rfl, fun _ => h⟩
      · exact ⟨.low_is_empty, rfl, fun _ => h⟩
    · have h : («measure/serban» e) t := (look_empty_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.still_empty, rfl, fun _ => h⟩
      · exact ⟨.unload_empty, rfl, fun _ => h⟩

/-- **Reservoir_Volume_Tracker.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem RVT_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0))) :
    Correct (machine e) r :=
  machine_correct _ (vcs e) r fun h0 => by
    obtain ⟨hs, ha⟩ := hinit h0
    show dispatch e (r.state 0) _
    rw [hs]
    exact ha

/-! ## Its sends

Whenever a transition is taken in a run as above, each send in its effect (by succession and
fork) is performed:  via an event port, its event, with the port's guaranty, if it has one,
true when it starts;  via a data port, with the port's guaranties and value true when it
starts.  What a receiver connected to the port may assume (`PO.Composite`).
-/

open RVT_2.Reservoir_Volume_Tracker.i in
/-- Whenever `is_low` is taken, its send `is_low.1` via `low_reservoir` is performed, with `low_reservoir`'s guaranty true when it starts. -/
theorem «sends:is_low.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.is_low) :
    ∃ snd : Occurrence, Occurs e.low_reservoir (effectiveEnd snd) ∧ («low_reservoir/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (RVT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.is_low (r.stateOcc i) t → («is_low/P» e) t := fun t h => h
  exact «out:is_low.1@is_low» e eff hs (hc (hpre _ hP))

open RVT_2.Reservoir_Volume_Tracker.i in
/-- Whenever `is_empty` is taken, its send `is_empty.1` via `empty_reservoir` is performed, with `empty_reservoir`'s guaranty true when it starts. -/
theorem «sends:is_empty.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.is_empty) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (RVT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.is_empty (r.stateOcc i) t → («is_empty/P» e) t := fun t h => h
  exact «out:is_empty.1@is_empty» e eff hs (hc (hpre _ hP))

open RVT_2.Reservoir_Volume_Tracker.i in
/-- Whenever `low_is_empty` is taken, its send `low_is_empty.1` via `empty_reservoir` is performed, with `empty_reservoir`'s guaranty true when it starts. -/
theorem «sends:low_is_empty.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.low_is_empty) :
    ∃ snd : Occurrence, Occurs e.empty_reservoir (effectiveEnd snd) ∧ («is_empty.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (RVT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.low_is_empty (r.stateOcc i) t → («low_is_empty/P» e) t := fun t h => h
  exact «out:low_is_empty.1@low_is_empty» e eff hs (hc (hpre _ hP))

end RVT
