import PO
import PWC_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# PWC:  Power_Control.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `PWC_0.po` .. `PWC_2.po`, its obligations
proved in `PWC_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Power_Control.i's state machine as `PO.Machine` sees it:  2 states, 1 of them complete,
  and 2 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `PWC_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace PWC

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Power_Control.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  remaining_btty_time : KerML.Root.Element
  Power_Control : Occurrence
  REMAINING_BATTERY_TIME : KerML.Root.Element
  iPCA_Assertions : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  Battery_Voltage : Occurrence
  BATTERY_VOLTAGE : KerML.Root.Element
  Battery_Current : Occurrence
  BATTERY_CURRENT : KerML.Root.Element
  Power_Voltage : Occurrence
  POWER_VOLTAGE : KerML.Root.Element
  Defective_Battery_Voltage : KerML.Root.Element
  iPCA_Properties : Occurrence
  Low_Battery_Voltage : KerML.Root.Element
  Minimum_Power_Voltage : KerML.Root.Element
  Maximum_Power_Voltage : KerML.Root.Element
  period_s : KerML.Root.Element
  Using_Battery_Power : Occurrence
  Remaining_Battery_Time : Occurrence
  Defective_Battery : Occurrence
  low_battery_warning : Occurrence
  voltage_oor : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Power_Control remaining_btty_time condNow) (Get
    iPCA_Assertions REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn Battery_Voltage itm value condNow)) (realOf (Get iPCA_Assertions BATTERY_VOLTAGE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn Battery_Current itm value
    condNow)) (realOf (Get iPCA_Assertions BATTERY_CURRENT condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn Power_Voltage itm value condNow)) (realOf (Get iPCA_Assertions
    POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Properties
    Defective_Battery_Voltage condNow)) (0.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    iPCA_Properties Low_Battery_Voltage condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get iPCA_Properties Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLEq.eq (realOf
    (Get iPCA_Properties Maximum_Power_Voltage condNow)) (6.0 : ℝ))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `bbc1`'s condition (its source's occurrence `o`). -/
def X_bbc1 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Power_Control e.period_s condNow)) condNow) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get e.Power_Control
    e.period_s u)) u))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `bbc1`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:bbc1» (e : Env) (a : Occurrence) : Prop :=
  True

open PWC_2.Power_Control.i in
section
theorem «tri:bbc1» (e : Env) (a : Occurrence) (h : «sem:bbc1» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

end

/-! ## Its state machine -/

inductive State | powerOn | run

inductive Trans
  | bbc0
  | bbc1

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .run => (fun _ => True)

def source : Trans → State
  | .bbc0 => .powerOn
  | .bbc1 => .run

def target : Trans → State
  | .bbc0 => .run
  | .bbc1 => .run

def condition (e : Env) : Trans → Occurrence → Condition
  | .bbc0, _ => (fun _ => True)
  | .bbc1, o => (X_bbc1 e o)

def complete : State → Prop
  | .powerOn => False
  | .run => True

def execution : State → Prop
  | .powerOn => True
  | .run => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .bbc0, _, _ => True
  | .bbc1, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bbc1» e eff

/-- Power_Control.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := assertion e
  invariant := (fun _ => True)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open PWC_2.Power_Control.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- bbc0:  powerOn -> run
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- bbc1:  run -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bbc1 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:bbc1» e eff hs (hc (hpre _ hP))

open PWC_2.Power_Control.i in
/-- Power_Control.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
  serban s hs t hM := by
    cases s
    · exact ⟨.bbc0, rfl, fun _ => trivial⟩
    · exact hs.elim

/-- **Power_Control.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem PWC_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0))) :
    Correct (machine e) r :=
  machine_correct _ (vcs e) r fun h0 => by
    obtain ⟨hs, ha⟩ := hinit h0
    show assertion e (r.state 0) _
    rw [hs]
    exact ha

end PWC
