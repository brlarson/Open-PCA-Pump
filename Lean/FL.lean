import PO
import FL_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# FL:  Failure_LED.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `FL_0.po` .. `FL_2.po`, its obligations
proved in `FL_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Failure_LED.i's state machine as `PO.Machine` sees it:  3 states, 1 of them complete,
  and 3 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `FL_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace FL

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Failure_LED.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  illuminate : Occurrence
  stop : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  POST_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  TM_FAIL : KerML.Root.Element
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  light : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn illuminate itm value condNow) trueItem → ∃ (t :
    Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions ROM_FAIL t)
    trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions CPU_FAIL t) trueItem)
    (Assert.DSLEq.eq (Get iPCA_Assertions TM_FAIL t) trueItem)))))) ((∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions ROM_FAIL t)
    trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions CPU_FAIL t) trueItem)
    (Assert.DSLEq.eq (Get iPCA_Assertions TM_FAIL t) trueItem)))))) → Assert.DSLEq.eq (GetIn
    illuminate itm value condNow) trueItem)

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `led1`'s condition (its source's occurrence `o`). -/
def X_led1 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.illuminate) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.illuminate e.incomingBuffer e.elements condNow))) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.illuminate) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.illuminate e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop
    e.incomingBuffer e.elements u)))))

/-- `led2`'s condition (its source's occurrence `o`). -/
def X_led2 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.illuminate) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.illuminate
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop e.incomingBuffer e.elements u)))))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `led1`:  `first start; then assign light.itm.value := illuminate.itm.value { // BLESS ligh` does. -/
def «sem:led1» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `led2`:  `first start; then accept AadlEvent via stop { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:led2» (e : Env) (a : Occurrence) : Prop :=
  True

open FL_2.Failure_LED.i in
section
theorem «tri:led1» (e : Env) (a : Occurrence) (h : «sem:led1» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:led2» (e : Env) (a : Occurrence) (h : «sem:led2» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

end

/-! ## Its state machine -/

inductive State | powerOn | run | done_

inductive Trans
  | led0
  | led1
  | led2

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .run => (fun _ => True)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .led0 => .powerOn
  | .led1 => .run
  | .led2 => .run

def target : Trans → State
  | .led0 => .run
  | .led1 => .run
  | .led2 => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .led0, _ => (fun _ => True)
  | .led1, o => (X_led1 e o)
  | .led2, o => (X_led2 e o)

def complete : State → Prop
  | .powerOn => False
  | .run => True
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .run => False
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .led0, _, _ => True
  | .led1, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led1» e eff
  | .led2, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led2» e eff

/-- Failure_LED.i's state machine as `PO.Machine` sees it. -/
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

open FL_2.Failure_LED.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- led0:  powerOn -> run
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- led1:  run -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led1 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:led1» e eff hs (hc (hpre _ hP))
  · -- led2:  run -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led2 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:led2» e eff hs (hc (hpre _ hP))

open FL_2.Failure_LED.i in
/-- Failure_LED.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.led0, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim

/-- **Failure_LED.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem FL_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0))) :
    Correct (machine e) r :=
  machine_correct _ (vcs e) r fun h0 => by
    obtain ⟨hs, ha⟩ := hinit h0
    show assertion e (r.state 0) _
    rw [hs]
    exact ha

end FL
