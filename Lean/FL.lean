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

/-- `led1.1/W`:  << (I[[illuminate::itm::value,now]] = true implies HW_FAILED()) and (HW_FAILED() implies I[[illuminate::itm::value,now]] = true) >> -/
def «led1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.illuminate e.itm e.value condNow) trueItem → ∃ (t :
    Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem)))))) ((∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.TM_FAIL t) trueItem)))))) → Assert.DSLEq.eq (GetIn e.illuminate e.itm
    e.value condNow) trueItem)

/-- `led1.1/Q`:  << (I[[light::itm::value,now]] = true implies HW_FAILED()) and (HW_FAILED() implies I[[light::itm::value,now]] = true) >> -/
def «led1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.light e.itm e.value condNow) trueItem → ∃ (t :
    Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem)))))) ((∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.TM_FAIL t) trueItem)))))) → Assert.DSLEq.eq (GetIn e.light e.itm e.value
    condNow) trueItem)

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `led1.1`:  `assign light.itm.value := illuminate.itm.value { // BLESS light!(true) }` does. -/
def «sem:led1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«led1.1/W» e) (birth a) → («led1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `led1.2`:  `send light.itm via light` does. -/
def «sem:led1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«led1.1/Q» e) (birth a) → («led1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `led1`:  `first start; then assign light.itm.value := illuminate.itm.value { // BLESS ligh` does. -/
def «sem:led1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («led1.1/W» e) a a1 ∧ Carry («led1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:led1.1» e a1 ∧ «sem:led1.2» e a2

/-- What a performance `a` of `led2`:  `first start; then accept AadlEvent via stop { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:led2» (e : Env) (a : Occurrence) : Prop :=
  True

open FL_2.Failure_LED.i in
section
theorem «tri:led1.1» (e : Env) (a : Occurrence) (h : «sem:led1.1» e a) :
    Triple («led1.1/W» e) a («led1.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:led1.2» (e : Env) (a : Occurrence) (h : «sem:led1.2» e a) :
    Triple («led1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:led1» (e : Env) (a : Occurrence) (h : «sem:led1» e a) :
    Triple («led1.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:led2» (e : Env) (a : Occurrence) (h : «sem:led2» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:led1.2@led1.2» (e : Env) (a : Occurrence) (h : «sem:led1.2» e a) (hP : («led1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («led1.1/Q» e) (birth snd) :=
  ⟨a, hP⟩

theorem «out:led1.2@led1» (e : Env) (a : Occurrence) (h : «sem:led1» e a) (hP : («led1.1/W» e) (birth a)) :
    ∃ snd : Occurrence, («led1.1/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:led1.1» e a1 hs1 p1)
     exact «out:led1.2@led1.2» e a2 hs2 p2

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
  | .led1, _, a => ∃ eff : Occurrence, CarryTest («led1.1/W» e) a eff ∧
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
    have hpre : ∀ t, (machine e).pre Trans.led1 o t → («led1.1/W» e) t := fun t h => («led1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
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

/-! ## Its sends

Whenever a transition is taken in a run as above, each send in its effect (by succession and
fork) is performed:  via an event port, its event, with the port's guaranty, if it has one,
true when it starts;  via a data port, with the port's guaranties and value true when it
starts.  What a receiver connected to the port may assume (`PO.Composite`).
-/

open FL_2.Failure_LED.i in
/-- Whenever `led1` is taken, its send `led1.2` via `light` is performed, with `light`'s guaranties and value true when it starts. -/
theorem «sends:led1.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.led1) :
    ∃ snd : Occurrence, («led1.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FL_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.led1 (r.stateOcc i) t → («led1.1/W» e) t := fun t h => («led1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:led1.2@led1» e eff hs (hc (hpre _ hP))

end FL
