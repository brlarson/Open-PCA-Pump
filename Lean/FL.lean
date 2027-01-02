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

- `machine`:  Failure_LED.i's state machine as `PO.Machine` sees it:  4 states, 2 of them complete,
  and 4 transitions;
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
  POST_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  TM_FAIL : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  light : Occurrence
  stop : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  assume : ∀ condNow : Time,
    (interpAt (Assert.DSLCond.toCond illuminate) condNow → ∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions POST_FAIL
    t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions RAM_FAIL t) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions ROM_FAIL t) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions CPU_FAIL t) trueItem) (Assert.DSLEq.eq
    (Get iPCA_Assertions TM_FAIL t) trueItem))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << seconds(now) = 0 >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (seconds condNow) (0 : ℝ)

/-- `M_run`:  << I[[light::itm::value,now]] = false >> -/
def M_run (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.light e.itm e.value condNow) falseItem

/-- `M_lit`:  << I[[light::itm::value,now]] = true and HW_FAILED() >> -/
def M_lit (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.light e.itm e.value condNow) trueItem) (∃ (t :
    Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem))))))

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

/-- `led3`'s condition (its source's occurrence `o`). -/
def X_led3 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop e.incomingBuffer e.elements u))))

/-- `led0.1/W`:  << false = false >> -/
def «led0.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq falseItem falseItem

/-- `light/V`:  << I[[light::itm::value,now]] = true implies HW_FAILED() >> -/
def «light/V» (e : Env) : Condition := fun condNow =>
    (Assert.DSLEq.eq (GetIn e.light e.itm e.value condNow) trueItem → ∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem))))))

/-- `led1.1/Q`:  << HW_FAILED() >> -/
def «led1.1/Q» (e : Env) : Condition := fun condNow =>
    (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.TM_FAIL t) trueItem))))))

/-- `led1.2/W`:  << true = true and HW_FAILED() >> -/
def «led1.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq trueItem trueItem) (∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL
    t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t) trueItem))))))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `led0.1`:  `assign light.itm.value := false` does. -/
def «sem:led0.1» (e : Env) (a : Occurrence) : Prop :=
  ((«led0.1/W» e) (birth a) → (M_run e) (effectiveEnd a))

/-- What a performance `a` of `led0.2`:  `send light.itm via light` does. -/
def «sem:led0.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_run e) (birth a) → (M_run e) (effectiveEnd a))

/-- What a performance `a` of `led0`:  `first start; then assign light.itm.value := false { @Assert{k=AssertKind::post; ` does. -/
def «sem:led0» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_powerOn e) a a1 ∧ Carry (M_run e) a1 a2 ∧ CarryDone (M_run e) a2 a ∧
    «sem:led0.1» e a1 ∧ «sem:led0.2» e a2

/-- What a performance `a` of `led1.1`:  `accept AadlEvent via illuminate` does. -/
def «sem:led1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«led1.1/Q» e) (birth a) → («led1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `led1.2`:  `assign light.itm.value := true { // BLESS light!(true) }` does. -/
def «sem:led1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«led1.2/W» e) (birth a) → (M_lit e) (effectiveEnd a))

/-- What a performance `a` of `led1.3`:  `send light.itm via light` does. -/
def «sem:led1.3» (e : Env) (a : Occurrence) : Prop :=
  ((M_lit e) (birth a) → (M_lit e) (effectiveEnd a))

/-- What a performance `a` of `led1`:  `first start; then accept AadlEvent via illuminate { @Assert{k=AssertKind::post; ` does. -/
def «sem:led1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («led1.1/Q» e) a a1 ∧ Carry («led1.1/Q» e) a1 a2 ∧ Carry (M_lit e) a2 a3 ∧ CarryDone (M_lit e) a3 a ∧
    «sem:led1.1» e a1 ∧ «sem:led1.2» e a2 ∧ «sem:led1.3» e a3

/-- What a performance `a` of `led2`:  `first start; then accept AadlEvent via stop { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:led2» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `led3`:  `first start; then accept AadlEvent via stop { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:led3» (e : Env) (a : Occurrence) : Prop :=
  True

open FL_2.Failure_LED.i in
section
theorem «tri:led0.1» (e : Env) (a : Occurrence) (h : «sem:led0.1» e a) :
    Triple (M_powerOn e) a (M_run e) :=
  reduce_assignment h (fun t h => («led0.1.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:led0.2» (e : Env) (a : Occurrence) (h : «sem:led0.2» e a) :
    Triple (M_run e) a (M_run e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:led0» (e : Env) (a : Occurrence) (h : «sem:led0» e a) :
    Triple (M_powerOn e) a (M_run e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:led0.1» e a1 hs1)) hc1 («tri:led0.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:led1.1» (e : Env) (a : Occurrence) (h : «sem:led1.1» e a) :
    Triple («led1.1/Q» e) a («led1.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:led1.2» (e : Env) (a : Occurrence) (h : «sem:led1.2» e a) :
    Triple («led1.1/Q» e) a (M_lit e) :=
  reduce_assignment h (fun t h => («led1.2.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:led1.3» (e : Env) (a : Occurrence) (h : «sem:led1.3» e a) :
    Triple (M_lit e) a (M_lit e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:led1» (e : Env) (a : Occurrence) (h : «sem:led1» e a) :
    Triple («led1.1/Q» e) a (M_lit e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:led1.1» e a1 hs1)) hc1 («tri:led1.2» e a2 hs2)) hc2 («tri:led1.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:led2» (e : Env) (a : Occurrence) (h : «sem:led2» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:led3» (e : Env) (a : Occurrence) (h : «sem:led3» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:led0.2@led0.2» (e : Env) (a : Occurrence) (h : «sem:led0.2» e a) (hP : (M_run e) (birth a)) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) :=
  ⟨a, («led0.2.1» _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:led0.2@led0» (e : Env) (a : Occurrence) (h : «sem:led0» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:led0.1» e a1 hs1 p1)
     exact «out:led0.2@led0.2» e a2 hs2 p2

theorem «out:led1.3@led1.3» (e : Env) (a : Occurrence) (h : «sem:led1.3» e a) (hP : (M_lit e) (birth a)) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) :=
  ⟨a, («led1.3.1» _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:led1.3@led1» (e : Env) (a : Occurrence) (h : «sem:led1» e a) (hP : («led1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:led1.1» e a1 hs1 p1)
     have p3 := hc2 («tri:led1.2» e a2 hs2 p2)
     exact «out:led1.3@led1.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | powerOn | run | lit | done_

inductive Trans
  | led0
  | led1
  | led2
  | led3

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .run => (M_run e)
  | .lit => (M_lit e)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .led0 => .powerOn
  | .led1 => .run
  | .led2 => .run
  | .led3 => .lit

def target : Trans → State
  | .led0 => .run
  | .led1 => .lit
  | .led2 => .done_
  | .led3 => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .led0, _ => (fun _ => True)
  | .led1, o => (X_led1 e o)
  | .led2, o => (X_led2 e o)
  | .led3, o => (X_led3 e o)

def complete : State → Prop
  | .powerOn => False
  | .run => True
  | .lit => True
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .run => False
  | .lit => False
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .led0, _, a => ∃ eff : Occurrence, CarryTest (M_powerOn e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led0» e eff
  | .led1, _, a => ∃ eff : Occurrence, CarryTest («led1.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led1» e eff
  | .led2, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led2» e eff
  | .led3, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:led3» e eff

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
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led0 o t → (M_powerOn e) t := fun t h => h.1
    exact fun hP => he ▸ «tri:led0» e eff hs (hc (hpre _ hP))
  · -- led1:  run -> lit
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led1 o t → («led1.1/Q» e) t := fun t h => («led1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:led1» e eff hs (hc (hpre _ hP))
  · -- led2:  run -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led2 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:led2» e eff hs (hc (hpre _ hP))
  · -- led3:  lit -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.led3 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:led3» e eff hs (hc (hpre _ hP))

open FL_2.Failure_LED.i in
/-- Failure_LED.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · trivial
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.led0, rfl, fun _ => trivial⟩
    · exact hs.elim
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
/-- Whenever `led0` is taken, its send `led0.2` via `light` is performed, with `light`'s guaranties and value true when it starts. -/
theorem «sends:led0.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.led0) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FL_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.led0 (r.stateOcc i) t → (M_powerOn e) t := fun t h => h.1
  exact «out:led0.2@led0» e eff hs (hc (hpre _ hP))

open FL_2.Failure_LED.i in
/-- Whenever `led1` is taken, its send `led1.3` via `light` is performed, with `light`'s guaranties and value true when it starts. -/
theorem «sends:led1.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.led1) :
    ∃ snd : Occurrence, («light/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FL_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.led1 (r.stateOcc i) t → («led1.1/Q» e) t := fun t h => («led1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:led1.3@led1» e eff hs (hc (hpre _ hP))

end FL
