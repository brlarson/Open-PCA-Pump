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
  Power_Failure_Voltage : KerML.Root.Element
  period_s : KerML.Root.Element
  Using_Battery_Power : Occurrence
  Remaining_Battery_Time : Occurrence
  Defective_Battery : Occurrence
  low_battery_warning : Occurrence
  voltage_oor : Occurrence
  supply_failure : Occurrence
  no_power : Occurrence
  battery_backup : Occurrence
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
    (realOf (Get iPCA_Properties Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get iPCA_Properties Maximum_Power_Voltage condNow)) (6.0 : ℝ))
    (Assert.DSLEq.eq (realOf (Get iPCA_Properties Power_Failure_Voltage condNow)) (1.0 : ℝ)))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `bbc1`'s condition (its source's occurrence `o`). -/
def X_bbc1 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Power_Control e.period_s condNow)) condNow) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get e.Power_Control
    e.period_s u)) u))

/-- `bbc1.7.1`'s test. -/
def «bbc1.7.1/B» (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (0.0 : ℝ) (realOf (GetIn e.Battery_Current e.itm e.value condNow))

/-- `bbc1.7.1.1/W`:  << (true = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies true = true) >> -/
def «bbc1.7.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq trueItem trueItem → Assert.DSLLt.lt (0 : ℕ) (realOf (Get
    e.iPCA_Assertions e.BATTERY_CURRENT condNow))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get
    e.iPCA_Assertions e.BATTERY_CURRENT condNow)) → Assert.DSLEq.eq trueItem trueItem)

/-- `bbc1.7.1.2/W`:  << (false = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies false = true) >> -/
def «bbc1.7.1.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq falseItem trueItem → Assert.DSLLt.lt (0 : ℕ) (realOf (Get
    e.iPCA_Assertions e.BATTERY_CURRENT condNow))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get
    e.iPCA_Assertions e.BATTERY_CURRENT condNow)) → Assert.DSLEq.eq falseItem trueItem)

/-- `bbc1.7.1`:  the precondition of the branch its test selects, at the dispatch -/
def «bbc1.7.1/IfPre» (e : Env) : Condition :=
  fun t => ((«bbc1.7.1/B» e) t ∧ («bbc1.7.1.1/W» e) t) ∨ (¬ («bbc1.7.1/B» e) t ∧ («bbc1.7.1.2/W» e) t)

/-- `bbc1.8/Q`:  << AXIOM_RBT() >> -/
def «bbc1.8/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Power_Control e.remaining_btty_time condNow) (Get e.iPCA_Assertions
    e.REMAINING_BATTERY_TIME condNow)

/-- `bbc1`:  its branches' preconditions, at the dispatch -/
def «bbc1/Front» (e : Env) : Condition :=
  fun t => (fun _ => True) t ∧ (fun _ => True) t ∧ (fun _ => True) t ∧ (fun _ => True) t ∧ (fun _ => True) t ∧ (fun _ => True) t ∧ («bbc1.7.1/IfPre» e) t ∧ («bbc1.8/Q» e) t

/-- `bbc1.7.1/Q`:  << (I[[Using_Battery_Power::itm::value,now]] = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies I[[Using_Battery_Power::itm::value,now]] = true) >> -/
def «bbc1.7.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Using_Battery_Power e.itm e.value condNow) trueItem
    → Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow)))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow)) →
    Assert.DSLEq.eq (GetIn e.Using_Battery_Power e.itm e.value condNow) trueItem)

/-- `bbc1.9.1/Q`:  << realOf(I[[Remaining_Battery_Time::itm::value,now]]) = realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >> -/
def «bbc1.9.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.Remaining_Battery_Time e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow))

/-- `bbc1.9.1/W`:  << realOf(I[[Power_Control::remaining_btty_time,now]]) = realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >> -/
def «bbc1.9.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (Get e.Power_Control e.remaining_btty_time condNow)) (realOf (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `bbc1.1`:  `first start; then if Battery_Voltage.itm.value < iPCA_Properties::Defective_Batt` does. -/
def «sem:bbc1.1» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.2`:  `first start; then if Battery_Voltage.itm.value < iPCA_Properties::Low_Battery_Vo` does. -/
def «sem:bbc1.2» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.3`:  `first start; then if Power_Voltage.itm.value < iPCA_Properties::Minimum_Power_Vo` does. -/
def «sem:bbc1.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.4`:  `first start; then if Power_Voltage.itm.value < iPCA_Properties::Power_Failure_Vo` does. -/
def «sem:bbc1.4» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.5`:  `first start; then if Battery_Voltage.itm.value < iPCA_Properties::Defective_Batt` does. -/
def «sem:bbc1.5» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.6`:  `first start; then if Battery_Current.itm.value > 0.0 [SI::A] { send new AadlEven` does. -/
def «sem:bbc1.6» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbc1.7.1.1`:  `assign Using_Battery_Power.itm.value := true` does. -/
def «sem:bbc1.7.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bbc1.7.1.1/W» e) (birth a) → («bbc1.7.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bbc1.7.1.2`:  `assign Using_Battery_Power.itm.value := false` does. -/
def «sem:bbc1.7.1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bbc1.7.1.2/W» e) (birth a) → («bbc1.7.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bbc1.7.1`:  `if Battery_Current.itm.value > 0.0 [SI::A] { assign Using_Battery_Power.itm.valu` does. -/
def «sem:bbc1.7.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ th el : Occurrence, IfThenElseSemantics («bbc1.7.1/B» e) a th el ∧ CarryTest («bbc1.7.1.1/W» e) a th ∧
    CarryTest («bbc1.7.1.2/W» e) a el ∧ «sem:bbc1.7.1.1» e th ∧ «sem:bbc1.7.1.2» e el

/-- What a performance `a` of `bbc1.7.2`:  `send Using_Battery_Power.itm via Using_Battery_Power` does. -/
def «sem:bbc1.7.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bbc1.7.1/Q» e) (birth a) → («bbc1.7.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bbc1.7`:  `first start; then if Battery_Current.itm.value > 0.0 [SI::A] { assign Using_Batt` does. -/
def «sem:bbc1.7» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («bbc1.7.1/IfPre» e) a a1 ∧ Carry («bbc1.7.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:bbc1.7.1» e a1 ∧ «sem:bbc1.7.2» e a2

/-- What a performance `a` of `bbc1.9.1`:  `assign Remaining_Battery_Time.itm.value := remaining_btty_time` does. -/
def «sem:bbc1.9.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bbc1.9.1/W» e) (birth a) → («bbc1.9.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bbc1.9.2`:  `send Remaining_Battery_Time.itm via Remaining_Battery_Time` does. -/
def «sem:bbc1.9.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bbc1.9.1/Q» e) (birth a) → («bbc1.9.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bbc1.9`:  `// fudge calculation of remaining battery time first start; then assign Remainin` does. -/
def «sem:bbc1.9» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («bbc1.8/Q» e) a a1 ∧ Carry («bbc1.9.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:bbc1.9.1» e a1 ∧ «sem:bbc1.9.2» e a2

/-- What a performance `a` of `bbc1`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:bbc1» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 b5 b6 b7 b8 : Occurrence,
    CarryBranch (fun _ => True) a b1 ∧ CarryFrame (fun _ => True) b1 a ∧ CarryBranch (fun _ => True) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch (fun _ => True) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryBranch (fun _ => True) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryBranch (fun _ => True) a b5 ∧ CarryFrame (fun _ => True) b5 a ∧ CarryBranch (fun _ => True) a b6 ∧ CarryFrame (fun _ => True) b6 a ∧ CarryBranch («bbc1.7.1/IfPre» e) a b7 ∧ CarryFrame (fun _ => True) b7 a ∧ CarryBranch («bbc1.8/Q» e) a b8 ∧ CarryFrame (fun _ => True) b8 a
    ∧ «sem:bbc1.1» e b1 ∧ «sem:bbc1.2» e b2 ∧ «sem:bbc1.3» e b3 ∧ «sem:bbc1.4» e b4 ∧ «sem:bbc1.5» e b5 ∧ «sem:bbc1.6» e b6 ∧ «sem:bbc1.7» e b7 ∧ «sem:bbc1.9» e b8

open PWC_2.Power_Control.i in
section
theorem «tri:bbc1.1» (e : Env) (a : Occurrence) (h : «sem:bbc1.1» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.2» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.3» (e : Env) (a : Occurrence) (h : «sem:bbc1.3» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.4» (e : Env) (a : Occurrence) (h : «sem:bbc1.4» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.5» (e : Env) (a : Occurrence) (h : «sem:bbc1.5» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.6» (e : Env) (a : Occurrence) (h : «sem:bbc1.6» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.7.1.1» (e : Env) (a : Occurrence) (h : «sem:bbc1.7.1.1» e a) :
    Triple («bbc1.7.1.1/W» e) a («bbc1.7.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:bbc1.7.1.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.7.1.2» e a) :
    Triple («bbc1.7.1.2/W» e) a («bbc1.7.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:bbc1.7.1» (e : Env) (a : Occurrence) (h : «sem:bbc1.7.1» e a) :
    Triple («bbc1.7.1/IfPre» e) a («bbc1.7.1/Q» e) :=
  by obtain ⟨th, el, hsem, hct, hce, hst, hse⟩ := h
     exact reduce_if_then_else hsem (fun _ h => h.1.elim (fun h' => h'.2) (fun h' => absurd h.2 h'.1)) hct (triple_consequence (fun _ h => h) («tri:bbc1.7.1.1» e th hst) (fun _ h => h))
       (fun _ h => h.1.elim (fun h' => absurd h'.1 h.2) (fun h' => h'.2)) hce (triple_consequence (fun _ h => h) («tri:bbc1.7.1.2» e el hse) (fun _ h => h))

theorem «tri:bbc1.7.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.7.2» e a) :
    Triple («bbc1.7.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.7» (e : Env) (a : Occurrence) (h : «sem:bbc1.7» e a) :
    Triple («bbc1.7.1/IfPre» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.9.1» (e : Env) (a : Occurrence) (h : «sem:bbc1.9.1» e a) :
    Triple («bbc1.8/Q» e) a («bbc1.9.1/Q» e) :=
  reduce_assignment h (fun t h => («bbc1.9.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bbc1.9.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.9.2» e a) :
    Triple («bbc1.9.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1.9» (e : Env) (a : Occurrence) (h : «sem:bbc1.9» e a) :
    Triple («bbc1.8/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbc1» (e : Env) (a : Occurrence) (h : «sem:bbc1» e a) :
    Triple («bbc1/Front» e) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:bbc1.7.2@bbc1.7.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.7.2» e a) (hP : («bbc1.7.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.7.1/Q» e) (birth snd) :=
  ⟨a, hP⟩

theorem «out:bbc1.7.2@bbc1.7» (e : Env) (a : Occurrence) (h : «sem:bbc1.7» e a) (hP : («bbc1.7.1/IfPre» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.7.1/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bbc1.7.1» e a1 hs1 p1)
     exact «out:bbc1.7.2@bbc1.7.2» e a2 hs2 p2

theorem «out:bbc1.7.2@bbc1» (e : Env) (a : Occurrence) (h : «sem:bbc1» e a) (hP : («bbc1/Front» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.7.1/Q» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hcb8, hcf8, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := h
     exact «out:bbc1.7.2@bbc1.7» e b7 hs7 (hcb7 (hP.2.2.2.2.2.2.1))

theorem «out:bbc1.9.2@bbc1.9.2» (e : Env) (a : Occurrence) (h : «sem:bbc1.9.2» e a) (hP : («bbc1.9.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.9.1/Q» e) (birth snd) :=
  ⟨a, hP⟩

theorem «out:bbc1.9.2@bbc1.9» (e : Env) (a : Occurrence) (h : «sem:bbc1.9» e a) (hP : («bbc1.8/Q» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.9.1/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bbc1.9.1» e a1 hs1 p1)
     exact «out:bbc1.9.2@bbc1.9.2» e a2 hs2 p2

theorem «out:bbc1.9.2@bbc1» (e : Env) (a : Occurrence) (h : «sem:bbc1» e a) (hP : («bbc1/Front» e) (birth a)) :
    ∃ snd : Occurrence, («bbc1.9.1/Q» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hcb8, hcf8, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := h
     exact «out:bbc1.9.2@bbc1.9» e b8 hs8 (hcb8 (hP.2.2.2.2.2.2.2))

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
  | .bbc1, _, a => ∃ eff : Occurrence, CarryTest («bbc1/Front» e) a eff ∧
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
    have hpre : ∀ t, (machine e).pre Trans.bbc1 o t → («bbc1/Front» e) t := fun t h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, (Classical.byCases (fun hg0 : («bbc1.7.1/B» e) t => Or.inl ⟨hg0, («bbc1.7.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩) (fun hg0 => Or.inr ⟨hg0, («bbc1.7.1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩)), («bbc1.8» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)⟩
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

/-! ## Its sends

Whenever a transition is taken in a run as above, each send in its effect (by succession and
fork) is performed:  via an event port, its event, with the port's guaranty, if it has one,
true when it starts;  via a data port, with the port's guaranties and value true when it
starts.  What a receiver connected to the port may assume (`PO.Composite`).
-/

open PWC_2.Power_Control.i in
/-- Whenever `bbc1` is taken, its send `bbc1.7.2` via `Using_Battery_Power` is performed, with `Using_Battery_Power`'s guaranties and value true when it starts. -/
theorem «sends:bbc1.7.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bbc1) :
    ∃ snd : Occurrence, («bbc1.7.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PWC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bbc1 (r.stateOcc i) t → («bbc1/Front» e) t := fun t h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, (Classical.byCases (fun hg0 : («bbc1.7.1/B» e) t => Or.inl ⟨hg0, («bbc1.7.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩) (fun hg0 => Or.inr ⟨hg0, («bbc1.7.1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩)), («bbc1.8» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)⟩
  exact «out:bbc1.7.2@bbc1» e eff hs (hc (hpre _ hP))

open PWC_2.Power_Control.i in
/-- Whenever `bbc1` is taken, its send `bbc1.9.2` via `Remaining_Battery_Time` is performed, with `Remaining_Battery_Time`'s guaranties and value true when it starts. -/
theorem «sends:bbc1.9.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bbc1) :
    ∃ snd : Occurrence, («bbc1.9.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PWC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bbc1 (r.stateOcc i) t → («bbc1/Front» e) t := fun t h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, (Classical.byCases (fun hg0 : («bbc1.7.1/B» e) t => Or.inl ⟨hg0, («bbc1.7.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩) (fun hg0 => Or.inr ⟨hg0, («bbc1.7.1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) ⟨h.2, hg0⟩)⟩)), («bbc1.8» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)⟩
  exact «out:bbc1.9.2@bbc1» e eff hs (hc (hpre _ hP))

end PWC
