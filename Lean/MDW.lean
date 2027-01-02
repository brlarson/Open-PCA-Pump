import PO
import MDW_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# MDW:  Max_Drug_Per_Hour_Watcher.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `MDW_0.po` .. `MDW_2.po`, its obligations
proved in `MDW_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Max_Drug_Per_Hour_Watcher.i's state machine as `PO.Machine` sees it:  5 states, 1 of them complete,
  and 8 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `MDW_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace MDW

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Max_Drug_Per_Hour_Watcher.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  itm : KerML.Root.Element
  value : KerML.Root.Element
  infusion_flow_rate : Occurrence
  Period : ℝ
  INFUSION_RATE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  DRUG_IN_LAST_HOUR : KerML.Root.Element
  total : KerML.Root.Element
  Max_Drug_Per_Hour_Watcher : Occurrence
  Samples_Per_Hour : KerML.Root.Element
  iPCA_Properties : Occurrence
  MAX_DOSE_INFUSED : KerML.Root.Element
  num_samples : KerML.Root.Element
  LAST_ACTION_A : KerML.Root.Element
  KVO_Rate : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  BASAL_RATE : KerML.Root.Element
  Max_Rate : KerML.Root.Element
  PRESCRIBED_VTBI : KerML.Root.Element
  SQUARE_BOLUS_DURATION : KerML.Root.Element
  Prime_Rate : KerML.Root.Element
  max_drug_per_hour : Occurrence
  Near_Max_Drug_Per_Hour_Factor : KerML.Root.Element
  samples : KerML.Root.Element
  period_s : KerML.Root.Element
  drug_in_last_hour : Occurrence
  at_max_drug_per_hour : Occurrence
  near_max_drug_per_hour : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn infusion_flow_rate itm value condNow)) ((fun
    (condNow : Time) => realOf (Get iPCA_Assertions INFUSION_RATE condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR
    condNow)) ((fun (condNow : Time) => realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow)) (ago
    Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Assertions
    DRUG_IN_LAST_HOUR condNow)) (realOf (Get Max_Drug_Per_Hour_Watcher total condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow))
    (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ) (valNat (Get iPCA_Properties Samples_Per_Hour
    condNow))}.indicator (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get iPCA_Assertions
    INFUSION_RATE condNow)) (ago Period condNow i)) i) → Assert.DSLEq.eq (Get iPCA_Assertions
    MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    Max_Drug_Per_Hour_Watcher num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn infusion_flow_rate itm value condNow)) ((fun (condNow : Time) => if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ)
    else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get iPCA_Properties
    KVO_Rate condNow) else if Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get iPCA_Assertions
    PATIENT_BOLUS_RATE condNow) + realOf (Get iPCA_Assertions BASAL_RATE condNow)) (realOf (Get
    iPCA_Properties Max_Rate condNow)) then realOf (Get iPCA_Assertions PATIENT_BOLUS_RATE condNow)
    + realOf (Get iPCA_Assertions BASAL_RATE condNow) else realOf (Get iPCA_Properties Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    iPCA_Assertions PRESCRIBED_VTBI condNow) / realOf (Get iPCA_Assertions SQUARE_BOLUS_DURATION
    condNow) + realOf (Get iPCA_Assertions BASAL_RATE condNow)) (realOf (Get iPCA_Properties
    Max_Rate condNow)) then realOf (Get iPCA_Assertions PRESCRIBED_VTBI condNow) / realOf (Get
    iPCA_Assertions SQUARE_BOLUS_DURATION condNow) + realOf (Get iPCA_Assertions BASAL_RATE condNow)
    else realOf (Get iPCA_Properties Max_Rate condNow) else if Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then realOf (Get iPCA_Properties
    Prime_Rate condNow) else realOf (Get iPCA_Assertions BASAL_RATE condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn max_drug_per_hour itm value
    condNow)) ((fun (condNow : Time) => realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow)) (ago
    Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Properties
    Near_Max_Drug_Per_Hour_Factor condNow)) (0.95 : ℝ)) (Assert.DSLEq.eq (Get iPCA_Properties
    Samples_Per_Hour condNow) (3600 : Set Item)))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 0 and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = 0 and (forall s~Nat are (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s) = 0) >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (0 :
    Set Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (0 : ℝ)) (∀ (s : ℕ), Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow s)) (0 : ℝ)))

/-- `M_watching`:  << LAST_HOUR() >> -/
def M_watching (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `M_check_max`:  << WINDOW(1) >> -/
def M_check_max (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `Inv`:  << WINDOW(0) >> -/
def Inv (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `at_max`s guard. -/
def X_at_max (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.total condNow))

/-- `below_max`s guard. -/
def X_below_max (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow))

/-- `near_max`s guard. -/
def X_near_max (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow) * (0.95 : ℝ)) (realOf
    (Get e.Max_Drug_Per_Hour_Watcher e.total condNow))

/-- `below_near`s guard. -/
def X_below_near (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow) * (0.95 : ℝ))

/-- `fill`s guard. -/
def X_fill (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600 : Set Item)

/-- `slide`s guard. -/
def X_slide (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600 : Set Item)

/-- `watching`'s assertion, a history, at the dispatch that leaves it:  AGED, each shift a period longer. -/
def D_watching (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ) +
    (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (s + (0 : ℕ) + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `each_second`'s condition (its source's occurrence `o`). -/
def X_each_second (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Max_Drug_Per_Hour_Watcher e.period_s condNow))
    condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.period_s u)) u))

/-- `check_max/serban`:  << (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]])) or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]])) >> -/
def «check_max/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow))
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow))) (Assert.DSLLt.lt (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (GetIn e.max_drug_per_hour e.itm e.value
    condNow)))

/-- `check_near/serban`:  << (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >> -/
def «check_near/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow) *
    (0.95 : ℝ)) (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow))) (Assert.DSLLt.lt (realOf
    (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (GetIn e.max_drug_per_hour e.itm
    e.value condNow) * (0.95 : ℝ)))

/-- `sample/serban`:  << (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600) or (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600) >> -/
def «sample/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600
    : Set Item)) (Assert.DSLEq.eq (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600 :
    Set Item))

/-- `at_max/P`:  << WINDOW(1) and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]])) >> -/
def «at_max/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.total condNow)))

/-- `at_max.1/Q`:  << WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >> -/
def «at_max.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i :
    ℕ | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i))

/-- `at_max_drug_per_hour/M`:  << PATIENT_AT_MAX_DRUG_PER_HOUR() >> -/
def «at_max_drug_per_hour/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)

/-- `near_max/P`:  << WINDOW(1) and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >> -/
def «near_max/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLLe.le (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow) * (0.95 : ℝ)) (realOf
    (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)))

/-- `near_max.1/Q`:  << WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >> -/
def «near_max.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) * realOf (Get
    e.iPCA_Properties e.Near_Max_Drug_Per_Hour_Factor condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc
    (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) =>
    (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i))

/-- `near_max_drug_per_hour/M`:  << PATIENT_NEAR_MAX_DRUG_PER_HOUR() >> -/
def «near_max_drug_per_hour/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) * realOf (Get
    e.iPCA_Properties e.Near_Max_Drug_Per_Hour_Factor condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc
    (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) =>
    (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i)

/-- `fill/P`:  << WINDOW(1) and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600) >> -/
def «fill/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLLt.lt (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600 : Set Item))

/-- `fill.1/Q`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >> -/
def «fill.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `fill.1/W`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and ((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) + realOf(I[[infusion_flow_rate::itm::value,now]])) = (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::S ... >> -/
def «fill.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow) + realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (∑' (s : ℕ), {s : ℕ | s ∈
    Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator
    (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLLt.lt (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow)))))

/-- `fill.2/Q`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and realOf(I[[drug_in_last_hour:: ... >> -/
def «fill.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))) (Assert.DSLEq.eq (realOf
    (GetIn e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.Max_Drug_Per_Hour_Watcher
    e.total condNow))))))

/-- `fill.2/W`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and realOf(I[[Max_Drug_Per_Hour_W ... >> -/
def «fill.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))) (Assert.DSLEq.eq (realOf
    (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (Get e.Max_Drug_Per_Hour_Watcher
    e.total condNow))))))

/-- `fill.4/Q`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1, 0) and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >> -/
def «fill.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow) + (1 : ℕ)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `fill.4/W`:  << (forall s~Nat are s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1) implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]]) else realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s + 1) - 1))) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))) and ... >> -/
def «fill.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow) + (1 : ℕ)) → Assert.DSLEq.eq (if Assert.DSLEq.eq (s + (1 : ℕ)) (1 : ℕ)
    then realOf (GetIn e.infusion_flow_rate e.itm e.value condNow) else realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ) - (1 : ℕ)))) ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s +
    (0 : ℕ))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `fill.5/W`:  << (((forall s~Nat are s < valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))) and (valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) < valNat(I[[iPC ... >> -/
def «fill.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow + (1 : Set Item))) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow + (1 : Set Item))) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀
    (s : ℕ), Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow + (1 :
    Set Item))) s → Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) -
    (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLLe.le (valNat
    (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow + (1 : Set Item))) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-- `drug_in_last_hour/V`:  << (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s))) and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) ... >> -/
def «drug_in_last_hour/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow))
    (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour
    condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get
    e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow s)) s)) (Assert.DSLEq.eq
    (realOf (GetIn e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow)))

/-- `slide/P`:  << WINDOW(1) and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600) >> -/
def «slide/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf
    (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ)))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples
    condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow)) → ∀ (s : ℕ),
    Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s →
    Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE
    condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc
    (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun
    (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago
    e.Period condNow (s + (1 : ℕ)))) s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))))
    (Assert.DSLEq.eq (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow) (3600 : Set Item))

/-- `slide.1/Q`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >> -/
def «slide.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) -
    (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLEq.eq (valNat
    (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow))))

/-- `slide.1/W`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and (((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) + realOf(I[[infusion_flow_rate::itm::value,now]])) - realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])))) = (sumof s~Nat ... >> -/
def «slide.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow) + realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow) - realOf (seqIndex (GetSeq
    e.Max_Drug_Per_Hour_Watcher e.samples condNow) (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)))) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (s + (0 : ℕ)))) s)) (Assert.DSLEq.eq (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))))

/-- `slide.2/Q`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >> -/
def «slide.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) -
    (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow))) (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)))))

/-- `slide.2/W`:  << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >> -/
def «slide.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher
    e.samples condNow) (s + (1 : ℕ)))) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (1 : ℕ))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total condNow)) (∑' (s : ℕ), {s : ℕ
    | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow) -
    (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ)))) s)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow))) (Assert.DSLEq.eq (realOf (Get
    e.Max_Drug_Per_Hour_Watcher e.total condNow)) (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)))))

/-- `slide.4/W`:  << (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]]) else (if (s + 1) - 1 <= valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] - 1) then realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s ... >> -/
def «slide.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Max_Drug_Per_Hour_Watcher
    e.num_samples condNow)) → Assert.DSLEq.eq (if Assert.DSLEq.eq (s + (1 : ℕ)) (1 : ℕ) then realOf
    (GetIn e.infusion_flow_rate e.itm e.value condNow) else if Assert.DSLLe.le (s + (1 : ℕ) -
    (1 : ℕ)) (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow - (1 : Set Item))) then
    realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher e.samples condNow) (s + (1 : ℕ) - (1 : ℕ)))
    else realOf (seqIndex (GetSeq e.Max_Drug_Per_Hour_Watcher e.samples condNow) (0 : ℕ))) ((fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (s + (0 : ℕ))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow)) → ∀ (s : ℕ), Assert.DSLLe.le (valNat (Get
    e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) s → Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Max_Drug_Per_Hour_Watcher e.total
    condNow)) (∑' (s : ℕ), {s : ℕ | s ∈ Set.Icc (0 : ℕ) (valNat (Get e.iPCA_Properties
    e.Samples_Per_Hour condNow) - (1 : ℕ))}.indicator (fun (s : ℕ) => (fun (condNow : Time) =>
    realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    s)) (Assert.DSLLe.le (valNat (Get e.Max_Drug_Per_Hour_Watcher e.num_samples condNow)) (valNat
    (Get e.iPCA_Properties e.Samples_Per_Hour condNow)))))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `at_max.1`:  `assign at_max_drug_per_hour.itm.value := true` does. -/
def «sem:at_max.1» (e : Env) (a : Occurrence) : Prop :=
  ((«at_max.1/Q» e) (birth a) → («at_max.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `at_max.2`:  `send at_max_drug_per_hour.itm via at_max_drug_per_hour` does. -/
def «sem:at_max.2» (e : Env) (a : Occurrence) : Prop :=
  ((«at_max.1/Q» e) (birth a) → («at_max.1/Q» e) (effectiveEnd a)) ∧ Occurs e.at_max_drug_per_hour (effectiveEnd a)

/-- What a performance `a` of `at_max`:  `first start; then assign at_max_drug_per_hour.itm.value := true { @Assert{k=Asse` does. -/
def «sem:at_max» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («at_max/P» e) a a1 ∧ Carry («at_max.1/Q» e) a1 a2 ∧ CarryDone (M_check_max e) a2 a ∧
    «sem:at_max.1» e a1 ∧ «sem:at_max.2» e a2

/-- What a performance `a` of `near_max.1`:  `assign near_max_drug_per_hour.itm.value := true` does. -/
def «sem:near_max.1» (e : Env) (a : Occurrence) : Prop :=
  ((«near_max.1/Q» e) (birth a) → («near_max.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `near_max.2`:  `send near_max_drug_per_hour.itm via near_max_drug_per_hour` does. -/
def «sem:near_max.2» (e : Env) (a : Occurrence) : Prop :=
  ((«near_max.1/Q» e) (birth a) → («near_max.1/Q» e) (effectiveEnd a)) ∧ Occurs e.near_max_drug_per_hour (effectiveEnd a)

/-- What a performance `a` of `near_max`:  `first start; then assign near_max_drug_per_hour.itm.value := true { @Assert{k=As` does. -/
def «sem:near_max» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («near_max/P» e) a a1 ∧ Carry («near_max.1/Q» e) a1 a2 ∧ CarryDone (M_check_max e) a2 a ∧
    «sem:near_max.1» e a1 ∧ «sem:near_max.2» e a2

/-- What a performance `a` of `fill.1`:  `assign total := total + infusion_flow_rate.itm.value * 1 [SI::s]` does. -/
def «sem:fill.1» (e : Env) (a : Occurrence) : Prop :=
  ((«fill.1/W» e) (birth a) → («fill.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fill.2`:  `assign drug_in_last_hour.itm.value := total` does. -/
def «sem:fill.2» (e : Env) (a : Occurrence) : Prop :=
  ((«fill.2/W» e) (birth a) → («fill.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fill.3`:  `send drug_in_last_hour.itm via drug_in_last_hour` does. -/
def «sem:fill.3» (e : Env) (a : Occurrence) : Prop :=
  ((«fill.2/Q» e) (birth a) → («fill.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fill.4`:  `assign samples := (infusion_flow_rate.itm.value, samples)` does. -/
def «sem:fill.4» (e : Env) (a : Occurrence) : Prop :=
  ((«fill.4/W» e) (birth a) → («fill.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fill.5`:  `assign num_samples := num_samples + 1` does. -/
def «sem:fill.5» (e : Env) (a : Occurrence) : Prop :=
  ((«fill.5/W» e) (birth a) → (M_watching e) (effectiveEnd a))

/-- What a performance `a` of `fill`:  `first start; then assign total := total + infusion_flow_rate.itm.value * 1 [SI::` does. -/
def «sem:fill» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («fill/P» e) a a1 ∧ Carry («fill.1/Q» e) a1 a2 ∧ Carry («fill.2/Q» e) a2 a3 ∧ Carry («fill.1/Q» e) a3 a4 ∧ Carry («fill.4/Q» e) a4 a5 ∧ CarryDone (M_watching e) a5 a ∧
    «sem:fill.1» e a1 ∧ «sem:fill.2» e a2 ∧ «sem:fill.3» e a3 ∧ «sem:fill.4» e a4 ∧ «sem:fill.5» e a5

/-- What a performance `a` of `slide.1`:  `assign total := total + infusion_flow_rate.itm.value * 1 [SI::s] - samples#(num_` does. -/
def «sem:slide.1» (e : Env) (a : Occurrence) : Prop :=
  ((«slide.1/W» e) (birth a) → («slide.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `slide.2`:  `assign drug_in_last_hour.itm.value := total` does. -/
def «sem:slide.2» (e : Env) (a : Occurrence) : Prop :=
  ((«slide.2/W» e) (birth a) → («slide.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `slide.3`:  `send drug_in_last_hour.itm via drug_in_last_hour` does. -/
def «sem:slide.3» (e : Env) (a : Occurrence) : Prop :=
  ((«slide.2/Q» e) (birth a) → («slide.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `slide.4`:  `assign samples := (infusion_flow_rate.itm.value, subsequence(samples, 1, (num_sa` does. -/
def «sem:slide.4» (e : Env) (a : Occurrence) : Prop :=
  ((«slide.4/W» e) (birth a) → (M_watching e) (effectiveEnd a))

/-- What a performance `a` of `slide`:  `first start; then assign total := total + infusion_flow_rate.itm.value * 1 [SI::` does. -/
def «sem:slide» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («slide/P» e) a a1 ∧ Carry («slide.1/Q» e) a1 a2 ∧ Carry («slide.2/Q» e) a2 a3 ∧ Carry («slide.1/Q» e) a3 a4 ∧ CarryDone (M_watching e) a4 a ∧
    «sem:slide.1» e a1 ∧ «sem:slide.2» e a2 ∧ «sem:slide.3» e a3 ∧ «sem:slide.4» e a4

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
section
theorem «tri:at_max.1» (e : Env) (a : Occurrence) (h : «sem:at_max.1» e a) :
    Triple («at_max/P» e) a («at_max.1/Q» e) :=
  reduce_assignment h (fun t h => («at_max.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:at_max.2» (e : Env) (a : Occurrence) (h : «sem:at_max.2» e a) :
    Triple («at_max.1/Q» e) a (M_check_max e) :=
  (reduce_send_event_port (M := («at_max.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («at_max.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:at_max» (e : Env) (a : Occurrence) (h : «sem:at_max» e a) :
    Triple («at_max/P» e) a (M_check_max e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:at_max.1» e a1 hs1)) hc1 («tri:at_max.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:near_max.1» (e : Env) (a : Occurrence) (h : «sem:near_max.1» e a) :
    Triple («near_max/P» e) a («near_max.1/Q» e) :=
  reduce_assignment h (fun t h => («near_max.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:near_max.2» (e : Env) (a : Occurrence) (h : «sem:near_max.2» e a) :
    Triple («near_max.1/Q» e) a (M_check_max e) :=
  (reduce_send_event_port (M := («near_max.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («near_max.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:near_max» (e : Env) (a : Occurrence) (h : «sem:near_max» e a) :
    Triple («near_max/P» e) a (M_check_max e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:near_max.1» e a1 hs1)) hc1 («tri:near_max.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:fill.1» (e : Env) (a : Occurrence) (h : «sem:fill.1» e a) :
    Triple («fill/P» e) a («fill.1/Q» e) :=
  reduce_assignment h (fun t h => («fill.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:fill.2» (e : Env) (a : Occurrence) (h : «sem:fill.2» e a) :
    Triple («fill.1/Q» e) a («fill.2/Q» e) :=
  reduce_assignment h (fun t h => («fill.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:fill.3» (e : Env) (a : Occurrence) (h : «sem:fill.3» e a) :
    Triple («fill.2/Q» e) a («fill.1/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («fill.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:fill.4» (e : Env) (a : Occurrence) (h : «sem:fill.4» e a) :
    Triple («fill.1/Q» e) a («fill.4/Q» e) :=
  reduce_assignment h (fun t h => («fill.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:fill.5» (e : Env) (a : Occurrence) (h : «sem:fill.5» e a) :
    Triple («fill.4/Q» e) a (M_watching e) :=
  reduce_assignment h (fun t h => («fill.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:fill» (e : Env) (a : Occurrence) (h : «sem:fill» e a) :
    Triple («fill/P» e) a (M_watching e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:fill.1» e a1 hs1)) hc1 («tri:fill.2» e a2 hs2)) hc2 («tri:fill.3» e a3 hs3)) hc3 («tri:fill.4» e a4 hs4)) hc4 («tri:fill.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:slide.1» (e : Env) (a : Occurrence) (h : «sem:slide.1» e a) :
    Triple («slide/P» e) a («slide.1/Q» e) :=
  reduce_assignment h (fun t h => («slide.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:slide.2» (e : Env) (a : Occurrence) (h : «sem:slide.2» e a) :
    Triple («slide.1/Q» e) a («slide.2/Q» e) :=
  reduce_assignment h (fun t h => («slide.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:slide.3» (e : Env) (a : Occurrence) (h : «sem:slide.3» e a) :
    Triple («slide.2/Q» e) a («slide.1/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («slide.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:slide.4» (e : Env) (a : Occurrence) (h : «sem:slide.4» e a) :
    Triple («slide.1/Q» e) a (M_watching e) :=
  reduce_assignment h (fun t h => («slide.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:slide» (e : Env) (a : Occurrence) (h : «sem:slide» e a) :
    Triple («slide/P» e) a (M_watching e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:slide.1» e a1 hs1)) hc1 («tri:slide.2» e a2 hs2)) hc2 («tri:slide.3» e a3 hs3)) hc3 («tri:slide.4» e a4 hs4))
       hd (fun _ h => h)

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:at_max.2@at_max.2» (e : Env) (a : Occurrence) (h : «sem:at_max.2» e a) (hP : («at_max.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.at_max_drug_per_hour (effectiveEnd snd) ∧ («at_max_drug_per_hour/M» e) (birth snd) :=
  ⟨a, h.2, («at_max.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:at_max.2@at_max» (e : Env) (a : Occurrence) (h : «sem:at_max» e a) (hP : («at_max/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.at_max_drug_per_hour (effectiveEnd snd) ∧ («at_max_drug_per_hour/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:at_max.1» e a1 hs1 p1)
     exact «out:at_max.2@at_max.2» e a2 hs2 p2

theorem «out:near_max.2@near_max.2» (e : Env) (a : Occurrence) (h : «sem:near_max.2» e a) (hP : («near_max.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.near_max_drug_per_hour (effectiveEnd snd) ∧ («near_max_drug_per_hour/M» e) (birth snd) :=
  ⟨a, h.2, («near_max.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:near_max.2@near_max» (e : Env) (a : Occurrence) (h : «sem:near_max» e a) (hP : («near_max/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.near_max_drug_per_hour (effectiveEnd snd) ∧ («near_max_drug_per_hour/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:near_max.1» e a1 hs1 p1)
     exact «out:near_max.2@near_max.2» e a2 hs2 p2

theorem «out:fill.3@fill.3» (e : Env) (a : Occurrence) (h : «sem:fill.3» e a) (hP : («fill.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) :=
  ⟨a, («fill.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:fill.3@fill» (e : Env) (a : Occurrence) (h : «sem:fill» e a) (hP : («fill/P» e) (birth a)) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:fill.1» e a1 hs1 p1)
     have p3 := hc2 («tri:fill.2» e a2 hs2 p2)
     exact «out:fill.3@fill.3» e a3 hs3 p3

theorem «out:slide.3@slide.3» (e : Env) (a : Occurrence) (h : «sem:slide.3» e a) (hP : («slide.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) :=
  ⟨a, («slide.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:slide.3@slide» (e : Env) (a : Occurrence) (h : «sem:slide» e a) (hP : («slide/P» e) (birth a)) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:slide.1» e a1 hs1 p1)
     have p3 := hc2 («tri:slide.2» e a2 hs2 p2)
     exact «out:slide.3@slide.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | powerOn | watching | check_max | check_near | sample

inductive Trans
  | begin
  | each_second
  | at_max
  | below_max
  | near_max
  | below_near
  | fill
  | slide

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .watching => (M_watching e)
  | .check_max => (M_check_max e)
  | .check_near => (M_check_max e)
  | .sample => (M_check_max e)

/-- What holds of a state when a transition leaving it is taken:  its assertion, but AGED for a
history, which held at the state's entry, a period before. -/
def dispatch (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .watching => (D_watching e)
  | .check_max => (M_check_max e)
  | .check_near => (M_check_max e)
  | .sample => (M_check_max e)

def source : Trans → State
  | .begin => .powerOn
  | .each_second => .watching
  | .at_max => .check_max
  | .below_max => .check_max
  | .near_max => .check_near
  | .below_near => .check_near
  | .fill => .sample
  | .slide => .sample

def target : Trans → State
  | .begin => .watching
  | .each_second => .check_max
  | .at_max => .check_near
  | .below_max => .check_near
  | .near_max => .sample
  | .below_near => .sample
  | .fill => .watching
  | .slide => .watching

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .each_second, o => (X_each_second e o)
  | .at_max, _ => (X_at_max e)
  | .below_max, _ => (X_below_max e)
  | .near_max, _ => (X_near_max e)
  | .below_near, _ => (X_below_near e)
  | .fill, _ => (X_fill e)
  | .slide, _ => (X_slide e)

def complete : State → Prop
  | .powerOn => False
  | .watching => True
  | .check_max => False
  | .check_near => False
  | .sample => False

def execution : State → Prop
  | .powerOn => True
  | .watching => False
  | .check_max => True
  | .check_near => True
  | .sample => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, a => (M_watching e) (birth a) → (M_watching e) (effectiveEnd a)
  | .each_second, _, a => (M_check_max e) (birth a) → (M_check_max e) (effectiveEnd a)
  | .at_max, _, a => ∃ eff : Occurrence, CarryTest («at_max/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:at_max» e eff
  | .below_max, _, a => (M_check_max e) (birth a) → (M_check_max e) (effectiveEnd a)
  | .near_max, _, a => ∃ eff : Occurrence, CarryTest («near_max/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:near_max» e eff
  | .below_near, _, a => (M_check_max e) (birth a) → (M_check_max e) (effectiveEnd a)
  | .fill, _, a => ∃ eff : Occurrence, CarryTest («fill/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:fill» e eff
  | .slide, _, a => ∃ eff : Occurrence, CarryTest («slide/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:slide» e eff

/-- Max_Drug_Per_Hour_Watcher.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := dispatch e
  invariant := (Inv e)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> watching
    exact triple_no_effect hp (fun t h => (begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.1))
  · -- each_second:  watching -> check_max
    exact triple_no_effect hp (fun t h => (each_second _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- at_max:  check_max -> check_near
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.at_max o t → («at_max/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:at_max» e eff hs (hc (hpre _ hP))
  · -- below_max:  check_max -> check_near
    exact triple_no_effect hp (fun t h => (below_max _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- near_max:  check_near -> sample
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.near_max o t → («near_max/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:near_max» e eff hs (hc (hpre _ hP))
  · -- below_near:  check_near -> sample
    exact triple_no_effect hp (fun t h => (below_near _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- fill:  sample -> watching
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.fill o t → («fill/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:fill» e eff hs (hc (hpre _ hP))
  · -- slide:  sample -> watching
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.slide o t → («slide/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:slide» e eff hs (hc (hpre _ hP))

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
/-- Max_Drug_Per_Hour_Watcher.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · exact (watching_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («check_max/serban» e) t := (check_max_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.at_max, rfl, fun _ => h⟩
      · exact ⟨.below_max, rfl, fun _ => h⟩
    · have h : («check_near/serban» e) t := (check_near_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.near_max, rfl, fun _ => h⟩
      · exact ⟨.below_near, rfl, fun _ => h⟩
    · have h : («sample/serban» e) t := (sample_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.fill, rfl, fun _ => h⟩
      · exact ⟨.slide, rfl, fun _ => h⟩

/-- **Max_Drug_Per_Hour_Watcher.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem MDW_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
/-- Whenever `at_max` is taken, its send `at_max.2` via `at_max_drug_per_hour` is performed, with `at_max_drug_per_hour`'s guaranty true when it starts. -/
theorem «sends:at_max.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.at_max) :
    ∃ snd : Occurrence, Occurs e.at_max_drug_per_hour (effectiveEnd snd) ∧ («at_max_drug_per_hour/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (MDW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.at_max (r.stateOcc i) t → («at_max/P» e) t := fun t h => h
  exact «out:at_max.2@at_max» e eff hs (hc (hpre _ hP))

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
/-- Whenever `near_max` is taken, its send `near_max.2` via `near_max_drug_per_hour` is performed, with `near_max_drug_per_hour`'s guaranty true when it starts. -/
theorem «sends:near_max.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.near_max) :
    ∃ snd : Occurrence, Occurs e.near_max_drug_per_hour (effectiveEnd snd) ∧ («near_max_drug_per_hour/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (MDW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.near_max (r.stateOcc i) t → («near_max/P» e) t := fun t h => h
  exact «out:near_max.2@near_max» e eff hs (hc (hpre _ hP))

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
/-- Whenever `fill` is taken, its send `fill.3` via `drug_in_last_hour` is performed, with `drug_in_last_hour`'s guaranties and value true when it starts. -/
theorem «sends:fill.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.fill) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (MDW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.fill (r.stateOcc i) t → («fill/P» e) t := fun t h => h
  exact «out:fill.3@fill» e eff hs (hc (hpre _ hP))

open MDW_2.Max_Drug_Per_Hour_Watcher.i in
/-- Whenever `slide` is taken, its send `slide.3` via `drug_in_last_hour` is performed, with `drug_in_last_hour`'s guaranties and value true when it starts. -/
theorem «sends:slide.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.slide) :
    ∃ snd : Occurrence, («drug_in_last_hour/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (MDW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.slide (r.stateOcc i) t → («slide/P» e) t := fun t h => h
  exact «out:slide.3@slide» e eff hs (hc (hpre _ hP))

end MDW
