import PO
import FRC_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# FRC:  Flow_Rate_Checker.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `FRC_0.po` .. `FRC_2.po`, its obligations
proved in `FRC_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Flow_Rate_Checker.i's state machine as `PO.Machine` sees it:  9 states, 1 of them complete,
  and 21 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `FRC_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace FRC

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Flow_Rate_Checker.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  BASAL_OVER_INFUSION : KerML.Root.Element
  iPCA_Assertions : Occurrence
  last_mode : KerML.Root.Element
  Flow_Rate_Checker : Occurrence
  Basal_Flow_Periods : KerML.Root.Element
  iPCA_Properties : Occurrence
  Period : ℝ
  MODE : KerML.Root.Element
  SETTING : KerML.Root.Element
  last_setting : KerML.Root.Element
  MEASURED : KerML.Root.Element
  Commanded_Drug_Flow_Rate_Tolerance : KerML.Root.Element
  Measured_Drug_Flow_Rate_Tolerance : KerML.Root.Element
  Flow_Settling_Periods : KerML.Root.Element
  Free_Flow_Factor : KerML.Root.Element
  BASAL_UNDER_INFUSION : KerML.Root.Element
  Least_Measured_Flow_Rate : KerML.Root.Element
  BOLUS_OVER_INFUSION : KerML.Root.Element
  Patient_Bolus_Flow_Periods : KerML.Root.Element
  BOLUS_UNDER_INFUSION : KerML.Root.Element
  SQUARE_OVER_INFUSION : KerML.Root.Element
  Clinician_Bolus_Flow_Periods : KerML.Root.Element
  SQUARE_UNDER_INFUSION : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  downstream_flow_rate : Occurrence
  infusion_flow_rate : Occurrence
  pumping_mode : Occurrence
  num_settled : KerML.Root.Element
  num_over : KerML.Root.Element
  num_under : KerML.Root.Element
  LAST_ACTION_A : KerML.Root.Element
  KVO_Rate : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  BASAL_RATE : KerML.Root.Element
  Max_Rate : KerML.Root.Element
  PRESCRIBED_VTBI : KerML.Root.Element
  SQUARE_BOLUS_DURATION : KerML.Root.Element
  Prime_Rate : KerML.Root.Element
  MEASURED_FLOW_RATE : KerML.Root.Element
  period_s : KerML.Root.Element
  basal_overinfusion : Occurrence
  basal_underinfusion : Occurrence
  bolus_overinfusion : Occurrence
  bolus_underinfusion : Occurrence
  square_bolus_overinfusion : Occurrence
  square_bolus_underinfusion : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions BASAL_OVER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Flow_Rate_Checker last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (s +
    (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties
    Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get Flow_Rate_Checker MODE condNow) (ago Period condNow (s + (0 : ℕ)))) (Get
    Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get
    Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get Flow_Rate_Checker last_setting condNow) * ↑(valNat (Get
    iPCA_Properties Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions BASAL_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Flow_Rate_Checker last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow) - (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties
    Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get Flow_Rate_Checker MODE condNow) (ago Period condNow (s + (0 : ℕ)))) (Get
    Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get
    Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow :
    Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (0 : ℕ))) (realOf
    (Get iPCA_Properties Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    iPCA_Properties Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get Flow_Rate_Checker
    last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions
    BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    Flow_Rate_Checker last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    iPCA_Properties Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt
    (realOf (Get Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (s +
    (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties
    Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get Flow_Rate_Checker MODE condNow) (ago Period condNow (s + (0 : ℕ)))) (Get
    Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get
    Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get Flow_Rate_Checker last_setting condNow) * ↑(valNat (Get
    iPCA_Properties Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Flow_Rate_Checker last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get iPCA_Properties Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE
    condNow) (ago Period condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago
    Period condNow (s + (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED
    condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting
    condNow) - (realOf (Get iPCA_Properties Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get Flow_Rate_Checker last_setting condNow) * realOf (Get iPCA_Properties
    Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago
    Period condNow (0 : ℕ))) (realOf (Get iPCA_Properties Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get iPCA_Properties Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get Flow_Rate_Checker last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get iPCA_Assertions SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get Flow_Rate_Checker last_mode condNow) (enumItem "PumpingMode"
    "Clinician_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get iPCA_Properties Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt
    (realOf (Get Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (s +
    (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties
    Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get Flow_Rate_Checker MODE condNow) (ago Period condNow (s + (0 : ℕ)))) (Get
    Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get
    Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    Flow_Rate_Checker last_setting condNow) + (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get Flow_Rate_Checker last_setting
    condNow) * realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get Flow_Rate_Checker last_setting condNow) * ↑(valNat (Get
    iPCA_Properties Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    Flow_Rate_Checker MEASURED condNow)) (ago Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions SQUARE_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Flow_Rate_Checker last_mode condNow) (enumItem
    "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get iPCA_Properties Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ))
    → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE
    condNow) (ago Period condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago
    Period condNow (s + (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get iPCA_Properties Clinician_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED
    condNow)) (ago Period condNow (s + (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting
    condNow) - (realOf (Get iPCA_Properties Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get Flow_Rate_Checker last_setting condNow) * realOf (Get iPCA_Properties
    Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get iPCA_Properties Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get Flow_Rate_Checker MODE condNow) (ago Period
    condNow (s + (0 : ℕ)))) (Get Flow_Rate_Checker last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get Flow_Rate_Checker SETTING condNow)) (ago Period condNow (s +
    (0 : ℕ)))) (realOf (Get Flow_Rate_Checker last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get Flow_Rate_Checker MEASURED condNow)) (ago
    Period condNow (0 : ℕ))) (realOf (Get iPCA_Properties Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get iPCA_Properties Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get Flow_Rate_Checker last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (0 : ℕ) (realOf (Get Flow_Rate_Checker SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get Flow_Rate_Checker MEASURED condNow) (GetIn downstream_flow_rate itm value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Flow_Rate_Checker SETTING condNow) (GetIn
    infusion_flow_rate itm value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    Flow_Rate_Checker MODE condNow) (GetIn pumping_mode itm value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (0 : Set Item) (Get Flow_Rate_Checker num_settled condNow)) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (0 : Set Item) (Get Flow_Rate_Checker num_over condNow)) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (0 : Set Item) (Get Flow_Rate_Checker num_under condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get Flow_Rate_Checker MEASURED condNow) ((fun (condNow : Time) => Get
    Flow_Rate_Checker MEASURED condNow) (ago Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get Flow_Rate_Checker SETTING condNow) ((fun (condNow : Time) => Get
    Flow_Rate_Checker SETTING condNow) (ago Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get Flow_Rate_Checker MODE condNow) ((fun (condNow : Time) => Get
    Flow_Rate_Checker MODE condNow) (ago Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn infusion_flow_rate itm value condNow)) ((fun (condNow : Time) =>
    if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf
    (Get iPCA_Properties KVO_Rate condNow) else if Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf
    (Get iPCA_Assertions PATIENT_BOLUS_RATE condNow) + realOf (Get iPCA_Assertions BASAL_RATE
    condNow)) (realOf (Get iPCA_Properties Max_Rate condNow)) then realOf (Get iPCA_Assertions
    PATIENT_BOLUS_RATE condNow) + realOf (Get iPCA_Assertions BASAL_RATE condNow) else realOf (Get
    iPCA_Properties Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "StartSquareBolus"))
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get iPCA_Assertions PRESCRIBED_VTBI
    condNow) / realOf (Get iPCA_Assertions SQUARE_BOLUS_DURATION condNow) + realOf (Get
    iPCA_Assertions BASAL_RATE condNow)) (realOf (Get iPCA_Properties Max_Rate condNow)) then realOf
    (Get iPCA_Assertions PRESCRIBED_VTBI condNow) / realOf (Get iPCA_Assertions
    SQUARE_BOLUS_DURATION condNow) + realOf (Get iPCA_Assertions BASAL_RATE condNow) else realOf
    (Get iPCA_Properties Max_Rate condNow) else if Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then realOf (Get iPCA_Properties
    Prime_Rate condNow) else realOf (Get iPCA_Assertions BASAL_RATE condNow)) (ago Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn downstream_flow_rate itm value
    condNow)) ((fun (condNow : Time) => realOf (Get iPCA_Assertions MEASURED_FLOW_RATE condNow))
    (ago Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn pumping_mode itm
    value condNow) ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "PowerOn")))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq
    (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then
    enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else
    if Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal") (ago
    Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Properties
    Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 / 7200000000 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get iPCA_Properties Measured_Drug_Flow_Rate_Tolerance condNow))
    (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Properties Basal_Flow_Periods
    condNow) (60000 : Set Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Properties
    Flow_Settling_Periods condNow) (200 : Set Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Properties Free_Flow_Factor condNow) (2 : Set Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get iPCA_Properties Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Properties Patient_Bolus_Flow_Periods condNow)
    (2000 : Set Item)) (Assert.DSLEq.eq (Get iPCA_Properties Clinician_Bolus_Flow_Periods condNow)
    (12000 : Set Item)))))))))))))))))))))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off and realOf(I[[Flow_Rate_Checker::last_setting,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 1 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and (I[[Flow_Rate_Check ... >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem
    "PumpingMode" "Off")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow)) (0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (1 : ℕ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) (0 : ℕ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (0 : ℕ))) (enumItem "PumpingMode" "Off")) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (0 : ℕ))) (0 : ℝ)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (0 : ℝ))))))))

/-- `M_checking`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >> -/
def M_checking (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLLt.lt (0 : ℕ) (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)))

/-- `M_compare`:  << COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >> -/
def M_compare (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLLt.lt (0 : ℕ) (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)))

/-- `M_count`:  << COUNTS(1) and CURRENT() >> -/
def M_count (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))

/-- `M_judge`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >> -/
def M_judge (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode
    condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))))

/-- `M_judge_basal`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal >> -/
def M_judge_basal (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal"))))

/-- `M_judge_bolus`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus >> -/
def M_judge_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus"))))

/-- `M_judge_square_bolus`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus >> -/
def M_judge_square_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))))

/-- `M_no_fault`:  << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >> -/
def M_no_fault (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem))
    (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_UNDER_INFUSION condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem))
    (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow)
    trueItem))))))))

/-- `same`s guard. -/
def X_same (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate
    e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))

/-- `changed`s guard. -/
def X_changed (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value
    condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))) (Assert.DSLNot.neg (Assert.DSLEq.eq
    (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow))))

/-- `too_much`s guard. -/
def X_too_much (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + ((1 / 7200000000 : ℝ)
    + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ))) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))

/-- `too_little`s guard. -/
def X_too_little (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - ((1 / 7200000000 : ℝ) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ)))

/-- `in_tolerance`s guard. -/
def X_in_tolerance (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value
    condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + ((1 / 7200000000 : ℝ) +
    realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ)))) (Assert.DSLLe.le (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) - ((1 / 7200000000 : ℝ) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ))) (realOf (GetIn e.downstream_flow_rate
    e.itm e.value condNow)))

/-- `is_basal`s guard. -/
def X_is_basal (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal")

/-- `is_bolus`s guard. -/
def X_is_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode"
    "Patient_Bolus")

/-- `is_square_bolus`s guard. -/
def X_is_square_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode"
    "Clinician_Bolus")

/-- `unchecked`s guard. -/
def X_unchecked (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal"))) (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode"
    "Patient_Bolus")))) (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode
    condNow) (enumItem "PumpingMode" "Clinician_Bolus")))

/-- `basal_over`s guard. -/
def X_basal_over (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))))

/-- `basal_under`s guard. -/
def X_basal_under (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 /
    36000000000 : ℝ)) (0 : ℕ))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ))))

/-- `basal_well`s guard. -/
def X_basal_well (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_over
    condNow) ((60000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le (Get e.Flow_Rate_Checker
    e.num_under condNow) ((60000 : Set Item) + (1 : Set Item)))) (Assert.DSLOr.disj (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.num_over condNow) (0 : Set Item))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)))) (Assert.DSLOr.disj (Assert.DSLLt.lt
    (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)))
    (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))

/-- `bolus_over`s guard. -/
def X_bolus_over (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get e.Flow_Rate_Checker
    e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (200 : Set Item)
    (Get e.Flow_Rate_Checker e.num_settled condNow)) (Assert.DSLLt.lt (0 : Set Item) (Get
    e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn e.downstream_flow_rate e.itm e.value
    condNow))))

/-- `bolus_under`s guard. -/
def X_bolus_under (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get e.Flow_Rate_Checker
    e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (200 : Set Item)
    (Get e.Flow_Rate_Checker e.num_settled condNow)) (Assert.DSLLe.le (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)) (0 : ℕ)))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ))))

/-- `bolus_well`s guard. -/
def X_bolus_well (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_over
    condNow) ((2000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le (Get e.Flow_Rate_Checker
    e.num_under condNow) ((2000 : Set Item) + (1 : Set Item)))) (Assert.DSLOr.disj (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.num_over condNow) (0 : Set Item))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)))) (Assert.DSLOr.disj (Assert.DSLLt.lt
    (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)))
    (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))

/-- `square_bolus_over`s guard. -/
def X_square_bolus_over (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))))

/-- `square_bolus_under`s guard. -/
def X_square_bolus_under (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 /
    36000000000 : ℝ)) (0 : ℕ))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ))))

/-- `square_bolus_well`s guard. -/
def X_square_bolus_well (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_over
    condNow) ((12000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le (Get e.Flow_Rate_Checker
    e.num_under condNow) ((12000 : Set Item) + (1 : Set Item)))) (Assert.DSLOr.disj (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.num_over condNow) (0 : Set Item))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)))) (Assert.DSLOr.disj (Assert.DSLLt.lt
    (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)))
    (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))

/-- `checking`'s assertion, a history, at the dispatch that leaves it:  AGED, each shift a period longer. -/
def D_checking (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ) +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ) +
    (1 : ℕ)))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ) +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ))))
    (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ))))
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time)
    => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ) +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode
    condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING
    condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker
    e.num_under condNow) + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ) + (1 : ℕ)))) (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))))))
    (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)))

/-- `each_period`'s condition (its source's occurrence `o`). -/
def X_each_period (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Flow_Rate_Checker e.period_s condNow))
    condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (ElapsedSince o (realOf (Get
    e.Flow_Rate_Checker e.period_s u)) u))

/-- `compare/serban`:  << ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]) and (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))) or ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])) or (not (realOf(I[[infusion_flo ... >> -/
def «compare/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value
    condNow) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm
    e.value condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))) (Assert.DSLNot.neg
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))))

/-- `count/serban`:  << (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) or (realOf(I[[downstream_flow_rate::itm::value,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 720 ... >> -/
def «count/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) +
    ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ)))
    (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow))) (Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - ((1 / 7200000000 : ℝ) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ)))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * (1e-2 : ℝ)))) (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) *
    (1e-2 : ℝ))) (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)))))

/-- `judge/serban`:  << (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal) or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus) or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus) or (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)) and (not (I[[Flow_Rat ... >> -/
def «judge/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode
    condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal"))) (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode"
    "Patient_Bolus")))) (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode
    condNow) (enumItem "PumpingMode" "Clinician_Bolus"))))))

/-- `judge_basal/serban`:  << ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or ((I[[Flow_Rate_Checker::num_und ... >> -/
def «judge_basal/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))))) (Assert.DSLOr.disj (Assert.DSLOr.disj
    (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get e.Flow_Rate_Checker e.num_under
    condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (200 : Set Item) (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (Assert.DSLLe.le (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)) (0 : ℕ)))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get
    e.Flow_Rate_Checker e.num_over condNow) ((60000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_under condNow) ((60000 : Set Item) + (1 : Set Item))))
    (Assert.DSLOr.disj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker
    e.num_over condNow) (0 : Set Item)) (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm
    e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value
    condNow) - (1 / 36000000000 : ℝ))) (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))))

/-- `judge_bolus/serban`:  << ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or ((I[[Flow_Rate_Checker::num_unde ... >> -/
def «judge_bolus/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))))) (Assert.DSLOr.disj (Assert.DSLOr.disj
    (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get e.Flow_Rate_Checker e.num_under
    condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (200 : Set Item) (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (Assert.DSLLe.le (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)) (0 : ℕ)))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get
    e.Flow_Rate_Checker e.num_over condNow) ((2000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_under condNow) ((2000 : Set Item) + (1 : Set Item))))
    (Assert.DSLOr.disj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker
    e.num_over condNow) (0 : Set Item)) (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm
    e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value
    condNow) - (1 / 36000000000 : ℝ))) (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))))

/-- `judge_square_bolus/serban`:  << ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or ((I[[Flow_Rate_Checker::num_und ... >> -/
def «judge_square_bolus/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow))))) (Assert.DSLOr.disj (Assert.DSLOr.disj
    (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get e.Flow_Rate_Checker e.num_under
    condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (200 : Set Item) (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (Assert.DSLLe.le (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow) - (1 / 36000000000 : ℝ)) (0 : ℕ)))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (1 /
    36000000000 : ℝ) * (2 : ℝ))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (Get
    e.Flow_Rate_Checker e.num_over condNow) ((12000 : Set Item) + (1 : Set Item))) (Assert.DSLLe.le
    (Get e.Flow_Rate_Checker e.num_under condNow) ((12000 : Set Item) + (1 : Set Item))))
    (Assert.DSLOr.disj (Assert.DSLLe.le (Get e.Flow_Rate_Checker e.num_settled condNow) (200 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker
    e.num_over condNow) (0 : Set Item)) (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm
    e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.downstream_flow_rate e.itm e.value
    condNow) - (1 / 36000000000 : ℝ))) (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)) (0 : ℕ)))))))

/-- `changed/P`:  << (COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0) and ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])) or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >> -/
def «changed/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLLt.lt (0 : ℕ) (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)))) (Assert.DSLOr.disj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (Get e.Flow_Rate_Checker
    e.last_mode condNow))) (Assert.DSLNot.neg (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate
    e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))))

/-- `changed.1/Q`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 >> -/
def «changed.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLEq.eq (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow)) (0 : ℕ))

/-- `changed.1/W`:  << CHANGED() and valNat(0) = 0 >> -/
def «changed.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLEq.eq (valNat (0 : Set Item)) (0 : ℕ))

/-- `changed.2/Q`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 >> -/
def «changed.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)))

/-- `changed.2/W`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(0) = 0 >> -/
def «changed.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLEq.eq (valNat (0 : Set Item))
    (0 : ℕ)))

/-- `changed.3/Q`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 >> -/
def «changed.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)) (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) (0 : ℕ))))

/-- `changed.3/W`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(0) = 0 >> -/
def «changed.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)) (Assert.DSLEq.eq (valNat (0 : Set
    Item)) (0 : ℕ))))

/-- `changed.4/Q`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]] >> -/
def «changed.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) (0 : ℕ))
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode
    condNow)))))

/-- `changed.4/W`:  << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]] >> -/
def «changed.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (1 : ℕ))) (Get
    e.Flow_Rate_Checker e.MODE condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (1 : ℕ))) (realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) (0 : ℕ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) (0 : ℕ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) (0 : ℕ))
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (GetIn e.pumping_mode e.itm e.value
    condNow)))))

/-- `changed.5/W`:  << (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]]))) and (I[[Flow_Rate_Ch ... >> -/
def «changed.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (GetIn e.infusion_flow_rate
    e.itm e.value condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (GetIn e.infusion_flow_rate e.itm e.value condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf
    (GetIn e.infusion_flow_rate e.itm e.value condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (GetIn e.infusion_flow_rate e.itm e.value
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow))))

/-- `too_much/P`:  << (COUNTS(1) and CURRENT()) and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) >> -/
def «too_much/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))) (Assert.DSLLt.lt (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) + ((1 / 7200000000 : ℝ) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * (1e-2 : ℝ))) (realOf (GetIn e.downstream_flow_rate
    e.itm e.value condNow)))

/-- `too_much.1/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flow_Rat ... >> -/
def «too_much.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)))))))

/-- `too_much.1/W`:  << ((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (I[[Flow_R ... >> -/
def «too_much.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item))) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow + (1 : Set Item)) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (valNat (Get e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item)))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)))))))

/-- `too_much.2/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flow_Rat ... >> -/
def «too_much.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)))))))

/-- `too_much.2/W`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_over,now]] + 1)) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now ... >> -/
def «too_much.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow + (1 : Set Item))) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow + (1 : Set Item))) → Assert.DSLLt.lt (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (0 : ℕ)))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_over condNow + (1 : Set Item)) + (1 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow + (1 : Set Item)) +
    (1 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf
    (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)))))))

/-- `too_much.3/W`:  << (SETTLED(0) and OVERS(0) and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < va ... >> -/
def «too_much.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item) + (1 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (0 : Set Item) + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))))

/-- `too_little/P`:  << (COUNTS(1) and CURRENT()) and (realOf(I[[downstream_flow_rate::itm::value,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) >> -/
def «too_little/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))) (Assert.DSLLt.lt (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) *
    (1e-2 : ℝ))))

/-- `too_little.1/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flow_Rat ... >> -/
def «too_little.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))

/-- `too_little.1/W`:  << ((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (I[[Flow_R ... >> -/
def «too_little.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item))) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow + (1 : Set Item)) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (valNat (Get e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item)))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))

/-- `too_little.2/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flow_Rat ... >> -/
def «too_little.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))

/-- `too_little.2/W`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Che ... >> -/
def «too_little.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (0 : Set Item)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item) +
    (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker
    e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode
    condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item) + (1 : ℕ)) → Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLLt.lt (realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf
    (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))

/-- `too_little.3/W`:  << (SETTLED(0) and OVERS(0) and (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_under,now]] + 1)) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_set ... >> -/
def «too_little.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow + (1 : Set Item))) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow + (1 : Set Item))) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow + (1 : Set
    Item)) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow + (1 : Set Item)) + (1 : ℕ)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode
    condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))))

/-- `in_tolerance/P`:  << (COUNTS(1) and CURRENT()) and ((realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) + ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >= realOf(I[[Flow_Rate_Checke ... >> -/
def «in_tolerance/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.downstream_flow_rate e.itm e.value condNow)) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * (1e-2 : ℝ)))) (Assert.DSLLe.le (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) - ((1 / 7200000000 : ℝ) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) *
    (1e-2 : ℝ))) (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow))))

/-- `in_tolerance.1/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flo ... >> -/
def «in_tolerance.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) +
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)))) (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))))

/-- `in_tolerance.1/W`:  << ((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (I[[Flow_R ... >> -/
def «in_tolerance.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item))) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow + (1 : Set Item)) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (valNat (Get e.Flow_Rate_Checker e.num_settled condNow + (1 : Set Item)))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat
    (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) +
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)))) (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))))

/-- `in_tolerance.2/Q`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[Flo ... >> -/
def «in_tolerance.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq
    ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) +
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)))) (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))))

/-- `in_tolerance.2/W`:  << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Che ... >> -/
def «in_tolerance.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off")) (Assert.DSLNot.neg (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (valNat (Get e.Flow_Rate_Checker
    e.num_settled condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Flow_Rate_Checker e.MODE condNow) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (0 : Set Item)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item) +
    (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker
    e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode
    condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (0 : Set Item) + (1 : ℕ)) → Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow
    (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE
    condNow) (ago e.Period condNow (s + (1 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow))
    (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow)
    + (1 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker
    e.MEASURED condNow)) (ago e.Period condNow (s + (1 : ℕ)))) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))))))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) +
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)))) (Assert.DSLNot.neg (Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.MEASURED
    condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))))

/-- `basal_over/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal) and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0) ... >> -/
def «basal_over/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow)))))

/-- `basal_overinfusion/M`:  << I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true >> -/
def «basal_overinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem

/-- `basal_under/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal) and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::val ... >> -/
def «basal_under/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Basal")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((60000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 /
    36000000000 : ℝ)) (0 : ℕ))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)))))

/-- `basal_underinfusion/M`:  << I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true >> -/
def «basal_underinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem

/-- `bolus_over/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus) and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now ... >> -/
def «bolus_over/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow)))))

/-- `bolus_overinfusion/M`:  << I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true >> -/
def «bolus_overinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem

/-- `bolus_under/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus) and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::i ... >> -/
def «bolus_under/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((2000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 /
    36000000000 : ℝ)) (0 : ℕ))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)))))

/-- `bolus_underinfusion/M`:  << I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true >> -/
def «bolus_underinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem

/-- `square_bolus_over/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus) and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over, ... >> -/
def «square_bolus_over/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLt.lt (0 : Set Item) (Get e.Flow_Rate_Checker e.num_over condNow))) (Assert.DSLLt.lt
    (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * (2 : ℝ)) (realOf (GetIn
    e.downstream_flow_rate e.itm e.value condNow)))))

/-- `square_bolus_overinfusion/M`:  << I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true >> -/
def «square_bolus_overinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem

/-- `square_bolus_under/P`:  << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus) and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate ... >> -/
def «square_bolus_under/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled condNow)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period
    condNow (s + (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun
    (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s
    + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Off"))
    (Assert.DSLNot.neg (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_settled
    condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over
    condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get
    e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow)) → Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get
    e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) =>
    realOf (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_over condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow :
    Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf
    (Get e.Flow_Rate_Checker e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.Flow_Rate_Checker e.last_setting
    condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.Flow_Rate_Checker e.MODE condNow) (ago e.Period condNow (s +
    (0 : ℕ)))) (Get e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow :
    Time) => realOf (Get e.Flow_Rate_Checker e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.Flow_Rate_Checker e.num_under condNow) + (1 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.Flow_Rate_Checker e.MEASURED condNow))
    (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow) -
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.Flow_Rate_Checker e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0 : ℕ) (valNat (Get e.Flow_Rate_Checker e.num_settled condNow))) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Flow_Rate_Checker e.MODE condNow) (Get
    e.Flow_Rate_Checker e.last_mode condNow)) (Assert.DSLEq.eq (realOf (Get e.Flow_Rate_Checker
    e.SETTING condNow)) (realOf (Get e.Flow_Rate_Checker e.last_setting condNow)))) (Assert.DSLEq.eq
    (Get e.Flow_Rate_Checker e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")))))
    (Assert.DSLOr.disj (Assert.DSLLt.lt ((12000 : Set Item) + (1 : Set Item)) (Get
    e.Flow_Rate_Checker e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (200 : Set Item) (Get e.Flow_Rate_Checker e.num_settled condNow))
    (Assert.DSLLe.le (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow) - (1 /
    36000000000 : ℝ)) (0 : ℕ))) (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.Flow_Rate_Checker
    e.last_setting condNow) - (1 / 36000000000 : ℝ) * (2 : ℝ)))))

/-- `square_bolus_underinfusion/M`:  << I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true >> -/
def «square_bolus_underinfusion/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `changed.1`:  `assign num_settled := 0` does. -/
def «sem:changed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«changed.1/W» e) (birth a) → («changed.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `changed.2`:  `assign num_over := 0` does. -/
def «sem:changed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«changed.2/W» e) (birth a) → («changed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `changed.3`:  `assign num_under := 0` does. -/
def «sem:changed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«changed.3/W» e) (birth a) → («changed.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `changed.4`:  `assign last_mode := pumping_mode.itm.value` does. -/
def «sem:changed.4» (e : Env) (a : Occurrence) : Prop :=
  ((«changed.4/W» e) (birth a) → («changed.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `changed.5`:  `assign last_setting := infusion_flow_rate.itm.value` does. -/
def «sem:changed.5» (e : Env) (a : Occurrence) : Prop :=
  ((«changed.5/W» e) (birth a) → (M_count e) (effectiveEnd a))

/-- What a performance `a` of `changed`:  `first start; then assign num_settled := 0 { @Assert{k=AssertKind::post; f="<< CH` does. -/
def «sem:changed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («changed/P» e) a a1 ∧ Carry («changed.1/Q» e) a1 a2 ∧ Carry («changed.2/Q» e) a2 a3 ∧ Carry («changed.3/Q» e) a3 a4 ∧ Carry («changed.4/Q» e) a4 a5 ∧ CarryDone (M_count e) a5 a ∧
    «sem:changed.1» e a1 ∧ «sem:changed.2» e a2 ∧ «sem:changed.3» e a3 ∧ «sem:changed.4» e a4 ∧ «sem:changed.5» e a5

/-- What a performance `a` of `too_much.1`:  `assign num_settled := num_settled + 1` does. -/
def «sem:too_much.1» (e : Env) (a : Occurrence) : Prop :=
  ((«too_much.1/W» e) (birth a) → («too_much.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `too_much.2`:  `assign num_over := num_over + 1` does. -/
def «sem:too_much.2» (e : Env) (a : Occurrence) : Prop :=
  ((«too_much.2/W» e) (birth a) → («too_much.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `too_much.3`:  `assign num_under := 0` does. -/
def «sem:too_much.3» (e : Env) (a : Occurrence) : Prop :=
  ((«too_much.3/W» e) (birth a) → (M_judge e) (effectiveEnd a))

/-- What a performance `a` of `too_much`:  `first start; then assign num_settled := num_settled + 1 { @Assert{k=AssertKind::` does. -/
def «sem:too_much» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («too_much/P» e) a a1 ∧ Carry («too_much.1/Q» e) a1 a2 ∧ Carry («too_much.2/Q» e) a2 a3 ∧ CarryDone (M_judge e) a3 a ∧
    «sem:too_much.1» e a1 ∧ «sem:too_much.2» e a2 ∧ «sem:too_much.3» e a3

/-- What a performance `a` of `too_little.1`:  `assign num_settled := num_settled + 1` does. -/
def «sem:too_little.1» (e : Env) (a : Occurrence) : Prop :=
  ((«too_little.1/W» e) (birth a) → («too_little.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `too_little.2`:  `assign num_over := 0` does. -/
def «sem:too_little.2» (e : Env) (a : Occurrence) : Prop :=
  ((«too_little.2/W» e) (birth a) → («too_little.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `too_little.3`:  `assign num_under := num_under + 1` does. -/
def «sem:too_little.3» (e : Env) (a : Occurrence) : Prop :=
  ((«too_little.3/W» e) (birth a) → (M_judge e) (effectiveEnd a))

/-- What a performance `a` of `too_little`:  `first start; then assign num_settled := num_settled + 1 { @Assert{k=AssertKind::` does. -/
def «sem:too_little» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («too_little/P» e) a a1 ∧ Carry («too_little.1/Q» e) a1 a2 ∧ Carry («too_little.2/Q» e) a2 a3 ∧ CarryDone (M_judge e) a3 a ∧
    «sem:too_little.1» e a1 ∧ «sem:too_little.2» e a2 ∧ «sem:too_little.3» e a3

/-- What a performance `a` of `in_tolerance.1`:  `assign num_settled := num_settled + 1` does. -/
def «sem:in_tolerance.1» (e : Env) (a : Occurrence) : Prop :=
  ((«in_tolerance.1/W» e) (birth a) → («in_tolerance.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `in_tolerance.2`:  `assign num_over := 0` does. -/
def «sem:in_tolerance.2» (e : Env) (a : Occurrence) : Prop :=
  ((«in_tolerance.2/W» e) (birth a) → («in_tolerance.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `in_tolerance.3`:  `assign num_under := 0` does. -/
def «sem:in_tolerance.3» (e : Env) (a : Occurrence) : Prop :=
  ((«too_much.3/W» e) (birth a) → (M_judge e) (effectiveEnd a))

/-- What a performance `a` of `in_tolerance`:  `first start; then assign num_settled := num_settled + 1 { @Assert{k=AssertKind::` does. -/
def «sem:in_tolerance» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («in_tolerance/P» e) a a1 ∧ Carry («in_tolerance.1/Q» e) a1 a2 ∧ Carry («in_tolerance.2/Q» e) a2 a3 ∧ CarryDone (M_judge e) a3 a ∧
    «sem:in_tolerance.1» e a1 ∧ «sem:in_tolerance.2» e a2 ∧ «sem:in_tolerance.3» e a3

/-- What a performance `a` of `basal_over.1`:  `send new AadlEvent() via basal_overinfusion` does. -/
def «sem:basal_over.1» (e : Env) (a : Occurrence) : Prop :=
  ((«basal_over/P» e) (birth a) → («basal_over/P» e) (effectiveEnd a)) ∧ Occurs e.basal_overinfusion (effectiveEnd a)

/-- What a performance `a` of `basal_over`:  `first start; then send new AadlEvent() via basal_overinfusion; then done;` does. -/
def «sem:basal_over» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («basal_over/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:basal_over.1» e a1

/-- What a performance `a` of `basal_under.1`:  `send new AadlEvent() via basal_underinfusion` does. -/
def «sem:basal_under.1» (e : Env) (a : Occurrence) : Prop :=
  ((«basal_under/P» e) (birth a) → («basal_under/P» e) (effectiveEnd a)) ∧ Occurs e.basal_underinfusion (effectiveEnd a)

/-- What a performance `a` of `basal_under`:  `first start; then send new AadlEvent() via basal_underinfusion; then done;` does. -/
def «sem:basal_under» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («basal_under/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:basal_under.1» e a1

/-- What a performance `a` of `bolus_over.1`:  `send new AadlEvent() via bolus_overinfusion` does. -/
def «sem:bolus_over.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bolus_over/P» e) (birth a) → («bolus_over/P» e) (effectiveEnd a)) ∧ Occurs e.bolus_overinfusion (effectiveEnd a)

/-- What a performance `a` of `bolus_over`:  `first start; then send new AadlEvent() via bolus_overinfusion; then done;` does. -/
def «sem:bolus_over» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («bolus_over/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:bolus_over.1» e a1

/-- What a performance `a` of `bolus_under.1`:  `send new AadlEvent() via bolus_underinfusion` does. -/
def «sem:bolus_under.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bolus_under/P» e) (birth a) → («bolus_under/P» e) (effectiveEnd a)) ∧ Occurs e.bolus_underinfusion (effectiveEnd a)

/-- What a performance `a` of `bolus_under`:  `first start; then send new AadlEvent() via bolus_underinfusion; then done;` does. -/
def «sem:bolus_under» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («bolus_under/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:bolus_under.1» e a1

/-- What a performance `a` of `square_bolus_over.1`:  `send new AadlEvent() via square_bolus_overinfusion` does. -/
def «sem:square_bolus_over.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus_over/P» e) (birth a) → («square_bolus_over/P» e) (effectiveEnd a)) ∧ Occurs e.square_bolus_overinfusion (effectiveEnd a)

/-- What a performance `a` of `square_bolus_over`:  `first start; then send new AadlEvent() via square_bolus_overinfusion; then done;` does. -/
def «sem:square_bolus_over» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («square_bolus_over/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:square_bolus_over.1» e a1

/-- What a performance `a` of `square_bolus_under.1`:  `send new AadlEvent() via square_bolus_underinfusion` does. -/
def «sem:square_bolus_under.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus_under/P» e) (birth a) → («square_bolus_under/P» e) (effectiveEnd a)) ∧ Occurs e.square_bolus_underinfusion (effectiveEnd a)

/-- What a performance `a` of `square_bolus_under`:  `first start; then send new AadlEvent() via square_bolus_underinfusion; then done` does. -/
def «sem:square_bolus_under» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («square_bolus_under/P» e) a a1 ∧ CarryDone (M_checking e) a1 a ∧
    «sem:square_bolus_under.1» e a1

open FRC_2.Flow_Rate_Checker.i in
section
theorem «tri:changed.1» (e : Env) (a : Occurrence) (h : «sem:changed.1» e a) :
    Triple («changed/P» e) a («changed.1/Q» e) :=
  reduce_assignment h (fun t h => («changed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:changed.2» (e : Env) (a : Occurrence) (h : «sem:changed.2» e a) :
    Triple («changed.1/Q» e) a («changed.2/Q» e) :=
  reduce_assignment h (fun t h => («changed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:changed.3» (e : Env) (a : Occurrence) (h : «sem:changed.3» e a) :
    Triple («changed.2/Q» e) a («changed.3/Q» e) :=
  reduce_assignment h (fun t h => («changed.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:changed.4» (e : Env) (a : Occurrence) (h : «sem:changed.4» e a) :
    Triple («changed.3/Q» e) a («changed.4/Q» e) :=
  reduce_assignment h (fun t h => («changed.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:changed.5» (e : Env) (a : Occurrence) (h : «sem:changed.5» e a) :
    Triple («changed.4/Q» e) a (M_count e) :=
  reduce_assignment h (fun t h => («changed.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:changed» (e : Env) (a : Occurrence) (h : «sem:changed» e a) :
    Triple («changed/P» e) a (M_count e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:changed.1» e a1 hs1)) hc1 («tri:changed.2» e a2 hs2)) hc2 («tri:changed.3» e a3 hs3)) hc3 («tri:changed.4» e a4 hs4)) hc4 («tri:changed.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:too_much.1» (e : Env) (a : Occurrence) (h : «sem:too_much.1» e a) :
    Triple («too_much/P» e) a («too_much.1/Q» e) :=
  reduce_assignment h (fun t h => («too_much.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_much.2» (e : Env) (a : Occurrence) (h : «sem:too_much.2» e a) :
    Triple («too_much.1/Q» e) a («too_much.2/Q» e) :=
  reduce_assignment h (fun t h => («too_much.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_much.3» (e : Env) (a : Occurrence) (h : «sem:too_much.3» e a) :
    Triple («too_much.2/Q» e) a (M_judge e) :=
  reduce_assignment h (fun t h => («too_much.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_much» (e : Env) (a : Occurrence) (h : «sem:too_much» e a) :
    Triple («too_much/P» e) a (M_judge e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:too_much.1» e a1 hs1)) hc1 («tri:too_much.2» e a2 hs2)) hc2 («tri:too_much.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:too_little.1» (e : Env) (a : Occurrence) (h : «sem:too_little.1» e a) :
    Triple («too_little/P» e) a («too_little.1/Q» e) :=
  reduce_assignment h (fun t h => («too_little.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_little.2» (e : Env) (a : Occurrence) (h : «sem:too_little.2» e a) :
    Triple («too_little.1/Q» e) a («too_little.2/Q» e) :=
  reduce_assignment h (fun t h => («too_little.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_little.3» (e : Env) (a : Occurrence) (h : «sem:too_little.3» e a) :
    Triple («too_little.2/Q» e) a (M_judge e) :=
  reduce_assignment h (fun t h => («too_little.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:too_little» (e : Env) (a : Occurrence) (h : «sem:too_little» e a) :
    Triple («too_little/P» e) a (M_judge e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:too_little.1» e a1 hs1)) hc1 («tri:too_little.2» e a2 hs2)) hc2 («tri:too_little.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:in_tolerance.1» (e : Env) (a : Occurrence) (h : «sem:in_tolerance.1» e a) :
    Triple («in_tolerance/P» e) a («in_tolerance.1/Q» e) :=
  reduce_assignment h (fun t h => («in_tolerance.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:in_tolerance.2» (e : Env) (a : Occurrence) (h : «sem:in_tolerance.2» e a) :
    Triple («in_tolerance.1/Q» e) a («in_tolerance.2/Q» e) :=
  reduce_assignment h (fun t h => («in_tolerance.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:in_tolerance.3» (e : Env) (a : Occurrence) (h : «sem:in_tolerance.3» e a) :
    Triple («in_tolerance.2/Q» e) a (M_judge e) :=
  reduce_assignment h (fun t h => («in_tolerance.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:in_tolerance» (e : Env) (a : Occurrence) (h : «sem:in_tolerance» e a) :
    Triple («in_tolerance/P» e) a (M_judge e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:in_tolerance.1» e a1 hs1)) hc1 («tri:in_tolerance.2» e a2 hs2)) hc2 («tri:in_tolerance.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:basal_over.1» (e : Env) (a : Occurrence) (h : «sem:basal_over.1» e a) :
    Triple («basal_over/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («basal_over/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («basal_over.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:basal_over» (e : Env) (a : Occurrence) (h : «sem:basal_over» e a) :
    Triple («basal_over/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:basal_over.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:basal_under.1» (e : Env) (a : Occurrence) (h : «sem:basal_under.1» e a) :
    Triple («basal_under/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («basal_under/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («basal_under.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:basal_under» (e : Env) (a : Occurrence) (h : «sem:basal_under» e a) :
    Triple («basal_under/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:basal_under.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:bolus_over.1» (e : Env) (a : Occurrence) (h : «sem:bolus_over.1» e a) :
    Triple («bolus_over/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («bolus_over/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bolus_over.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bolus_over» (e : Env) (a : Occurrence) (h : «sem:bolus_over» e a) :
    Triple («bolus_over/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:bolus_over.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:bolus_under.1» (e : Env) (a : Occurrence) (h : «sem:bolus_under.1» e a) :
    Triple («bolus_under/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («bolus_under/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bolus_under.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bolus_under» (e : Env) (a : Occurrence) (h : «sem:bolus_under» e a) :
    Triple («bolus_under/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:bolus_under.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:square_bolus_over.1» (e : Env) (a : Occurrence) (h : «sem:square_bolus_over.1» e a) :
    Triple («square_bolus_over/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («square_bolus_over/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («square_bolus_over.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_bolus_over» (e : Env) (a : Occurrence) (h : «sem:square_bolus_over» e a) :
    Triple («square_bolus_over/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:square_bolus_over.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:square_bolus_under.1» (e : Env) (a : Occurrence) (h : «sem:square_bolus_under.1» e a) :
    Triple («square_bolus_under/P» e) a (M_checking e) :=
  (reduce_send_event_port (M := («square_bolus_under/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («square_bolus_under.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_bolus_under» (e : Env) (a : Occurrence) (h : «sem:square_bolus_under» e a) :
    Triple («square_bolus_under/P» e) a (M_checking e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:square_bolus_under.1» e a1 hs1))
       hd (fun _ h => h)

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:basal_over.1@basal_over.1» (e : Env) (a : Occurrence) (h : «sem:basal_over.1» e a) (hP : («basal_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.basal_overinfusion (effectiveEnd snd) ∧ («basal_overinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («basal_over.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:basal_over.1@basal_over» (e : Env) (a : Occurrence) (h : «sem:basal_over» e a) (hP : («basal_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.basal_overinfusion (effectiveEnd snd) ∧ («basal_overinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:basal_over.1@basal_over.1» e a1 hs1 p1

theorem «out:basal_under.1@basal_under.1» (e : Env) (a : Occurrence) (h : «sem:basal_under.1» e a) (hP : («basal_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.basal_underinfusion (effectiveEnd snd) ∧ («basal_underinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («basal_under.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:basal_under.1@basal_under» (e : Env) (a : Occurrence) (h : «sem:basal_under» e a) (hP : («basal_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.basal_underinfusion (effectiveEnd snd) ∧ («basal_underinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:basal_under.1@basal_under.1» e a1 hs1 p1

theorem «out:bolus_over.1@bolus_over.1» (e : Env) (a : Occurrence) (h : «sem:bolus_over.1» e a) (hP : («bolus_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_overinfusion (effectiveEnd snd) ∧ («bolus_overinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («bolus_over.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:bolus_over.1@bolus_over» (e : Env) (a : Occurrence) (h : «sem:bolus_over» e a) (hP : («bolus_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_overinfusion (effectiveEnd snd) ∧ («bolus_overinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:bolus_over.1@bolus_over.1» e a1 hs1 p1

theorem «out:bolus_under.1@bolus_under.1» (e : Env) (a : Occurrence) (h : «sem:bolus_under.1» e a) (hP : («bolus_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_underinfusion (effectiveEnd snd) ∧ («bolus_underinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («bolus_under.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:bolus_under.1@bolus_under» (e : Env) (a : Occurrence) (h : «sem:bolus_under» e a) (hP : («bolus_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_underinfusion (effectiveEnd snd) ∧ («bolus_underinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:bolus_under.1@bolus_under.1» e a1 hs1 p1

theorem «out:square_bolus_over.1@square_bolus_over.1» (e : Env) (a : Occurrence) (h : «sem:square_bolus_over.1» e a) (hP : («square_bolus_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.square_bolus_overinfusion (effectiveEnd snd) ∧ («square_bolus_overinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («square_bolus_over.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_bolus_over.1@square_bolus_over» (e : Env) (a : Occurrence) (h : «sem:square_bolus_over» e a) (hP : («square_bolus_over/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.square_bolus_overinfusion (effectiveEnd snd) ∧ («square_bolus_overinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:square_bolus_over.1@square_bolus_over.1» e a1 hs1 p1

theorem «out:square_bolus_under.1@square_bolus_under.1» (e : Env) (a : Occurrence) (h : «sem:square_bolus_under.1» e a) (hP : («square_bolus_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.square_bolus_underinfusion (effectiveEnd snd) ∧ («square_bolus_underinfusion/M» e) (birth snd) :=
  ⟨a, h.2, («square_bolus_under.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_bolus_under.1@square_bolus_under» (e : Env) (a : Occurrence) (h : «sem:square_bolus_under» e a) (hP : («square_bolus_under/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.square_bolus_underinfusion (effectiveEnd snd) ∧ («square_bolus_underinfusion/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:square_bolus_under.1@square_bolus_under.1» e a1 hs1 p1

end

/-! ## Its state machine -/

inductive State | powerOn | checking | compare | count | judge | judge_basal | judge_bolus | judge_square_bolus | no_fault

inductive Trans
  | begin
  | each_period
  | same
  | changed
  | too_much
  | too_little
  | in_tolerance
  | is_basal
  | is_bolus
  | is_square_bolus
  | unchecked
  | basal_over
  | basal_under
  | basal_well
  | bolus_over
  | bolus_under
  | bolus_well
  | square_bolus_over
  | square_bolus_under
  | square_bolus_well
  | checked

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .checking => (M_checking e)
  | .compare => (M_compare e)
  | .count => (M_count e)
  | .judge => (M_judge e)
  | .judge_basal => (M_judge_basal e)
  | .judge_bolus => (M_judge_bolus e)
  | .judge_square_bolus => (M_judge_square_bolus e)
  | .no_fault => (M_no_fault e)

/-- What holds of a state when a transition leaving it is taken:  its assertion, but AGED for a
history, which held at the state's entry, a period before. -/
def dispatch (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .checking => (D_checking e)
  | .compare => (M_compare e)
  | .count => (M_count e)
  | .judge => (M_judge e)
  | .judge_basal => (M_judge_basal e)
  | .judge_bolus => (M_judge_bolus e)
  | .judge_square_bolus => (M_judge_square_bolus e)
  | .no_fault => (M_no_fault e)

def source : Trans → State
  | .begin => .powerOn
  | .each_period => .checking
  | .same => .compare
  | .changed => .compare
  | .too_much => .count
  | .too_little => .count
  | .in_tolerance => .count
  | .is_basal => .judge
  | .is_bolus => .judge
  | .is_square_bolus => .judge
  | .unchecked => .judge
  | .basal_over => .judge_basal
  | .basal_under => .judge_basal
  | .basal_well => .judge_basal
  | .bolus_over => .judge_bolus
  | .bolus_under => .judge_bolus
  | .bolus_well => .judge_bolus
  | .square_bolus_over => .judge_square_bolus
  | .square_bolus_under => .judge_square_bolus
  | .square_bolus_well => .judge_square_bolus
  | .checked => .no_fault

def target : Trans → State
  | .begin => .checking
  | .each_period => .compare
  | .same => .count
  | .changed => .count
  | .too_much => .judge
  | .too_little => .judge
  | .in_tolerance => .judge
  | .is_basal => .judge_basal
  | .is_bolus => .judge_bolus
  | .is_square_bolus => .judge_square_bolus
  | .unchecked => .no_fault
  | .basal_over => .checking
  | .basal_under => .checking
  | .basal_well => .no_fault
  | .bolus_over => .checking
  | .bolus_under => .checking
  | .bolus_well => .no_fault
  | .square_bolus_over => .checking
  | .square_bolus_under => .checking
  | .square_bolus_well => .no_fault
  | .checked => .checking

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .each_period, o => (X_each_period e o)
  | .same, _ => (X_same e)
  | .changed, _ => (X_changed e)
  | .too_much, _ => (X_too_much e)
  | .too_little, _ => (X_too_little e)
  | .in_tolerance, _ => (X_in_tolerance e)
  | .is_basal, _ => (X_is_basal e)
  | .is_bolus, _ => (X_is_bolus e)
  | .is_square_bolus, _ => (X_is_square_bolus e)
  | .unchecked, _ => (X_unchecked e)
  | .basal_over, _ => (X_basal_over e)
  | .basal_under, _ => (X_basal_under e)
  | .basal_well, _ => (X_basal_well e)
  | .bolus_over, _ => (X_bolus_over e)
  | .bolus_under, _ => (X_bolus_under e)
  | .bolus_well, _ => (X_bolus_well e)
  | .square_bolus_over, _ => (X_square_bolus_over e)
  | .square_bolus_under, _ => (X_square_bolus_under e)
  | .square_bolus_well, _ => (X_square_bolus_well e)
  | .checked, _ => (fun _ => True)

def complete : State → Prop
  | .powerOn => False
  | .checking => True
  | .compare => False
  | .count => False
  | .judge => False
  | .judge_basal => False
  | .judge_bolus => False
  | .judge_square_bolus => False
  | .no_fault => False

def execution : State → Prop
  | .powerOn => True
  | .checking => False
  | .compare => True
  | .count => True
  | .judge => True
  | .judge_basal => True
  | .judge_bolus => True
  | .judge_square_bolus => True
  | .no_fault => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, a => (M_checking e) (birth a) → (M_checking e) (effectiveEnd a)
  | .each_period, _, a => (M_compare e) (birth a) → (M_compare e) (effectiveEnd a)
  | .same, _, a => (M_count e) (birth a) → (M_count e) (effectiveEnd a)
  | .changed, _, a => ∃ eff : Occurrence, CarryTest («changed/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:changed» e eff
  | .too_much, _, a => ∃ eff : Occurrence, CarryTest («too_much/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:too_much» e eff
  | .too_little, _, a => ∃ eff : Occurrence, CarryTest («too_little/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:too_little» e eff
  | .in_tolerance, _, a => ∃ eff : Occurrence, CarryTest («in_tolerance/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:in_tolerance» e eff
  | .is_basal, _, a => (M_judge_basal e) (birth a) → (M_judge_basal e) (effectiveEnd a)
  | .is_bolus, _, a => (M_judge_bolus e) (birth a) → (M_judge_bolus e) (effectiveEnd a)
  | .is_square_bolus, _, a => (M_judge_square_bolus e) (birth a) → (M_judge_square_bolus e) (effectiveEnd a)
  | .unchecked, _, a => (M_no_fault e) (birth a) → (M_no_fault e) (effectiveEnd a)
  | .basal_over, _, a => ∃ eff : Occurrence, CarryTest («basal_over/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:basal_over» e eff
  | .basal_under, _, a => ∃ eff : Occurrence, CarryTest («basal_under/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:basal_under» e eff
  | .basal_well, _, a => (M_no_fault e) (birth a) → (M_no_fault e) (effectiveEnd a)
  | .bolus_over, _, a => ∃ eff : Occurrence, CarryTest («bolus_over/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bolus_over» e eff
  | .bolus_under, _, a => ∃ eff : Occurrence, CarryTest («bolus_under/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bolus_under» e eff
  | .bolus_well, _, a => (M_no_fault e) (birth a) → (M_no_fault e) (effectiveEnd a)
  | .square_bolus_over, _, a => ∃ eff : Occurrence, CarryTest («square_bolus_over/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_bolus_over» e eff
  | .square_bolus_under, _, a => ∃ eff : Occurrence, CarryTest («square_bolus_under/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_bolus_under» e eff
  | .square_bolus_well, _, a => (M_no_fault e) (birth a) → (M_no_fault e) (effectiveEnd a)
  | .checked, _, a => (M_checking e) (birth a) → (M_checking e) (effectiveEnd a)

/-- Flow_Rate_Checker.i's state machine as `PO.Machine` sees it. -/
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

open FRC_2.Flow_Rate_Checker.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> checking
    exact triple_no_effect hp (fun t h => (begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.1))
  · -- each_period:  checking -> compare
    exact triple_no_effect hp (fun t h => (each_period _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- same:  compare -> count
    exact triple_no_effect hp (fun t h => (same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- changed:  compare -> count
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.changed o t → («changed/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:changed» e eff hs (hc (hpre _ hP))
  · -- too_much:  count -> judge
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.too_much o t → («too_much/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:too_much» e eff hs (hc (hpre _ hP))
  · -- too_little:  count -> judge
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.too_little o t → («too_little/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:too_little» e eff hs (hc (hpre _ hP))
  · -- in_tolerance:  count -> judge
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.in_tolerance o t → («in_tolerance/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:in_tolerance» e eff hs (hc (hpre _ hP))
  · -- is_basal:  judge -> judge_basal
    exact triple_no_effect hp (fun t h => (is_basal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- is_bolus:  judge -> judge_bolus
    exact triple_no_effect hp (fun t h => (is_bolus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- is_square_bolus:  judge -> judge_square_bolus
    exact triple_no_effect hp (fun t h => (is_square_bolus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- unchecked:  judge -> no_fault
    exact triple_no_effect hp (fun t h => (unchecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- basal_over:  judge_basal -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.basal_over o t → («basal_over/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:basal_over» e eff hs (hc (hpre _ hP))
  · -- basal_under:  judge_basal -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.basal_under o t → («basal_under/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:basal_under» e eff hs (hc (hpre _ hP))
  · -- basal_well:  judge_basal -> no_fault
    exact triple_no_effect hp (fun t h => (basal_well _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- bolus_over:  judge_bolus -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bolus_over o t → («bolus_over/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:bolus_over» e eff hs (hc (hpre _ hP))
  · -- bolus_under:  judge_bolus -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bolus_under o t → («bolus_under/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:bolus_under» e eff hs (hc (hpre _ hP))
  · -- bolus_well:  judge_bolus -> no_fault
    exact triple_no_effect hp (fun t h => (bolus_well _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- square_bolus_over:  judge_square_bolus -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_bolus_over o t → («square_bolus_over/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:square_bolus_over» e eff hs (hc (hpre _ hP))
  · -- square_bolus_under:  judge_square_bolus -> checking
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_bolus_under o t → («square_bolus_under/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:square_bolus_under» e eff hs (hc (hpre _ hP))
  · -- square_bolus_well:  judge_square_bolus -> no_fault
    exact triple_no_effect hp (fun t h => (square_bolus_well _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- checked:  no_fault -> checking
    exact triple_no_effect hp (fun t h => (checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.1))

open FRC_2.Flow_Rate_Checker.i in
/-- Flow_Rate_Checker.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («compare/serban» e) t := (compare_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.same, rfl, fun _ => h⟩
      · exact ⟨.changed, rfl, fun _ => h⟩
    · have h : («count/serban» e) t := (count_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.too_much, rfl, fun _ => h⟩
      · exact ⟨.too_little, rfl, fun _ => h⟩
      · exact ⟨.in_tolerance, rfl, fun _ => h⟩
    · have h : («judge/serban» e) t := (judge_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h | h
      · exact ⟨.is_basal, rfl, fun _ => h⟩
      · exact ⟨.is_bolus, rfl, fun _ => h⟩
      · exact ⟨.is_square_bolus, rfl, fun _ => h⟩
      · exact ⟨.unchecked, rfl, fun _ => h⟩
    · have h : («judge_basal/serban» e) t := (judge_basal_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.basal_over, rfl, fun _ => h⟩
      · exact ⟨.basal_under, rfl, fun _ => h⟩
      · exact ⟨.basal_well, rfl, fun _ => h⟩
    · have h : («judge_bolus/serban» e) t := (judge_bolus_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.bolus_over, rfl, fun _ => h⟩
      · exact ⟨.bolus_under, rfl, fun _ => h⟩
      · exact ⟨.bolus_well, rfl, fun _ => h⟩
    · have h : («judge_square_bolus/serban» e) t := (judge_square_bolus_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.square_bolus_over, rfl, fun _ => h⟩
      · exact ⟨.square_bolus_under, rfl, fun _ => h⟩
      · exact ⟨.square_bolus_well, rfl, fun _ => h⟩
    · exact ⟨.checked, rfl, fun _ => trivial⟩

/-- **Flow_Rate_Checker.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem FRC_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `basal_over` is taken, its send `basal_over.1` via `basal_overinfusion` is performed, with `basal_overinfusion`'s guaranty true when it starts. -/
theorem «sends:basal_over.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.basal_over) :
    ∃ snd : Occurrence, Occurs e.basal_overinfusion (effectiveEnd snd) ∧ («basal_overinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.basal_over (r.stateOcc i) t → («basal_over/P» e) t := fun t h => h
  exact «out:basal_over.1@basal_over» e eff hs (hc (hpre _ hP))

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `basal_under` is taken, its send `basal_under.1` via `basal_underinfusion` is performed, with `basal_underinfusion`'s guaranty true when it starts. -/
theorem «sends:basal_under.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.basal_under) :
    ∃ snd : Occurrence, Occurs e.basal_underinfusion (effectiveEnd snd) ∧ («basal_underinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.basal_under (r.stateOcc i) t → («basal_under/P» e) t := fun t h => h
  exact «out:basal_under.1@basal_under» e eff hs (hc (hpre _ hP))

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `bolus_over` is taken, its send `bolus_over.1` via `bolus_overinfusion` is performed, with `bolus_overinfusion`'s guaranty true when it starts. -/
theorem «sends:bolus_over.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bolus_over) :
    ∃ snd : Occurrence, Occurs e.bolus_overinfusion (effectiveEnd snd) ∧ («bolus_overinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bolus_over (r.stateOcc i) t → («bolus_over/P» e) t := fun t h => h
  exact «out:bolus_over.1@bolus_over» e eff hs (hc (hpre _ hP))

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `bolus_under` is taken, its send `bolus_under.1` via `bolus_underinfusion` is performed, with `bolus_underinfusion`'s guaranty true when it starts. -/
theorem «sends:bolus_under.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bolus_under) :
    ∃ snd : Occurrence, Occurs e.bolus_underinfusion (effectiveEnd snd) ∧ («bolus_underinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bolus_under (r.stateOcc i) t → («bolus_under/P» e) t := fun t h => h
  exact «out:bolus_under.1@bolus_under» e eff hs (hc (hpre _ hP))

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `square_bolus_over` is taken, its send `square_bolus_over.1` via `square_bolus_overinfusion` is performed, with `square_bolus_overinfusion`'s guaranty true when it starts. -/
theorem «sends:square_bolus_over.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_bolus_over) :
    ∃ snd : Occurrence, Occurs e.square_bolus_overinfusion (effectiveEnd snd) ∧ («square_bolus_overinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_bolus_over (r.stateOcc i) t → («square_bolus_over/P» e) t := fun t h => h
  exact «out:square_bolus_over.1@square_bolus_over» e eff hs (hc (hpre _ hP))

open FRC_2.Flow_Rate_Checker.i in
/-- Whenever `square_bolus_under` is taken, its send `square_bolus_under.1` via `square_bolus_underinfusion` is performed, with `square_bolus_underinfusion`'s guaranty true when it starts. -/
theorem «sends:square_bolus_under.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_bolus_under) :
    ∃ snd : Occurrence, Occurs e.square_bolus_underinfusion (effectiveEnd snd) ∧ («square_bolus_underinfusion/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (FRC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_bolus_under (r.stateOcc i) t → («square_bolus_under/P» e) t := fun t h => h
  exact «out:square_bolus_under.1@square_bolus_under» e eff hs (hc (hpre _ hP))

end FRC
