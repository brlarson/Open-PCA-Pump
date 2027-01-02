import PO
import PCA_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# PCA:  Rate_Controller.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `PCA_0.po` .. `PCA_2.po`, its obligations
proved in `PCA_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Rate_Controller.i's state machine as `PO.Machine` sees it:  16 states, 12 of them complete,
  and 57 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `PCA_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace PCA

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Rate_Controller.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop
  begin_infusion : Occurrence
  patient_request_not_too_soon : Occurrence
  at_max_drug_per_hour : Occurrence
  PATIENT_BUTTON_REQUEST : KerML.Root.Element
  iPCA_Assertions : Occurrence
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  la : KerML.Root.Element
  Rate_Controller : Occurrence
  LAST_ACTION_A : KerML.Root.Element
  square_duration : KerML.Root.Element
  SQUARE_BOLUS_DURATION : KerML.Root.Element
  RxOKAY : KerML.Root.Element
  Samples_Per_Hour : KerML.Root.Element
  iPCA_Properties : Occurrence
  Period : ℝ
  INFUSION_RATE : KerML.Root.Element
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  patient_bolus_rate : Occurrence
  SQUARE_BOLUS_RATE : KerML.Root.Element
  square_bolus_rate : Occurrence
  BASAL_RATE : KerML.Root.Element
  basal_rate : Occurrence
  PRESCRIBED_VTBI : KerML.Root.Element
  vtbi : Occurrence
  minimum_time_between_bolus : Occurrence
  Prime_Rate : KerML.Root.Element
  Max_Rate : KerML.Root.Element
  Maximum_Bolus_Duration : KerML.Root.Element
  KVO_Rate : KerML.Root.Element
  pb_duration : KerML.Root.Element
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  begin_priming : Occurrence
  end_priming : Occurrence
  hw_detected_failure : Occurrence
  stop_pumping_completely : Occurrence
  pump_at_KVO_rate : Occurrence
  begin_flushing : Occurrence
  halt_infusion : Occurrence
  cp_clinician_request_bolus : Occurrence
  cp_bolus_duration : Occurrence
  network_KVO_rate : Occurrence
  square_remaining : KerML.Root.Element
  end_flushing : Occurrence
  infusion_flow_rate : Occurrence
  Pumping_Mode : Occurrence
  bolus_refused : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (∀ (x : Time), Assert.DSLAnd.conj (PATIENT_REQUEST_NOT_TOO_SOON x →
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem)
    (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get
    iPCA_Assertions MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (seconds t) (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem) (Assert.DSLNot.neg (∃
    (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t)))) → PATIENT_REQUEST_NOT_TOO_SOON x))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Rate_Controller la condNow) (Get iPCA_Assertions
    LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get Rate_Controller
    square_duration condNow)) (realOf (Get iPCA_Assertions SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond begin_infusion) condNow → Assert.DSLEq.eq
    (Get iPCA_Assertions RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond patient_request_not_too_soon) condNow → PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i
    ∈ Set.Icc (1 : ℕ) (valNat (Get iPCA_Properties Samples_Per_Hour condNow))}.indicator (fun
    (i : ℕ) => (fun (condNow : Time) => realOf (Get iPCA_Assertions INFUSION_RATE condNow)) (ago
    Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Rate_Controller
    PATIENT_BOLUS_RATE condNow) (GetIn patient_bolus_rate itm value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get Rate_Controller SQUARE_BOLUS_RATE condNow) (GetIn square_bolus_rate itm
    value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Rate_Controller BASAL_RATE condNow)
    (GetIn basal_rate itm value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Rate_Controller
    PRESCRIBED_VTBI condNow) (GetIn vtbi itm value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn square_bolus_rate itm value condNow)) (realOf (Get iPCA_Assertions
    SQUARE_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    patient_bolus_rate itm value condNow)) (realOf (Get iPCA_Assertions PATIENT_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn basal_rate itm value condNow))
    (realOf (Get iPCA_Assertions BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn vtbi itm value condNow)) (realOf (Get iPCA_Assertions PRESCRIBED_VTBI condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn minimum_time_between_bolus itm value
    condNow)) (realOf (Get iPCA_Assertions MINIMUM_TIME_BETWEEN_BOLUS condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get iPCA_Properties Prime_Rate condNow)) (1 / 6000000 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Properties Max_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get iPCA_Properties
    Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLEq.eq (realOf (Get iPCA_Properties
    KVO_Rate condNow)) (1 / 3600000000 : ℝ)))))))))))))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << I[[Rate_Controller::la,now]] = LastAction::PowerOn >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")

/-- `M_WaitForRx`:  << HALT() >> -/
def M_WaitForRx (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn"))))

/-- `M_CheckPBR`:  << HALT() and RxOKAY() >> -/
def M_CheckPBR (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `M_RxApproved`:  << HALT() and RxOKAY() and PB_DURATION_A() >> -/
def M_RxApproved (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))))

/-- `M_Priming`:  << PRIME_RATE() and PB_DURATION_A() >> -/
def M_Priming (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `M_WaitForStart`:  << HALT() and PB_DURATION_A() >> -/
def M_WaitForStart (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `M_PumpBasalRate`:  << BASAL_RATE_A() and PB_DURATION_A() >> -/
def M_PumpBasalRate (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))

/-- `M_PumpPatientButtonVTBI`:  << PB_RATE() and PB_DURATION_A() >> -/
def M_PumpPatientButtonVTBI (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `M_PumpCCBRate`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def M_PumpCCBRate (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))))

/-- `M_ButtonDuringSquare`:  << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def M_ButtonDuringSquare (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf
    (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `M_PumpKVORate`:  << KVO_RATE() and PB_DURATION_A() >> -/
def M_PumpKVORate (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLEq.eq (realOf (Get
    e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))

/-- `M_Flushing`:  << PRIME_RATE() >> -/
def M_Flushing (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming")

/-- `pbr0`s guard. -/
def X_pbr0 (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (0 : ℕ)) (Assert.DSLLe.le (realOf (GetIn e.square_bolus_rate e.itm e.value condNow)) (0 : ℕ))

/-- `pbrok`s guard. -/
def X_pbrok (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.patient_bolus_rate e.itm e.value
    condNow))) (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.square_bolus_rate e.itm e.value condNow)))

/-- `square_refused`s guard. -/
def X_square_refused (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.square_duration condNow)) (0.0 : ℝ)) (Assert.DSLLt.lt (realOf (Get e.Rate_Controller
    e.square_duration condNow)) (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)))) (Assert.DSLLt.lt (21600 : ℕ) (realOf (Get e.Rate_Controller e.square_duration
    condNow)))

/-- `square_bolus`s guard. -/
def X_square_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0.0 : ℝ) (realOf (Get e.Rate_Controller
    e.square_duration condNow))) (Assert.DSLLe.le (realOf (GetIn e.minimum_time_between_bolus e.itm
    e.value condNow)) (realOf (Get e.Rate_Controller e.square_duration condNow)))) (Assert.DSLLe.le
    (realOf (Get e.Rate_Controller e.square_duration condNow)) (21600 : ℕ))

/-- `rxo`'s condition (its source's occurrence `o`). -/
def X_rxo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_infusion e.incomingBuffer e.elements u))))

/-- `rxpri`'s condition (its source's occurrence `o`). -/
def X_rxpri (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_priming e.incomingBuffer e.elements u))))

/-- `prd_end_priming`'s condition (its source's occurrence `o`). -/
def X_prd_end_priming (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.end_priming) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.end_priming e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.end_priming) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.end_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut {e.begin_priming}
    (6.0 : ℝ) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_at_KVO_rate e.incomingBuffer e.elements u))))))))

/-- `prd_timeout`'s condition (its source's occurrence `o`). -/
def X_prd_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.end_priming) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.end_priming
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut {e.begin_priming} (6.0 : ℝ) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_at_KVO_rate e.incomingBuffer e.elements u))))))))

/-- `pri`'s condition (its source's occurrence `o`). -/
def X_pri (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `sap`'s condition (its source's occurrence `o`). -/
def X_sap (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `patient_button`'s condition (its source's occurrence `o`). -/
def X_patient_button (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_request_not_too_soon) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.patient_request_not_too_soon e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_bolus_duration) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_bolus_duration e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `vtbi_delivered`'s condition (its source's occurrence `o`). -/
def X_vtbi_delivered (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg
    (Assert.DSLOr.disj (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller
    e.pb_duration u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `choose_duration`'s condition (its source's occurrence `o`). -/
def X_choose_duration (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_bolus_duration)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_bolus_duration) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `square_request`'s condition (its source's occurrence `o`). -/
def X_square_request (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_bolus_duration) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_bolus_duration e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `square_delivered`'s condition (its source's occurrence `o`). -/
def X_square_delivered (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (ElapsedSince o (realOf (Get e.Rate_Controller e.square_remaining condNow))
    condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (ElapsedSince o
    (realOf (Get e.Rate_Controller e.square_remaining u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `pb_square`'s condition (its source's occurrence `o`). -/
def X_pb_square (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_request_not_too_soon) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.patient_request_not_too_soon e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (ElapsedSince o (realOf (Get e.Rate_Controller
    e.square_remaining u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `pb_square_delivered`'s condition (its source's occurrence `o`). -/
def X_pb_square_delivered (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) condNow) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg
    (Assert.DSLOr.disj (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller
    e.pb_duration u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_ButtonDuringSquare_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_ButtonDuringSquare_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_ButtonDuringSquare_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_ButtonDuringSquare_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (TimedOut {e.patient_request_not_too_soon} (realOf
    (Get e.Rate_Controller e.pb_duration u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_PumpCCBRate_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpCCBRate_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (ElapsedSince o (realOf (Get e.Rate_Controller e.square_remaining u)) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `alarm_halt_PumpCCBRate_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpCCBRate_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (ElapsedSince o (realOf (Get e.Rate_Controller
    e.square_remaining u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `alarm_halt_PumpBasalRate_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpBasalRate_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_bolus_duration) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `alarm_halt_PumpBasalRate_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpBasalRate_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_bolus_duration) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_bolus_duration e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpPatientButtonVTBI_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (TimedOut {e.patient_request_not_too_soon} (realOf
    (Get e.Rate_Controller e.pb_duration u)) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_kvo_ButtonDuringSquare`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_ButtonDuringSquare (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `alarm_kvo_PumpCCBRate`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_PumpCCBRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (ElapsedSince o (realOf (Get e.Rate_Controller e.square_remaining u)) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `alarm_kvo_PumpBasalRate`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_PumpBasalRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_bolus_duration) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `alarm_kvo_PumpPatientButtonVTBI`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_PumpPatientButtonVTBI (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `stop_PumpBasalRate`'s condition (its source's occurrence `o`). -/
def X_stop_PumpBasalRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_bolus_duration) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `stop_PumpPatientButtonVTBI`'s condition (its source's occurrence `o`). -/
def X_stop_PumpPatientButtonVTBI (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (TimedOut
    {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `stop_PumpCCBRate`'s condition (its source's occurrence `o`). -/
def X_stop_PumpCCBRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (ElapsedSince
    o (realOf (Get e.Rate_Controller e.square_remaining u)) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `stop_ButtonDuringSquare`'s condition (its source's occurrence `o`). -/
def X_stop_ButtonDuringSquare (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (TimedOut
    {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `stop_PumpKVORate`'s condition (its source's occurrence `o`). -/
def X_stop_PumpKVORate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `alarm_halt_WaitForStart_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_WaitForStart_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_WaitForStart_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_WaitForStart_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `alarm_halt_Priming_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_Priming_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.end_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.end_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (TimedOut {e.begin_priming} (6.0 : ℝ) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u))))))))

/-- `alarm_halt_Priming_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_Priming_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.end_priming) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.end_priming
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut {e.begin_priming} (6.0 : ℝ) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_at_KVO_rate e.incomingBuffer e.elements u))))))))

/-- `alarm_halt_PumpKVORate_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpKVORate_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `alarm_halt_PumpKVORate_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpKVORate_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `alarm_kvo_WaitForStart`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_WaitForStart (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `alarm_kvo_Priming`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_Priming (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.end_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.end_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (TimedOut {e.begin_priming} (6.0 : ℝ) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u))))))))

/-- `network_kvo_PumpBasalRate`'s condition (its source's occurrence `o`). -/
def X_network_kvo_PumpBasalRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_bolus_duration) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_bolus_duration
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.cp_clinician_request_bolus e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))))

/-- `network_kvo_PumpPatientButtonVTBI`'s condition (its source's occurrence `o`). -/
def X_network_kvo_PumpPatientButtonVTBI (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `network_kvo_PumpCCBRate`'s condition (its source's occurrence `o`). -/
def X_network_kvo_PumpCCBRate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (ElapsedSince o (realOf (Get e.Rate_Controller e.square_remaining u)) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.patient_request_not_too_soon e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u))))))))))

/-- `network_kvo_ButtonDuringSquare`'s condition (its source's occurrence `o`). -/
def X_network_kvo_ButtonDuringSquare (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration u)) u)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_KVO_rate e.incomingBuffer e.elements u)))))))))

/-- `resume_network_kvo`'s condition (its source's occurrence `o`). -/
def X_resume_network_kvo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))))))))

/-- `alarm_kvo_PumpNetworkKVORate`'s condition (its source's occurrence `o`). -/
def X_alarm_kvo_PumpNetworkKVORate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))))))))

/-- `alarm_halt_PumpNetworkKVORate_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpNetworkKVORate_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))))))))

/-- `alarm_halt_PumpNetworkKVORate_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_PumpNetworkKVORate_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))))))))

/-- `stop_PumpNetworkKVORate`'s condition (its source's occurrence `o`). -/
def X_stop_PumpNetworkKVORate (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt_infusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.halt_infusion e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.halt_infusion e.incomingBuffer e.elements u))))))))

/-- `flush_WaitForStart`'s condition (its source's occurrence `o`). -/
def X_flush_WaitForStart (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_priming e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_infusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements u)))))))))

/-- `flush_PumpingSuspended`'s condition (its source's occurrence `o`). -/
def X_flush_PumpingSuspended (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.begin_flushing e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.begin_flushing) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.begin_flushing e.incomingBuffer e.elements u))))

/-- `end_flush`'s condition (its source's occurrence `o`). -/
def X_end_flush (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.end_flushing) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.end_flushing e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.end_flushing) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.end_flushing e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `alarm_halt_Flushing_hw_detected_failure`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_Flushing_hw_detected_failure (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.end_flushing) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.end_flushing e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hw_detected_failure e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `alarm_halt_Flushing_stop_pumping_completely`'s condition (its source's occurrence `o`). -/
def X_alarm_halt_Flushing_stop_pumping_completely (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.end_flushing) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.end_flushing e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.hw_detected_failure e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))))))

/-- `CheckPBR/serban`:  << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0) or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0)) or ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0) and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >> -/
def «CheckPBR/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (0 : ℕ)) (Assert.DSLLe.le (realOf (GetIn e.square_bolus_rate e.itm e.value
    condNow)) (0 : ℕ))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn
    e.patient_bolus_rate e.itm e.value condNow))) (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow))))

/-- `CheckDuration/serban`:  << (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0) or (realOf(I[[Rate_Controller::square_duration,now]]) < realOf(I[[minimum_time_between_bolus::itm::value,now]]))) or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) or (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0 ... >> -/
def «CheckDuration/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.square_duration condNow)) (0.0 : ℝ)) (Assert.DSLLt.lt (realOf (Get
    e.Rate_Controller e.square_duration condNow)) (realOf (GetIn e.minimum_time_between_bolus e.itm
    e.value condNow)))) (Assert.DSLLt.lt (21600 : ℕ) (realOf (Get e.Rate_Controller
    e.square_duration condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0.0 : ℝ)
    (realOf (Get e.Rate_Controller e.square_duration condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (realOf (Get e.Rate_Controller
    e.square_duration condNow)))) (Assert.DSLLe.le (realOf (Get e.Rate_Controller e.square_duration
    condNow)) (21600 : ℕ)))

/-- `go.1/Q`:  << HALT() and RATE_OUT() >> -/
def «go.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))

/-- `go.1/W`:  << HALT() and (0 = PUMP_RATE()) >> -/
def «go.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (0 : ℝ) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))

/-- `go.3/Q`:  << HALT() and MODE_OUT() >> -/
def «go.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))

/-- `go.3/W`:  << HALT() and ((PumpingMode::Off) = PUMPING_MODE()) >> -/
def «go.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLEq.eq (enumItem "PumpingMode" "Off") (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal"))

/-- `infusion_flow_rate/V`:  << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >> -/
def «infusion_flow_rate/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))

/-- `Pumping_Mode/V`:  << I[[Pumping_Mode::itm::value,now]] = PUMPING_MODE() >> -/
def «Pumping_Mode/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")

/-- `rxo.1/Q`:  << HALT() and begin_infusion@now >> -/
def «rxo.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow)

/-- `pbrok/P`:  << (HALT() and RxOKAY()) and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0) and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >> -/
def «pbrok/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn"))))) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.patient_bolus_rate e.itm e.value
    condNow))) (Assert.DSLLt.lt (0 : ℕ) (realOf (GetIn e.square_bolus_rate e.itm e.value condNow))))

/-- `pbrok.1/W`:  << HALT() and RxOKAY() and ((realOf(I[[vtbi::itm::value,now]]) / realOf(I[[patient_bolus_rate::itm::value,now]])) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) >> -/
def «pbrok.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow) / realOf (GetIn
    e.patient_bolus_rate e.itm e.value condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))))

/-- `rxpri.1/Q`:  << RxOKAY() and PB_DURATION_A() and begin_priming@now >> -/
def «rxpri.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow))

/-- `rxpri.2/Q`:  << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] = LastAction::StartPriming and PB_DURATION_A() >> -/
def «rxpri.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))))

/-- `rxpri.2/W`:  << begin_priming@now and RxOKAY() and (LastAction::StartPriming) = LastAction::StartPriming and PB_DURATION_A() >> -/
def «rxpri.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "StartPriming") (enumItem
    "LastAction" "StartPriming")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration
    condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))))

/-- `rxpri.3/Q`:  << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >> -/
def «rxpri.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StartPriming")) (Assert.DSLEq.eq (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get
    e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf
    (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)))))

/-- `rxpri.3/W`:  << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and ((1 / 6000000) = PUMP_RATE()) >> -/
def «rxpri.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StartPriming")) (Assert.DSLEq.eq (1 / 6000000 : ℝ) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))))

/-- `rxpri.4/Q`:  << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >> -/
def «rxpri.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "StartPriming")))

/-- `rxpri.5/Q`:  << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >> -/
def «rxpri.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StartPriming")) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm
    e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal"))))

/-- `rxpri.5/W`:  << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and ((PumpingMode::Priming) = PUMPING_MODE()) >> -/
def «rxpri.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StartPriming")) (Assert.DSLEq.eq (enumItem "PumpingMode"
    "Priming") (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))))

/-- `prd_end_priming.1/Q`:  << PRIME_RATE() and PB_DURATION_A() and end_priming@now >> -/
def «prd_end_priming.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.end_priming) condNow))

/-- `prd_end_priming.2/Q`:  << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >> -/
def «prd_end_priming.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "EndPriming"))

/-- `prd_end_priming.2/W`:  << PB_DURATION_A() and (LastAction::EndPriming) = LastAction::EndPriming >> -/
def «prd_end_priming.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "LastAction" "EndPriming") (enumItem
    "LastAction" "EndPriming"))

/-- `prd_end_priming.3/Q`:  << HALT() and PB_DURATION_A() and RATE_OUT() >> -/
def «prd_end_priming.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm
    e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `prd_end_priming.3/W`:  << HALT() and PB_DURATION_A() and (0 = PUMP_RATE()) >> -/
def «prd_end_priming.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (0 : ℝ) (if Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le
    (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `prd_end_priming.5/Q`:  << HALT() and PB_DURATION_A() and MODE_OUT() >> -/
def «prd_end_priming.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow)
    (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")))

/-- `prd_end_priming.5/W`:  << HALT() and PB_DURATION_A() and ((PumpingMode::Off) = PUMPING_MODE()) >> -/
def «prd_end_priming.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "PumpingMode" "Off") (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")))

/-- `pri.1/Q`:  << HALT() and PB_DURATION_A() and begin_priming@now >> -/
def «pri.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow))

/-- `pri.2/Q`:  << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::StartPriming >> -/
def «pri.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "StartPriming")))

/-- `pri.2/W`:  << begin_priming@now and PB_DURATION_A() and (LastAction::StartPriming) = LastAction::StartPriming >> -/
def «pri.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_priming) condNow)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "LastAction" "StartPriming")
    (enumItem "LastAction" "StartPriming")))

/-- `pri.3/Q`:  << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >> -/
def «pri.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get
    e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf
    (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow))))

/-- `pri.3/W`:  << PRIME_RATE() and PB_DURATION_A() and ((1 / 6000000) = PUMP_RATE()) >> -/
def «pri.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (1 / 6000000 : ℝ) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `pri.5/Q`:  << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >> -/
def «pri.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm
    e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))

/-- `pri.5/W`:  << PRIME_RATE() and PB_DURATION_A() and ((PumpingMode::Priming) = PUMPING_MODE()) >> -/
def «pri.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "PumpingMode"
    "Priming") (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")))

/-- `sap.1/Q`:  << HALT() and PB_DURATION_A() and begin_infusion@now >> -/
def «sap.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow))

/-- `sap.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and PB_DURATION_A() >> -/
def «sap.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))))

/-- `sap.2/W`:  << (LastAction::StartButton) = LastAction::StartButton and RxOKAY() and PB_DURATION_A() >> -/
def «sap.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "StartButton") (enumItem "LastAction"
    "StartButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))))

/-- `sap.3/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >> -/
def «sap.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm
    e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `sap.3/W`:  << BASAL_RATE_A() and PB_DURATION_A() and (realOf(I[[basal_rate::itm::value,now]]) = PUMP_RATE()) >> -/
def «sap.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value
    condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `sap.5/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >> -/
def «sap.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow)
    (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")))

/-- `sap.5/W`:  << BASAL_RATE_A() and PB_DURATION_A() and ((PumpingMode::Basal) = PUMPING_MODE()) >> -/
def «sap.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "PumpingMode" "Basal") (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal")))

/-- `patient_button.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >> -/
def «patient_button.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon)
    condNow))

/-- `patient_button.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >> -/
def «patient_button.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `patient_button.2/W`:  << (LastAction::PatientButton) = LastAction::PatientButton and PB_DURATION_A() >> -/
def «patient_button.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "PatientButton") (enumItem
    "LastAction" "PatientButton")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration
    condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))

/-- `patient_button.3/Q`:  << PB_RATE() and PB_DURATION_A() and RATE_OUT() >> -/
def «patient_button.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (realOf (GetIn
    e.infusion_flow_rate e.itm e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get
    e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf
    (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow))))

/-- `patient_button.3/W`:  << PB_RATE() and PB_DURATION_A() and ((if (realOf(I[[patient_bolus_rate::itm::value,now]]) + realOf(I[[basal_rate::itm::value,now]])) - (1 / 6000000) <= 0 then realOf(I[[patient_bolus_rate::itm::value,now]]) + realOf(I[[basal_rate::itm::value,now]]) else (1 / 6000000)) = PUMP_RATE()) >> -/
def «patient_button.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (if Assert.DSLLe.le (realOf
    (GetIn e.patient_bolus_rate e.itm e.value condNow) + realOf (GetIn e.basal_rate e.itm e.value
    condNow) - (1 / 6000000 : ℝ)) (0 : ℕ) then realOf (GetIn e.patient_bolus_rate e.itm e.value
    condNow) + realOf (GetIn e.basal_rate e.itm e.value condNow) else (1 / 6000000 : ℝ)) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `patient_button.5/Q`:  << PB_RATE() and PB_DURATION_A() and MODE_OUT() >> -/
def «patient_button.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm
    e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))

/-- `patient_button.5/W`:  << PB_RATE() and PB_DURATION_A() and ((PumpingMode::Patient_Bolus) = PUMPING_MODE()) >> -/
def «patient_button.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (enumItem "PumpingMode"
    "Patient_Bolus") (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))

/-- `vtbi_delivered.1/W`:  << (LastAction::ResumeBasal) = LastAction::ResumeBasal and PB_DURATION_A() >> -/
def «vtbi_delivered.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "ResumeBasal") (enumItem "LastAction"
    "ResumeBasal")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `vtbi_delivered.1/Q`:  << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >> -/
def «vtbi_delivered.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "ResumeBasal")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `choose_duration.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >> -/
def «choose_duration.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.cp_bolus_duration) condNow))

/-- `square_request.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >> -/
def «square_request.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.cp_clinician_request_bolus)
    condNow))

/-- `square_refused/P`:  << (BASAL_RATE_A() and PB_DURATION_A()) and (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0) or (realOf(I[[Rate_Controller::square_duration,now]]) < realOf(I[[minimum_time_between_bolus::itm::value,now]]))) or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) >> -/
def «square_refused/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SquareBolusDone")))) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))) (Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLLe.le (realOf
    (Get e.Rate_Controller e.square_duration condNow)) (0.0 : ℝ)) (Assert.DSLLt.lt (realOf (Get
    e.Rate_Controller e.square_duration condNow)) (realOf (GetIn e.minimum_time_between_bolus e.itm
    e.value condNow)))) (Assert.DSLLt.lt (21600 : ℕ) (realOf (Get e.Rate_Controller
    e.square_duration condNow))))

/-- `bolus_refused/M`:  << not BOLUS_DURATION_IN_LIMITS() >> -/
def «bolus_refused/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow)))))

/-- `square_bolus/P`:  << (BASAL_RATE_A() and PB_DURATION_A()) and (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0) and (realOf(I[[Rate_Controller::square_duration,now]]) >= realOf(I[[minimum_time_between_bolus::itm::value,now]]))) and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >> -/
def «square_bolus/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SquareBolusDone")))) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt
    (0.0 : ℝ) (realOf (Get e.Rate_Controller e.square_duration condNow))) (Assert.DSLLe.le (realOf
    (GetIn e.minimum_time_between_bolus e.itm e.value condNow)) (realOf (Get e.Rate_Controller
    e.square_duration condNow)))) (Assert.DSLLe.le (realOf (Get e.Rate_Controller e.square_duration
    condNow)) (21600 : ℕ)))

/-- `square_bolus.1/Q`:  << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «square_bolus.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)))))

/-- `square_bolus.3/Q`:  << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «square_bolus.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf
    (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `square_bolus.3/W`:  << (LastAction::StartSquareBolus) = LastAction::StartSquareBolus and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «square_bolus.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "StartSquareBolus") (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `square_bolus.4/Q`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >> -/
def «square_bolus.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))))

/-- `square_bolus.4/W`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and ((if ((realOf(I[[vtbi::itm::value,now]]) / realOf(I[[Rate_Controller::square_duration,now]])) + realOf(I[[basal_rate::itm::value,now]])) - (1 / 6000000) <= 0 then (realOf(I[[vtbi::itm::value,now]]) / realOf(I[[Rate_Controller::square_ ... >> -/
def «square_bolus.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))) (Assert.DSLEq.eq (if Assert.DSLLe.le (realOf (GetIn e.vtbi e.itm e.value condNow) /
    realOf (Get e.Rate_Controller e.square_duration condNow) + realOf (GetIn e.basal_rate e.itm
    e.value condNow) - (1 / 6000000 : ℝ)) (0 : ℕ) then realOf (GetIn e.vtbi e.itm e.value condNow) /
    realOf (Get e.Rate_Controller e.square_duration condNow) + realOf (GetIn e.basal_rate e.itm
    e.value condNow) else (1 / 6000000 : ℝ)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get
    e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf
    (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)))))

/-- `square_bolus.6/Q`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >> -/
def «square_bolus.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))))

/-- `square_bolus.6/W`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and ((PumpingMode::Clinician_Bolus) = PUMPING_MODE()) >> -/
def «square_bolus.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))) (Assert.DSLEq.eq (enumItem "PumpingMode" "Clinician_Bolus") (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))))

/-- `pb_square.1/Q`:  << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and patient_request_not_too_soon@now >> -/
def «pb_square.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow))))) (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow)))

/-- `pb_square.3/Q`:  << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «pb_square.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf
    (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `pb_square.3/W`:  << (LastAction::PatientButton) = LastAction::PatientButton and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «pb_square.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "PatientButton") (enumItem
    "LastAction" "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `pb_square.4/Q`:  << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >> -/
def «pb_square.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm
    e.value condNow)) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))))

/-- `pb_square.4/W`:  << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and ((if (realOf(I[[patient_bolus_rate::itm::value,now]]) + realOf(I[[basal_rate::itm::value,now]])) - (1 / 6000000) <= 0 then realOf(I[[patient_bolus_rate::itm::value,now]]) + realOf(I[[basal_rate::itm::value,now]]) else (1 / 6000000)) =  ... >> -/
def «pb_square.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))) (Assert.DSLEq.eq (if Assert.DSLLe.le (realOf (GetIn
    e.patient_bolus_rate e.itm e.value condNow) + realOf (GetIn e.basal_rate e.itm e.value condNow)
    - (1 / 6000000 : ℝ)) (0 : ℕ) then realOf (GetIn e.patient_bolus_rate e.itm e.value condNow) +
    realOf (GetIn e.basal_rate e.itm e.value condNow) else (1 / 6000000 : ℝ)) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le
    (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))))

/-- `pb_square.6/Q`:  << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >> -/
def «pb_square.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value
    condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))))

/-- `pb_square.6/W`:  << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and ((PumpingMode::Patient_Bolus) = PUMPING_MODE()) >> -/
def «pb_square.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))) (Assert.DSLEq.eq (enumItem "PumpingMode" "Patient_Bolus")
    (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode"
    "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))))

/-- `pb_square_delivered.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «pb_square_delivered.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "ResumeSquareBolus")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ)
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf
    (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `pb_square_delivered.2/W`:  << (LastAction::ResumeSquareBolus) = LastAction::ResumeSquareBolus and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >> -/
def «pb_square_delivered.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "ResumeSquareBolus") (enumItem
    "LastAction" "ResumeSquareBolus")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow))))))

/-- `alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q`:  << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) condNow))

/-- `alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >> -/
def «alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W`:  << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and PB_DURATION_A() >> -/
def «alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "SafetyStopPump") (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration
    condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))

/-- `alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q`:  << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow))

/-- `alarm_halt_PumpCCBRate_hw_detected_failure.1/Q`:  << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) condNow))

/-- `alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q`:  << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) condNow))

/-- `alarm_halt_PumpBasalRate_hw_detected_failure.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow))

/-- `alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely)
    condNow))

/-- `alarm_kvo_ButtonDuringSquare.1/Q`:  << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_ButtonDuringSquare.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.pump_at_KVO_rate) condNow))

/-- `alarm_kvo_ButtonDuringSquare.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >> -/
def «alarm_kvo_ButtonDuringSquare.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `alarm_kvo_ButtonDuringSquare.2/W`:  << (LastAction::KVOalarm) = LastAction::KVOalarm and PB_DURATION_A() >> -/
def «alarm_kvo_ButtonDuringSquare.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "KVOalarm") (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `alarm_kvo_ButtonDuringSquare.3/Q`:  << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >> -/
def «alarm_kvo_ButtonDuringSquare.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq
    (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le
    (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller
    e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `alarm_kvo_ButtonDuringSquare.3/W`:  << KVO_RATE() and PB_DURATION_A() and ((1 / 3600000000) = PUMP_RATE()) >> -/
def «alarm_kvo_ButtonDuringSquare.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (1 /
    3600000000 : ℝ) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow))))

/-- `alarm_kvo_ButtonDuringSquare.5/Q`:  << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >> -/
def «alarm_kvo_ButtonDuringSquare.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq (GetIn
    e.Pumping_Mode e.itm e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))

/-- `alarm_kvo_ButtonDuringSquare.5/W`:  << KVO_RATE() and PB_DURATION_A() and ((PumpingMode::KVO) = PUMPING_MODE()) >> -/
def «alarm_kvo_ButtonDuringSquare.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (Assert.DSLEq.eq
    (enumItem "PumpingMode" "KVO") (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then
    enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))

/-- `alarm_kvo_PumpCCBRate.1/Q`:  << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_PumpCCBRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) condNow))

/-- `alarm_kvo_PumpBasalRate.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_PumpBasalRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) condNow))

/-- `stop_PumpBasalRate.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >> -/
def «stop_PumpBasalRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.halt_infusion) condNow))

/-- `stop_PumpBasalRate.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >> -/
def «stop_PumpBasalRate.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `stop_PumpBasalRate.2/W`:  << (LastAction::StopButton) = LastAction::StopButton and PB_DURATION_A() >> -/
def «stop_PumpBasalRate.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "StopButton") (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `stop_PumpPatientButtonVTBI.1/Q`:  << PB_RATE() and PB_DURATION_A() and halt_infusion@now >> -/
def «stop_PumpPatientButtonVTBI.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.halt_infusion) condNow))

/-- `stop_PumpCCBRate.1/Q`:  << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >> -/
def «stop_PumpCCBRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (interpAt (Assert.DSLCond.toCond e.halt_infusion) condNow))

/-- `stop_PumpKVORate.1/Q`:  << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >> -/
def «stop_PumpKVORate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt
    (Assert.DSLCond.toCond e.halt_infusion) condNow))

/-- `alarm_halt_WaitForStart_hw_detected_failure.1/Q`:  << HALT() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_WaitForStart_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.hw_detected_failure)
    condNow))

/-- `alarm_halt_WaitForStart_stop_pumping_completely.1/Q`:  << HALT() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_WaitForStart_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely)
    condNow))

/-- `alarm_halt_Priming_hw_detected_failure.1/Q`:  << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_Priming_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.hw_detected_failure) condNow))

/-- `alarm_halt_Priming_stop_pumping_completely.1/Q`:  << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_Priming_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow))

/-- `alarm_halt_PumpKVORate_hw_detected_failure.1/Q`:  << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >> -/
def «alarm_halt_PumpKVORate_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt
    (Assert.DSLCond.toCond e.hw_detected_failure) condNow))

/-- `alarm_halt_PumpKVORate_stop_pumping_completely.1/Q`:  << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >> -/
def «alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt
    (Assert.DSLCond.toCond e.stop_pumping_completely) condNow))

/-- `alarm_kvo_WaitForStart.1/Q`:  << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_WaitForStart.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow))
    (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) condNow))

/-- `alarm_kvo_Priming.1/Q`:  << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_Priming.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.pump_at_KVO_rate) condNow))

/-- `network_kvo_PumpBasalRate.1/Q`:  << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >> -/
def «network_kvo_PumpBasalRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeBasal")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SquareBolusDone")))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) condNow))

/-- `network_kvo_PumpBasalRate.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >> -/
def «network_kvo_PumpBasalRate.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `network_kvo_PumpBasalRate.2/W`:  << (LastAction::KVOcommand) = LastAction::KVOcommand and PB_DURATION_A() >> -/
def «network_kvo_PumpBasalRate.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LastAction" "KVOcommand") (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLEq.eq (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf
    (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow)))

/-- `network_kvo_PumpPatientButtonVTBI.1/Q`:  << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >> -/
def «network_kvo_PumpPatientButtonVTBI.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.Rate_Controller
    e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt (Assert.DSLCond.toCond
    e.network_KVO_rate) condNow))

/-- `network_kvo_PumpCCBRate.1/Q`:  << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >> -/
def «network_kvo_PumpCCBRate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus"))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow)))
    (interpAt (Assert.DSLCond.toCond e.network_KVO_rate) condNow))

/-- `resume_network_kvo.1/Q`:  << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >> -/
def «resume_network_kvo.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt
    (Assert.DSLCond.toCond e.begin_infusion) condNow))

/-- `alarm_kvo_PumpNetworkKVORate.1/Q`:  << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >> -/
def «alarm_kvo_PumpNetworkKVORate.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "TooMuchJuice")))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.Rate_Controller e.pb_duration condNow)) (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow))) (interpAt
    (Assert.DSLCond.toCond e.pump_at_KVO_rate) condNow))

/-- `flush_WaitForStart.1/Q`:  << HALT() and begin_flushing@now >> -/
def «flush_WaitForStart.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))))
    (interpAt (Assert.DSLCond.toCond e.begin_flushing) condNow)

/-- `flush_WaitForStart.2/Q`:  << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >> -/
def «flush_WaitForStart.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) condNow) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming"))

/-- `flush_WaitForStart.2/W`:  << begin_flushing@now and (LastAction::StartPriming) = LastAction::StartPriming >> -/
def «flush_WaitForStart.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_flushing) condNow) (Assert.DSLEq.eq
    (enumItem "LastAction" "StartPriming") (enumItem "LastAction" "StartPriming"))

/-- `flush_WaitForStart.3/Q`:  << PRIME_RATE() and RATE_OUT() >> -/
def «flush_WaitForStart.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow))
    (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PowerOn")))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration
    condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)))

/-- `flush_WaitForStart.3/W`:  << PRIME_RATE() and ((1 / 6000000) = PUMP_RATE()) >> -/
def «flush_WaitForStart.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (1 / 6000000 : ℝ) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "PowerOn")))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get
    e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf (Get
    e.Rate_Controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf
    (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if
    Assert.DSLLe.le (realOf (Get e.Rate_Controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.Rate_Controller e.square_duration condNow) + realOf (Get e.Rate_Controller e.BASAL_RATE
    condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.Rate_Controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.Rate_Controller e.square_duration condNow) + realOf
    (Get e.Rate_Controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.Rate_Controller e.BASAL_RATE condNow)))

/-- `flush_WaitForStart.5/Q`:  << PRIME_RATE() and MODE_OUT() >> -/
def «flush_WaitForStart.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (GetIn e.Pumping_Mode e.itm e.value condNow) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la
    condNow) (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton")
    then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq
    (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))

/-- `flush_WaitForStart.5/W`:  << PRIME_RATE() and ((PumpingMode::Priming) = PUMPING_MODE()) >> -/
def «flush_WaitForStart.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (Assert.DSLEq.eq (enumItem "PumpingMode" "Priming") (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "EndPriming")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal"))

/-- `end_flush.1/Q`:  << PRIME_RATE() and end_flushing@now >> -/
def «end_flush.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (interpAt (Assert.DSLCond.toCond e.end_flushing) condNow)

/-- `end_flush.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::EndPriming >> -/
def «end_flush.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")

/-- `end_flush.2/W`:  << (LastAction::EndPriming) = LastAction::EndPriming >> -/
def «end_flush.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LastAction" "EndPriming") (enumItem "LastAction" "EndPriming")

/-- `alarm_halt_Flushing_hw_detected_failure.1/Q`:  << PRIME_RATE() and hw_detected_failure@now >> -/
def «alarm_halt_Flushing_hw_detected_failure.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (interpAt (Assert.DSLCond.toCond e.hw_detected_failure) condNow)

/-- `alarm_halt_Flushing_hw_detected_failure.2/Q`:  << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >> -/
def «alarm_halt_Flushing_hw_detected_failure.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")

/-- `alarm_halt_Flushing_hw_detected_failure.2/W`:  << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump >> -/
def «alarm_halt_Flushing_hw_detected_failure.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LastAction" "SafetyStopPump") (enumItem "LastAction"
    "SafetyStopPump")

/-- `alarm_halt_Flushing_stop_pumping_completely.1/Q`:  << PRIME_RATE() and stop_pumping_completely@now >> -/
def «alarm_halt_Flushing_stop_pumping_completely.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartPriming")) (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) condNow)

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `go.1`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:go.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.2`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:go.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/Q» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.3`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:go.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/W» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.4`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:go.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/Q» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go`:  `// so that what reads the rate and mode has them before priming (2027-01-02) fir` does. -/
def «sem:go» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart (M_powerOn e) a a1 ∧ Carry («go.1/Q» e) a1 a2 ∧ Carry (M_WaitForRx e) a2 a3 ∧ Carry («go.3/Q» e) a3 a4 ∧ CarryDone (M_WaitForRx e) a4 a ∧
    «sem:go.1» e a1 ∧ «sem:go.2» e a2 ∧ «sem:go.3» e a3 ∧ «sem:go.4» e a4

/-- What a performance `a` of `rxo.1`:  `accept AadlEvent via begin_infusion` does. -/
def «sem:rxo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«rxo.1/Q» e) (birth a) → («rxo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxo`:  `first start; then accept AadlEvent via begin_infusion { @Assert{k=AssertKind::po` does. -/
def «sem:rxo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («rxo.1/Q» e) a a1 ∧ CarryDone («rxo.1/Q» e) a1 a ∧
    «sem:rxo.1» e a1

/-- What a performance `a` of `pbrok.1`:  `assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value` does. -/
def «sem:pbrok.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pbrok.1/W» e) (birth a) → (M_RxApproved e) (effectiveEnd a))

/-- What a performance `a` of `pbrok.2`:  `assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value` does. -/
def «sem:pbrok.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_RxApproved e) (birth a) → (M_RxApproved e) (effectiveEnd a))

/-- What a performance `a` of `pbrok`:  `first start; then assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.` does. -/
def «sem:pbrok» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («pbrok/P» e) a a1 ∧ Carry (M_RxApproved e) a1 a2 ∧ CarryDone (M_RxApproved e) a2 a ∧
    «sem:pbrok.1» e a1 ∧ «sem:pbrok.2» e a2

/-- What a performance `a` of `rxpri.1`:  `accept AadlEvent via begin_priming` does. -/
def «sem:rxpri.1» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.1/Q» e) (birth a) → («rxpri.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri.2`:  `assign la := iPCA_Types::LastAction::StartPriming` does. -/
def «sem:rxpri.2» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.2/W» e) (birth a) → («rxpri.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri.3`:  `assign infusion_flow_rate.itm.value := props.Prime_Rate` does. -/
def «sem:rxpri.3» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.3/W» e) (birth a) → («rxpri.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:rxpri.4» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.3/Q» e) (birth a) → («rxpri.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming` does. -/
def «sem:rxpri.5» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.5/W» e) (birth a) → («rxpri.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:rxpri.6» (e : Env) (a : Occurrence) : Prop :=
  ((«rxpri.5/Q» e) (birth a) → («rxpri.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `rxpri`:  `first start; then accept AadlEvent via begin_priming { @Assert{k=AssertKind::pos` does. -/
def «sem:rxpri» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («rxpri.1/Q» e) a a1 ∧ Carry («rxpri.1/Q» e) a1 a2 ∧ Carry («rxpri.2/Q» e) a2 a3 ∧ Carry («rxpri.3/Q» e) a3 a4 ∧ Carry («rxpri.4/Q» e) a4 a5 ∧ Carry («rxpri.5/Q» e) a5 a6 ∧ CarryDone (M_Priming e) a6 a ∧
    «sem:rxpri.1» e a1 ∧ «sem:rxpri.2» e a2 ∧ «sem:rxpri.3» e a3 ∧ «sem:rxpri.4» e a4 ∧ «sem:rxpri.5» e a5 ∧ «sem:rxpri.6» e a6

/-- What a performance `a` of `prd_end_priming.1`:  `accept AadlEvent via end_priming` does. -/
def «sem:prd_end_priming.1» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.1/Q» e) (birth a) → («prd_end_priming.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming.2`:  `assign la := iPCA_Types::LastAction::EndPriming` does. -/
def «sem:prd_end_priming.2» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.2/W» e) (birth a) → («prd_end_priming.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:prd_end_priming.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:prd_end_priming.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:prd_end_priming.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:prd_end_priming.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_end_priming`:  `first start; then accept AadlEvent via end_priming { @Assert{k=AssertKind::post;` does. -/
def «sem:prd_end_priming» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («prd_end_priming.1/Q» e) a a1 ∧ Carry («prd_end_priming.1/Q» e) a1 a2 ∧ Carry («prd_end_priming.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:prd_end_priming.1» e a1 ∧ «sem:prd_end_priming.2» e a2 ∧ «sem:prd_end_priming.3» e a3 ∧ «sem:prd_end_priming.4» e a4 ∧ «sem:prd_end_priming.5» e a5 ∧ «sem:prd_end_priming.6» e a6

/-- What a performance `a` of `prd_timeout.1`:  `assign la := iPCA_Types::LastAction::EndPriming` does. -/
def «sem:prd_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.2/W» e) (birth a) → («prd_end_priming.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_timeout.2`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:prd_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_timeout.3`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:prd_timeout.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_timeout.4`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:prd_timeout.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_timeout.5`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:prd_timeout.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `prd_timeout`:  `first start; then assign la := iPCA_Types::LastAction::EndPriming { @Assert{k=As` does. -/
def «sem:prd_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («prd_end_priming.2/W» e) a a1 ∧ Carry («prd_end_priming.2/Q» e) a1 a2 ∧ Carry («prd_end_priming.3/Q» e) a2 a3 ∧ Carry (M_WaitForStart e) a3 a4 ∧ Carry («prd_end_priming.5/Q» e) a4 a5 ∧ CarryDone (M_WaitForStart e) a5 a ∧
    «sem:prd_timeout.1» e a1 ∧ «sem:prd_timeout.2» e a2 ∧ «sem:prd_timeout.3» e a3 ∧ «sem:prd_timeout.4» e a4 ∧ «sem:prd_timeout.5» e a5

/-- What a performance `a` of `pri.1`:  `accept AadlEvent via begin_priming` does. -/
def «sem:pri.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.1/Q» e) (birth a) → («pri.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri.2`:  `assign la := iPCA_Types::LastAction::StartPriming` does. -/
def «sem:pri.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.2/W» e) (birth a) → («pri.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri.3`:  `assign infusion_flow_rate.itm.value := props.Prime_Rate` does. -/
def «sem:pri.3» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.3/W» e) (birth a) → («pri.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:pri.4» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.3/Q» e) (birth a) → («pri.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming` does. -/
def «sem:pri.5» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.5/W» e) (birth a) → («pri.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:pri.6» (e : Env) (a : Occurrence) : Prop :=
  ((«pri.5/Q» e) (birth a) → («pri.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pri`:  `first start; then accept AadlEvent via begin_priming { @Assert{k=AssertKind::pos` does. -/
def «sem:pri» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («pri.1/Q» e) a a1 ∧ Carry («pri.1/Q» e) a1 a2 ∧ Carry («pri.2/Q» e) a2 a3 ∧ Carry («pri.3/Q» e) a3 a4 ∧ Carry (M_Priming e) a4 a5 ∧ Carry («pri.5/Q» e) a5 a6 ∧ CarryDone (M_Priming e) a6 a ∧
    «sem:pri.1» e a1 ∧ «sem:pri.2» e a2 ∧ «sem:pri.3» e a3 ∧ «sem:pri.4» e a4 ∧ «sem:pri.5» e a5 ∧ «sem:pri.6» e a6

/-- What a performance `a` of `sap.1`:  `accept AadlEvent via begin_infusion` does. -/
def «sem:sap.1» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.1/Q» e) (birth a) → («sap.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap.2`:  `assign la := iPCA_Types::LastAction::StartButton` does. -/
def «sem:sap.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.2/W» e) (birth a) → («sap.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap.3`:  `assign infusion_flow_rate.itm.value := basal_rate.itm.value` does. -/
def «sem:sap.3» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/W» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:sap.4» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/Q» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal` does. -/
def «sem:sap.5» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/W» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:sap.6» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/Q» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sap`:  `first start; then accept AadlEvent via begin_infusion { @Assert{k=AssertKind::po` does. -/
def «sem:sap» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («sap.1/Q» e) a a1 ∧ Carry («sap.1/Q» e) a1 a2 ∧ Carry («sap.2/Q» e) a2 a3 ∧ Carry («sap.3/Q» e) a3 a4 ∧ Carry (M_PumpBasalRate e) a4 a5 ∧ Carry («sap.5/Q» e) a5 a6 ∧ CarryDone (M_PumpBasalRate e) a6 a ∧
    «sem:sap.1» e a1 ∧ «sem:sap.2» e a2 ∧ «sem:sap.3» e a3 ∧ «sem:sap.4» e a4 ∧ «sem:sap.5» e a5 ∧ «sem:sap.6» e a6

/-- What a performance `a` of `patient_button.1`:  `accept AadlEvent via patient_request_not_too_soon` does. -/
def «sem:patient_button.1» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.1/Q» e) (birth a) → («patient_button.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button.2`:  `assign la := iPCA_Types::LastAction::PatientButton` does. -/
def «sem:patient_button.2» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.2/W» e) (birth a) → («patient_button.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button.3`:  `assign infusion_flow_rate.itm.value := if patient_bolus_rate.itm.value + basal_r` does. -/
def «sem:patient_button.3» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.3/W» e) (birth a) → («patient_button.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:patient_button.4» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.3/Q» e) (birth a) → («patient_button.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus` does. -/
def «sem:patient_button.5» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.5/W» e) (birth a) → («patient_button.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:patient_button.6» (e : Env) (a : Occurrence) : Prop :=
  ((«patient_button.5/Q» e) (birth a) → («patient_button.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `patient_button`:  `first start; then accept AadlEvent via patient_request_not_too_soon { @Assert{k=` does. -/
def «sem:patient_button» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («patient_button.1/Q» e) a a1 ∧ Carry («patient_button.1/Q» e) a1 a2 ∧ Carry («patient_button.2/Q» e) a2 a3 ∧ Carry («patient_button.3/Q» e) a3 a4 ∧ Carry (M_PumpPatientButtonVTBI e) a4 a5 ∧ Carry («patient_button.5/Q» e) a5 a6 ∧ CarryDone (M_PumpPatientButtonVTBI e) a6 a ∧
    «sem:patient_button.1» e a1 ∧ «sem:patient_button.2» e a2 ∧ «sem:patient_button.3» e a3 ∧ «sem:patient_button.4» e a4 ∧ «sem:patient_button.5» e a5 ∧ «sem:patient_button.6» e a6

/-- What a performance `a` of `vtbi_delivered.1`:  `assign la := iPCA_Types::LastAction::ResumeBasal` does. -/
def «sem:vtbi_delivered.1» (e : Env) (a : Occurrence) : Prop :=
  ((«vtbi_delivered.1/W» e) (birth a) → («vtbi_delivered.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `vtbi_delivered.2`:  `assign infusion_flow_rate.itm.value := basal_rate.itm.value` does. -/
def «sem:vtbi_delivered.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/W» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `vtbi_delivered.3`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:vtbi_delivered.3» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/Q» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `vtbi_delivered.4`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal` does. -/
def «sem:vtbi_delivered.4» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/W» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `vtbi_delivered.5`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:vtbi_delivered.5» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/Q» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `vtbi_delivered`:  `first start; then assign la := iPCA_Types::LastAction::ResumeBasal { @Assert{k=A` does. -/
def «sem:vtbi_delivered» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («vtbi_delivered.1/W» e) a a1 ∧ Carry («vtbi_delivered.1/Q» e) a1 a2 ∧ Carry («sap.3/Q» e) a2 a3 ∧ Carry (M_PumpBasalRate e) a3 a4 ∧ Carry («sap.5/Q» e) a4 a5 ∧ CarryDone (M_PumpBasalRate e) a5 a ∧
    «sem:vtbi_delivered.1» e a1 ∧ «sem:vtbi_delivered.2» e a2 ∧ «sem:vtbi_delivered.3» e a3 ∧ «sem:vtbi_delivered.4» e a4 ∧ «sem:vtbi_delivered.5» e a5

/-- What a performance `a` of `choose_duration.1`:  `accept AadlEvent via cp_bolus_duration` does. -/
def «sem:choose_duration.1» (e : Env) (a : Occurrence) : Prop :=
  ((«choose_duration.1/Q» e) (birth a) → («choose_duration.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `choose_duration.2`:  `assign square_duration := cp_bolus_duration.itm.value` does. -/
def «sem:choose_duration.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_PumpBasalRate e) (birth a) → (M_PumpBasalRate e) (effectiveEnd a))

/-- What a performance `a` of `choose_duration`:  `first start; then accept AadlEvent via cp_bolus_duration { @Assert{k=AssertKind:` does. -/
def «sem:choose_duration» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («choose_duration.1/Q» e) a a1 ∧ Carry («choose_duration.1/Q» e) a1 a2 ∧ CarryDone (M_PumpBasalRate e) a2 a ∧
    «sem:choose_duration.1» e a1 ∧ «sem:choose_duration.2» e a2

/-- What a performance `a` of `square_request.1`:  `accept AadlEvent via cp_clinician_request_bolus` does. -/
def «sem:square_request.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_request.1/Q» e) (birth a) → («square_request.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_request`:  `first start; then accept AadlEvent via cp_clinician_request_bolus { @Assert{k=As` does. -/
def «sem:square_request» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («square_request.1/Q» e) a a1 ∧ CarryDone («square_request.1/Q» e) a1 a ∧
    «sem:square_request.1» e a1

/-- What a performance `a` of `square_refused.1`:  `send new AadlEvent() via bolus_refused` does. -/
def «sem:square_refused.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_refused/P» e) (birth a) → («square_refused/P» e) (effectiveEnd a)) ∧ Occurs e.bolus_refused (effectiveEnd a)

/-- What a performance `a` of `square_refused`:  `first start; then send new AadlEvent() via bolus_refused; then done;` does. -/
def «sem:square_refused» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («square_refused/P» e) a a1 ∧ CarryDone (M_PumpBasalRate e) a1 a ∧
    «sem:square_refused.1» e a1

/-- What a performance `a` of `square_bolus.1`:  `assign square_remaining := square_duration / 1 [SI::s]` does. -/
def «sem:square_bolus.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.1/Q» e) (birth a) → («square_bolus.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.2`:  `assign tla := seconds(localClock.currentTime)` does. -/
def «sem:square_bolus.2» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.1/Q» e) (birth a) → («square_bolus.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.3`:  `assign la := iPCA_Types::LastAction::StartSquareBolus` does. -/
def «sem:square_bolus.3» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.3/W» e) (birth a) → («square_bolus.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.4`:  `assign infusion_flow_rate.itm.value := if vtbi.itm.value / square_duration + bas` does. -/
def «sem:square_bolus.4» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.4/W» e) (birth a) → («square_bolus.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.5`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:square_bolus.5» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.4/Q» e) (birth a) → («square_bolus.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.6`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus` does. -/
def «sem:square_bolus.6» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.6/W» e) (birth a) → («square_bolus.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus.7`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:square_bolus.7» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.6/Q» e) (birth a) → («square_bolus.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_bolus`:  `first start; then assign square_remaining := square_duration / 1 [SI::s] { @Asse` does. -/
def «sem:square_bolus» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («square_bolus/P» e) a a1 ∧ Carry («square_bolus.1/Q» e) a1 a2 ∧ Carry («square_bolus.1/Q» e) a2 a3 ∧ Carry («square_bolus.3/Q» e) a3 a4 ∧ Carry («square_bolus.4/Q» e) a4 a5 ∧ Carry (M_PumpCCBRate e) a5 a6 ∧ Carry («square_bolus.6/Q» e) a6 a7 ∧ CarryDone (M_PumpCCBRate e) a7 a ∧
    «sem:square_bolus.1» e a1 ∧ «sem:square_bolus.2» e a2 ∧ «sem:square_bolus.3» e a3 ∧ «sem:square_bolus.4» e a4 ∧ «sem:square_bolus.5» e a5 ∧ «sem:square_bolus.6» e a6 ∧ «sem:square_bolus.7» e a7

/-- What a performance `a` of `square_delivered.1`:  `assign la := iPCA_Types::LastAction::ResumeBasal` does. -/
def «sem:square_delivered.1» (e : Env) (a : Occurrence) : Prop :=
  ((«vtbi_delivered.1/W» e) (birth a) → («vtbi_delivered.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_delivered.2`:  `assign infusion_flow_rate.itm.value := basal_rate.itm.value` does. -/
def «sem:square_delivered.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/W» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_delivered.3`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:square_delivered.3» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/Q» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_delivered.4`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal` does. -/
def «sem:square_delivered.4» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/W» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_delivered.5`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:square_delivered.5» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/Q» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `square_delivered`:  `first start; then assign la := iPCA_Types::LastAction::ResumeBasal { @Assert{k=A` does. -/
def «sem:square_delivered» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («vtbi_delivered.1/W» e) a a1 ∧ Carry («vtbi_delivered.1/Q» e) a1 a2 ∧ Carry («sap.3/Q» e) a2 a3 ∧ Carry (M_PumpBasalRate e) a3 a4 ∧ Carry («sap.5/Q» e) a4 a5 ∧ CarryDone (M_PumpBasalRate e) a5 a ∧
    «sem:square_delivered.1» e a1 ∧ «sem:square_delivered.2» e a2 ∧ «sem:square_delivered.3» e a3 ∧ «sem:square_delivered.4» e a4 ∧ «sem:square_delivered.5» e a5

/-- What a performance `a` of `pb_square.1`:  `accept AadlEvent via patient_request_not_too_soon` does. -/
def «sem:pb_square.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.1/Q» e) (birth a) → («pb_square.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.2`:  `assign square_remaining := (square_remaining - (seconds(localClock.currentTime) ` does. -/
def «sem:pb_square.2» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.1/Q» e) (birth a) → («square_bolus.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.3`:  `assign la := iPCA_Types::LastAction::PatientButton` does. -/
def «sem:pb_square.3» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.3/W» e) (birth a) → («pb_square.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.4`:  `assign infusion_flow_rate.itm.value := if patient_bolus_rate.itm.value + basal_r` does. -/
def «sem:pb_square.4» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.4/W» e) (birth a) → («pb_square.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.5`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:pb_square.5» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.4/Q» e) (birth a) → («pb_square.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.6`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus` does. -/
def «sem:pb_square.6» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.6/W» e) (birth a) → («pb_square.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square.7`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:pb_square.7» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square.6/Q» e) (birth a) → («pb_square.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square`:  `first start; then accept AadlEvent via patient_request_not_too_soon { @Assert{k=` does. -/
def «sem:pb_square» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («pb_square.1/Q» e) a a1 ∧ Carry («pb_square.1/Q» e) a1 a2 ∧ Carry («square_bolus.1/Q» e) a2 a3 ∧ Carry («pb_square.3/Q» e) a3 a4 ∧ Carry («pb_square.4/Q» e) a4 a5 ∧ Carry (M_ButtonDuringSquare e) a5 a6 ∧ Carry («pb_square.6/Q» e) a6 a7 ∧ CarryDone (M_ButtonDuringSquare e) a7 a ∧
    «sem:pb_square.1» e a1 ∧ «sem:pb_square.2» e a2 ∧ «sem:pb_square.3» e a3 ∧ «sem:pb_square.4» e a4 ∧ «sem:pb_square.5» e a5 ∧ «sem:pb_square.6» e a6 ∧ «sem:pb_square.7» e a7

/-- What a performance `a` of `pb_square_delivered.1`:  `assign tla := seconds(localClock.currentTime)` does. -/
def «sem:pb_square_delivered.1» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.1/Q» e) (birth a) → («square_bolus.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered.2`:  `assign la := iPCA_Types::LastAction::ResumeSquareBolus` does. -/
def «sem:pb_square_delivered.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pb_square_delivered.2/W» e) (birth a) → («pb_square_delivered.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered.3`:  `assign infusion_flow_rate.itm.value := if vtbi.itm.value / square_duration + bas` does. -/
def «sem:pb_square_delivered.3» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.4/W» e) (birth a) → («square_bolus.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:pb_square_delivered.4» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.4/Q» e) (birth a) → («square_bolus.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus` does. -/
def «sem:pb_square_delivered.5» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.6/W» e) (birth a) → («square_bolus.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:pb_square_delivered.6» (e : Env) (a : Occurrence) : Prop :=
  ((«square_bolus.6/Q» e) (birth a) → («square_bolus.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pb_square_delivered`:  `first start; then assign tla := seconds(localClock.currentTime) { @Assert{k=Asse` does. -/
def «sem:pb_square_delivered» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («square_bolus.1/Q» e) a a1 ∧ Carry («square_bolus.1/Q» e) a1 a2 ∧ Carry («pb_square_delivered.2/Q» e) a2 a3 ∧ Carry («square_bolus.4/Q» e) a3 a4 ∧ Carry (M_PumpCCBRate e) a4 a5 ∧ Carry («square_bolus.6/Q» e) a5 a6 ∧ CarryDone (M_PumpCCBRate e) a6 a ∧
    «sem:pb_square_delivered.1» e a1 ∧ «sem:pb_square_delivered.2» e a2 ∧ «sem:pb_square_delivered.3» e a3 ∧ «sem:pb_square_delivered.4» e a4 ∧ «sem:pb_square_delivered.5» e a5 ∧ «sem:pb_square_delivered.6» e a6

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_ButtonDuringSquare_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_PumpCCBRate_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpCCBRate_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpCCBRate_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_PumpCCBRate_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_PumpBasalRate_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpBasalRate_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpBasalRate_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_PumpBasalRate_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.2`:  `assign la := iPCA_Types::LastAction::KVOalarm` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.2/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_ButtonDuringSquare`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_ButtonDuringSquare.1/Q» e) a a1 ∧ Carry («alarm_kvo_ButtonDuringSquare.1/Q» e) a1 a2 ∧ Carry («alarm_kvo_ButtonDuringSquare.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:alarm_kvo_ButtonDuringSquare.1» e a1 ∧ «sem:alarm_kvo_ButtonDuringSquare.2» e a2 ∧ «sem:alarm_kvo_ButtonDuringSquare.3» e a3 ∧ «sem:alarm_kvo_ButtonDuringSquare.4» e a4 ∧ «sem:alarm_kvo_ButtonDuringSquare.5» e a5 ∧ «sem:alarm_kvo_ButtonDuringSquare.6» e a6

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_PumpCCBRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_PumpCCBRate.1/Q» e) (birth a) → («alarm_kvo_PumpCCBRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.2`:  `assign la := iPCA_Types::LastAction::KVOalarm` does. -/
def «sem:alarm_kvo_PumpCCBRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.2/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:alarm_kvo_PumpCCBRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:alarm_kvo_PumpCCBRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpCCBRate`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_PumpCCBRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_PumpCCBRate.1/Q» e) a a1 ∧ Carry («alarm_kvo_PumpCCBRate.1/Q» e) a1 a2 ∧ Carry («alarm_kvo_ButtonDuringSquare.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:alarm_kvo_PumpCCBRate.1» e a1 ∧ «sem:alarm_kvo_PumpCCBRate.2» e a2 ∧ «sem:alarm_kvo_PumpCCBRate.3» e a3 ∧ «sem:alarm_kvo_PumpCCBRate.4» e a4 ∧ «sem:alarm_kvo_PumpCCBRate.5» e a5 ∧ «sem:alarm_kvo_PumpCCBRate.6» e a6

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_PumpBasalRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_PumpBasalRate.1/Q» e) (birth a) → («alarm_kvo_PumpBasalRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.2`:  `assign la := iPCA_Types::LastAction::KVOalarm` does. -/
def «sem:alarm_kvo_PumpBasalRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.2/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:alarm_kvo_PumpBasalRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:alarm_kvo_PumpBasalRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpBasalRate`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_PumpBasalRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_PumpBasalRate.1/Q» e) a a1 ∧ Carry («alarm_kvo_PumpBasalRate.1/Q» e) a1 a2 ∧ Carry («alarm_kvo_ButtonDuringSquare.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:alarm_kvo_PumpBasalRate.1» e a1 ∧ «sem:alarm_kvo_PumpBasalRate.2» e a2 ∧ «sem:alarm_kvo_PumpBasalRate.3» e a3 ∧ «sem:alarm_kvo_PumpBasalRate.4» e a4 ∧ «sem:alarm_kvo_PumpBasalRate.5» e a5 ∧ «sem:alarm_kvo_PumpBasalRate.6» e a6

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.2`:  `assign la := iPCA_Types::LastAction::KVOalarm` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.2/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpPatientButtonVTBI`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_ButtonDuringSquare.1/Q» e) a a1 ∧ Carry («alarm_kvo_ButtonDuringSquare.1/Q» e) a1 a2 ∧ Carry («alarm_kvo_ButtonDuringSquare.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:alarm_kvo_PumpPatientButtonVTBI.1» e a1 ∧ «sem:alarm_kvo_PumpPatientButtonVTBI.2» e a2 ∧ «sem:alarm_kvo_PumpPatientButtonVTBI.3» e a3 ∧ «sem:alarm_kvo_PumpPatientButtonVTBI.4» e a4 ∧ «sem:alarm_kvo_PumpPatientButtonVTBI.5» e a5 ∧ «sem:alarm_kvo_PumpPatientButtonVTBI.6» e a6

/-- What a performance `a` of `stop_PumpBasalRate.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_PumpBasalRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.1/Q» e) (birth a) → («stop_PumpBasalRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_PumpBasalRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_PumpBasalRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_PumpBasalRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_PumpBasalRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_PumpBasalRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpBasalRate`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_PumpBasalRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpBasalRate.1/Q» e) a a1 ∧ Carry («stop_PumpBasalRate.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:stop_PumpBasalRate.1» e a1 ∧ «sem:stop_PumpBasalRate.2» e a2 ∧ «sem:stop_PumpBasalRate.3» e a3 ∧ «sem:stop_PumpBasalRate.4» e a4 ∧ «sem:stop_PumpBasalRate.5» e a5 ∧ «sem:stop_PumpBasalRate.6» e a6

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpPatientButtonVTBI.1/Q» e) (birth a) → («stop_PumpPatientButtonVTBI.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpPatientButtonVTBI`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpPatientButtonVTBI.1/Q» e) a a1 ∧ Carry («stop_PumpPatientButtonVTBI.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:stop_PumpPatientButtonVTBI.1» e a1 ∧ «sem:stop_PumpPatientButtonVTBI.2» e a2 ∧ «sem:stop_PumpPatientButtonVTBI.3» e a3 ∧ «sem:stop_PumpPatientButtonVTBI.4» e a4 ∧ «sem:stop_PumpPatientButtonVTBI.5» e a5 ∧ «sem:stop_PumpPatientButtonVTBI.6» e a6

/-- What a performance `a` of `stop_PumpCCBRate.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_PumpCCBRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpCCBRate.1/Q» e) (birth a) → («stop_PumpCCBRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_PumpCCBRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_PumpCCBRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_PumpCCBRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_PumpCCBRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_PumpCCBRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpCCBRate`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_PumpCCBRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpCCBRate.1/Q» e) a a1 ∧ Carry («stop_PumpCCBRate.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:stop_PumpCCBRate.1» e a1 ∧ «sem:stop_PumpCCBRate.2» e a2 ∧ «sem:stop_PumpCCBRate.3» e a3 ∧ «sem:stop_PumpCCBRate.4» e a4 ∧ «sem:stop_PumpCCBRate.5» e a5 ∧ «sem:stop_PumpCCBRate.6» e a6

/-- What a performance `a` of `stop_ButtonDuringSquare.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_ButtonDuringSquare.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpPatientButtonVTBI.1/Q» e) (birth a) → («stop_PumpPatientButtonVTBI.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_ButtonDuringSquare.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_ButtonDuringSquare.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_ButtonDuringSquare.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_ButtonDuringSquare.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_ButtonDuringSquare.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_ButtonDuringSquare`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_ButtonDuringSquare» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpPatientButtonVTBI.1/Q» e) a a1 ∧ Carry («stop_PumpPatientButtonVTBI.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:stop_ButtonDuringSquare.1» e a1 ∧ «sem:stop_ButtonDuringSquare.2» e a2 ∧ «sem:stop_ButtonDuringSquare.3» e a3 ∧ «sem:stop_ButtonDuringSquare.4» e a4 ∧ «sem:stop_ButtonDuringSquare.5» e a5 ∧ «sem:stop_ButtonDuringSquare.6» e a6

/-- What a performance `a` of `stop_PumpKVORate.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_PumpKVORate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpKVORate.1/Q» e) (birth a) → («stop_PumpKVORate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_PumpKVORate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_PumpKVORate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_PumpKVORate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_PumpKVORate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_PumpKVORate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpKVORate`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_PumpKVORate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpKVORate.1/Q» e) a a1 ∧ Carry («stop_PumpKVORate.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:stop_PumpKVORate.1» e a1 ∧ «sem:stop_PumpKVORate.2» e a2 ∧ «sem:stop_PumpKVORate.3» e a3 ∧ «sem:stop_PumpKVORate.4» e a4 ∧ «sem:stop_PumpKVORate.5» e a5 ∧ «sem:stop_PumpKVORate.6» e a6

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_WaitForStart_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_WaitForStart_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_WaitForStart_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_WaitForStart_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_WaitForStart_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Priming_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_Priming_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_Priming_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_Priming_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_Priming_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_Priming_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_Priming_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_Priming_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_Priming_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_Priming_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_Priming_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Priming_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_Priming_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Priming_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_Priming_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_Priming_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_Priming_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_Priming_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_Priming_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_Priming_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_Priming_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_PumpKVORate_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpKVORate_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpKVORate_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_PumpKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpKVORate_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely.6» e a6

/-- What a performance `a` of `alarm_kvo_WaitForStart.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_WaitForStart.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_WaitForStart.1/Q» e) (birth a) → («alarm_kvo_WaitForStart.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_kvo_WaitForStart.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_kvo_WaitForStart.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_WaitForStart.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_kvo_WaitForStart.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_WaitForStart.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_WaitForStart`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_WaitForStart» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_WaitForStart.1/Q» e) a a1 ∧ Carry («alarm_kvo_WaitForStart.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_kvo_WaitForStart.1» e a1 ∧ «sem:alarm_kvo_WaitForStart.2» e a2 ∧ «sem:alarm_kvo_WaitForStart.3» e a3 ∧ «sem:alarm_kvo_WaitForStart.4» e a4 ∧ «sem:alarm_kvo_WaitForStart.5» e a5 ∧ «sem:alarm_kvo_WaitForStart.6» e a6

/-- What a performance `a` of `alarm_kvo_Priming.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_Priming.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_Priming.1/Q» e) (birth a) → («alarm_kvo_Priming.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_kvo_Priming.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_kvo_Priming.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_Priming.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_kvo_Priming.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_Priming.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_Priming`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_Priming» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_Priming.1/Q» e) a a1 ∧ Carry («alarm_kvo_Priming.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_kvo_Priming.1» e a1 ∧ «sem:alarm_kvo_Priming.2» e a2 ∧ «sem:alarm_kvo_Priming.3» e a3 ∧ «sem:alarm_kvo_Priming.4» e a4 ∧ «sem:alarm_kvo_Priming.5» e a5 ∧ «sem:alarm_kvo_Priming.6» e a6

/-- What a performance `a` of `network_kvo_PumpBasalRate.1`:  `accept AadlEvent via network_KVO_rate` does. -/
def «sem:network_kvo_PumpBasalRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpBasalRate.1/Q» e) (birth a) → («network_kvo_PumpBasalRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate.2`:  `assign la := iPCA_Types::LastAction::KVOcommand` does. -/
def «sem:network_kvo_PumpBasalRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpBasalRate.2/W» e) (birth a) → («network_kvo_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:network_kvo_PumpBasalRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:network_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:network_kvo_PumpBasalRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:network_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpBasalRate`:  `first start; then accept AadlEvent via network_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:network_kvo_PumpBasalRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («network_kvo_PumpBasalRate.1/Q» e) a a1 ∧ Carry («network_kvo_PumpBasalRate.1/Q» e) a1 a2 ∧ Carry («network_kvo_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:network_kvo_PumpBasalRate.1» e a1 ∧ «sem:network_kvo_PumpBasalRate.2» e a2 ∧ «sem:network_kvo_PumpBasalRate.3» e a3 ∧ «sem:network_kvo_PumpBasalRate.4» e a4 ∧ «sem:network_kvo_PumpBasalRate.5» e a5 ∧ «sem:network_kvo_PumpBasalRate.6» e a6

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.1`:  `accept AadlEvent via network_KVO_rate` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a) → («network_kvo_PumpPatientButtonVTBI.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.2`:  `assign la := iPCA_Types::LastAction::KVOcommand` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpBasalRate.2/W» e) (birth a) → («network_kvo_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpPatientButtonVTBI`:  `first start; then accept AadlEvent via network_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:network_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («network_kvo_PumpPatientButtonVTBI.1/Q» e) a a1 ∧ Carry («network_kvo_PumpPatientButtonVTBI.1/Q» e) a1 a2 ∧ Carry («network_kvo_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:network_kvo_PumpPatientButtonVTBI.1» e a1 ∧ «sem:network_kvo_PumpPatientButtonVTBI.2» e a2 ∧ «sem:network_kvo_PumpPatientButtonVTBI.3» e a3 ∧ «sem:network_kvo_PumpPatientButtonVTBI.4» e a4 ∧ «sem:network_kvo_PumpPatientButtonVTBI.5» e a5 ∧ «sem:network_kvo_PumpPatientButtonVTBI.6» e a6

/-- What a performance `a` of `network_kvo_PumpCCBRate.1`:  `accept AadlEvent via network_KVO_rate` does. -/
def «sem:network_kvo_PumpCCBRate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpCCBRate.1/Q» e) (birth a) → («network_kvo_PumpCCBRate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate.2`:  `assign la := iPCA_Types::LastAction::KVOcommand` does. -/
def «sem:network_kvo_PumpCCBRate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpBasalRate.2/W» e) (birth a) → («network_kvo_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:network_kvo_PumpCCBRate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:network_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:network_kvo_PumpCCBRate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:network_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_PumpCCBRate`:  `first start; then accept AadlEvent via network_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:network_kvo_PumpCCBRate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («network_kvo_PumpCCBRate.1/Q» e) a a1 ∧ Carry («network_kvo_PumpCCBRate.1/Q» e) a1 a2 ∧ Carry («network_kvo_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:network_kvo_PumpCCBRate.1» e a1 ∧ «sem:network_kvo_PumpCCBRate.2» e a2 ∧ «sem:network_kvo_PumpCCBRate.3» e a3 ∧ «sem:network_kvo_PumpCCBRate.4» e a4 ∧ «sem:network_kvo_PumpCCBRate.5» e a5 ∧ «sem:network_kvo_PumpCCBRate.6» e a6

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.1`:  `accept AadlEvent via network_KVO_rate` does. -/
def «sem:network_kvo_ButtonDuringSquare.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a) → («network_kvo_PumpPatientButtonVTBI.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.2`:  `assign la := iPCA_Types::LastAction::KVOcommand` does. -/
def «sem:network_kvo_ButtonDuringSquare.2» (e : Env) (a : Occurrence) : Prop :=
  ((«network_kvo_PumpBasalRate.2/W» e) (birth a) → («network_kvo_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:network_kvo_ButtonDuringSquare.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:network_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:network_kvo_ButtonDuringSquare.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:network_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_kvo_ButtonDuringSquare`:  `first start; then accept AadlEvent via network_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:network_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («network_kvo_PumpPatientButtonVTBI.1/Q» e) a a1 ∧ Carry («network_kvo_PumpPatientButtonVTBI.1/Q» e) a1 a2 ∧ Carry («network_kvo_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:network_kvo_ButtonDuringSquare.1» e a1 ∧ «sem:network_kvo_ButtonDuringSquare.2» e a2 ∧ «sem:network_kvo_ButtonDuringSquare.3» e a3 ∧ «sem:network_kvo_ButtonDuringSquare.4» e a4 ∧ «sem:network_kvo_ButtonDuringSquare.5» e a5 ∧ «sem:network_kvo_ButtonDuringSquare.6» e a6

/-- What a performance `a` of `resume_network_kvo.1`:  `accept AadlEvent via begin_infusion` does. -/
def «sem:resume_network_kvo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«resume_network_kvo.1/Q» e) (birth a) → («resume_network_kvo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo.2`:  `assign la := iPCA_Types::LastAction::StartButton` does. -/
def «sem:resume_network_kvo.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.2/W» e) (birth a) → («sap.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo.3`:  `assign infusion_flow_rate.itm.value := basal_rate.itm.value` does. -/
def «sem:resume_network_kvo.3» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/W» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:resume_network_kvo.4» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.3/Q» e) (birth a) → («sap.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal` does. -/
def «sem:resume_network_kvo.5» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/W» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:resume_network_kvo.6» (e : Env) (a : Occurrence) : Prop :=
  ((«sap.5/Q» e) (birth a) → («sap.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `resume_network_kvo`:  `first start; then accept AadlEvent via begin_infusion { @Assert{k=AssertKind::po` does. -/
def «sem:resume_network_kvo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («resume_network_kvo.1/Q» e) a a1 ∧ Carry («resume_network_kvo.1/Q» e) a1 a2 ∧ Carry («sap.2/Q» e) a2 a3 ∧ Carry («sap.3/Q» e) a3 a4 ∧ Carry (M_PumpBasalRate e) a4 a5 ∧ Carry («sap.5/Q» e) a5 a6 ∧ CarryDone (M_PumpBasalRate e) a6 a ∧
    «sem:resume_network_kvo.1» e a1 ∧ «sem:resume_network_kvo.2» e a2 ∧ «sem:resume_network_kvo.3» e a3 ∧ «sem:resume_network_kvo.4» e a4 ∧ «sem:resume_network_kvo.5» e a5 ∧ «sem:resume_network_kvo.6» e a6

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_PumpNetworkKVORate.1/Q» e) (birth a) → («alarm_kvo_PumpNetworkKVORate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.2`:  `assign la := iPCA_Types::LastAction::KVOalarm` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.2/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.3`:  `assign infusion_flow_rate.itm.value := props.KVO_Rate` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/W» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a) → («alarm_kvo_ButtonDuringSquare.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_kvo_PumpNetworkKVORate`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:alarm_kvo_PumpNetworkKVORate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_kvo_PumpNetworkKVORate.1/Q» e) a a1 ∧ Carry («alarm_kvo_PumpNetworkKVORate.1/Q» e) a1 a2 ∧ Carry («alarm_kvo_ButtonDuringSquare.2/Q» e) a2 a3 ∧ Carry («alarm_kvo_ButtonDuringSquare.3/Q» e) a3 a4 ∧ Carry (M_PumpKVORate e) a4 a5 ∧ Carry («alarm_kvo_ButtonDuringSquare.5/Q» e) a5 a6 ∧ CarryDone (M_PumpKVORate e) a6 a ∧
    «sem:alarm_kvo_PumpNetworkKVORate.1» e a1 ∧ «sem:alarm_kvo_PumpNetworkKVORate.2» e a2 ∧ «sem:alarm_kvo_PumpNetworkKVORate.3» e a3 ∧ «sem:alarm_kvo_PumpNetworkKVORate.4» e a4 ∧ «sem:alarm_kvo_PumpNetworkKVORate.5» e a5 ∧ «sem:alarm_kvo_PumpNetworkKVORate.6» e a6

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_ButtonDuringSquare_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_PumpNetworkKVORate_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» e a6

/-- What a performance `a` of `stop_PumpNetworkKVORate.1`:  `accept AadlEvent via halt_infusion` does. -/
def «sem:stop_PumpNetworkKVORate.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpKVORate.1/Q» e) (birth a) → («stop_PumpKVORate.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate.2`:  `assign la := iPCA_Types::LastAction::StopButton` does. -/
def «sem:stop_PumpNetworkKVORate.2» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_PumpBasalRate.2/W» e) (birth a) → («stop_PumpBasalRate.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:stop_PumpNetworkKVORate.3» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/W» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:stop_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.3/Q» e) (birth a) → («prd_end_priming.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:stop_PumpNetworkKVORate.5» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/W» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:stop_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) : Prop :=
  ((«prd_end_priming.5/Q» e) (birth a) → («prd_end_priming.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_PumpNetworkKVORate`:  `first start; then accept AadlEvent via halt_infusion { @Assert{k=AssertKind::pos` does. -/
def «sem:stop_PumpNetworkKVORate» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («stop_PumpKVORate.1/Q» e) a a1 ∧ Carry («stop_PumpKVORate.1/Q» e) a1 a2 ∧ Carry («stop_PumpBasalRate.2/Q» e) a2 a3 ∧ Carry («prd_end_priming.3/Q» e) a3 a4 ∧ Carry (M_WaitForStart e) a4 a5 ∧ Carry («prd_end_priming.5/Q» e) a5 a6 ∧ CarryDone (M_WaitForStart e) a6 a ∧
    «sem:stop_PumpNetworkKVORate.1» e a1 ∧ «sem:stop_PumpNetworkKVORate.2» e a2 ∧ «sem:stop_PumpNetworkKVORate.3» e a3 ∧ «sem:stop_PumpNetworkKVORate.4» e a4 ∧ «sem:stop_PumpNetworkKVORate.5» e a5 ∧ «sem:stop_PumpNetworkKVORate.6» e a6

/-- What a performance `a` of `flush_WaitForStart.1`:  `accept AadlEvent via begin_flushing` does. -/
def «sem:flush_WaitForStart.1» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.1/Q» e) (birth a) → («flush_WaitForStart.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart.2`:  `assign la := iPCA_Types::LastAction::StartPriming` does. -/
def «sem:flush_WaitForStart.2» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.2/W» e) (birth a) → («flush_WaitForStart.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart.3`:  `assign infusion_flow_rate.itm.value := props.Prime_Rate` does. -/
def «sem:flush_WaitForStart.3» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.3/W» e) (birth a) → («flush_WaitForStart.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:flush_WaitForStart.4» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.3/Q» e) (birth a) → («flush_WaitForStart.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming` does. -/
def «sem:flush_WaitForStart.5» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.5/W» e) (birth a) → («flush_WaitForStart.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:flush_WaitForStart.6» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.5/Q» e) (birth a) → («flush_WaitForStart.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_WaitForStart`:  `first start; then accept AadlEvent via begin_flushing { @Assert{k=AssertKind::po` does. -/
def «sem:flush_WaitForStart» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («flush_WaitForStart.1/Q» e) a a1 ∧ Carry («flush_WaitForStart.1/Q» e) a1 a2 ∧ Carry («flush_WaitForStart.2/Q» e) a2 a3 ∧ Carry («flush_WaitForStart.3/Q» e) a3 a4 ∧ Carry (M_Flushing e) a4 a5 ∧ Carry («flush_WaitForStart.5/Q» e) a5 a6 ∧ CarryDone (M_Flushing e) a6 a ∧
    «sem:flush_WaitForStart.1» e a1 ∧ «sem:flush_WaitForStart.2» e a2 ∧ «sem:flush_WaitForStart.3» e a3 ∧ «sem:flush_WaitForStart.4» e a4 ∧ «sem:flush_WaitForStart.5» e a5 ∧ «sem:flush_WaitForStart.6» e a6

/-- What a performance `a` of `flush_PumpingSuspended.1`:  `accept AadlEvent via begin_flushing` does. -/
def «sem:flush_PumpingSuspended.1» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.1/Q» e) (birth a) → («flush_WaitForStart.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended.2`:  `assign la := iPCA_Types::LastAction::StartPriming` does. -/
def «sem:flush_PumpingSuspended.2» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.2/W» e) (birth a) → («flush_WaitForStart.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended.3`:  `assign infusion_flow_rate.itm.value := props.Prime_Rate` does. -/
def «sem:flush_PumpingSuspended.3» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.3/W» e) (birth a) → («flush_WaitForStart.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:flush_PumpingSuspended.4» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.3/Q» e) (birth a) → («flush_WaitForStart.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming` does. -/
def «sem:flush_PumpingSuspended.5» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.5/W» e) (birth a) → («flush_WaitForStart.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:flush_PumpingSuspended.6» (e : Env) (a : Occurrence) : Prop :=
  ((«flush_WaitForStart.5/Q» e) (birth a) → («flush_WaitForStart.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `flush_PumpingSuspended`:  `first start; then accept AadlEvent via begin_flushing { @Assert{k=AssertKind::po` does. -/
def «sem:flush_PumpingSuspended» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («flush_WaitForStart.1/Q» e) a a1 ∧ Carry («flush_WaitForStart.1/Q» e) a1 a2 ∧ Carry («flush_WaitForStart.2/Q» e) a2 a3 ∧ Carry («flush_WaitForStart.3/Q» e) a3 a4 ∧ Carry (M_Flushing e) a4 a5 ∧ Carry («flush_WaitForStart.5/Q» e) a5 a6 ∧ CarryDone (M_Flushing e) a6 a ∧
    «sem:flush_PumpingSuspended.1» e a1 ∧ «sem:flush_PumpingSuspended.2» e a2 ∧ «sem:flush_PumpingSuspended.3» e a3 ∧ «sem:flush_PumpingSuspended.4» e a4 ∧ «sem:flush_PumpingSuspended.5» e a5 ∧ «sem:flush_PumpingSuspended.6» e a6

/-- What a performance `a` of `end_flush.1`:  `accept AadlEvent via end_flushing` does. -/
def «sem:end_flush.1» (e : Env) (a : Occurrence) : Prop :=
  ((«end_flush.1/Q» e) (birth a) → («end_flush.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush.2`:  `assign la := iPCA_Types::LastAction::EndPriming` does. -/
def «sem:end_flush.2» (e : Env) (a : Occurrence) : Prop :=
  ((«end_flush.2/W» e) (birth a) → («end_flush.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:end_flush.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:end_flush.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/Q» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:end_flush.5» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/W» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:end_flush.6» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/Q» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `end_flush`:  `first start; then accept AadlEvent via end_flushing { @Assert{k=AssertKind::post` does. -/
def «sem:end_flush» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («end_flush.1/Q» e) a a1 ∧ Carry («end_flush.1/Q» e) a1 a2 ∧ Carry («end_flush.2/Q» e) a2 a3 ∧ Carry («go.1/Q» e) a3 a4 ∧ Carry (M_WaitForRx e) a4 a5 ∧ Carry («go.3/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:end_flush.1» e a1 ∧ «sem:end_flush.2» e a2 ∧ «sem:end_flush.3» e a3 ∧ «sem:end_flush.4» e a4 ∧ «sem:end_flush.5» e a5 ∧ «sem:end_flush.6» e a6

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.1`:  `accept AadlEvent via hw_detected_failure` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Flushing_hw_detected_failure.1/Q» e) (birth a) → («alarm_halt_Flushing_hw_detected_failure.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Flushing_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_Flushing_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/Q» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.5» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/W» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure.6» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/Q» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_hw_detected_failure`:  `first start; then accept AadlEvent via hw_detected_failure { @Assert{k=AssertKin` does. -/
def «sem:alarm_halt_Flushing_hw_detected_failure» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a a1 ∧ Carry («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a1 a2 ∧ Carry («alarm_halt_Flushing_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («go.1/Q» e) a3 a4 ∧ Carry (M_WaitForRx e) a4 a5 ∧ Carry («go.3/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_Flushing_hw_detected_failure.1» e a1 ∧ «sem:alarm_halt_Flushing_hw_detected_failure.2» e a2 ∧ «sem:alarm_halt_Flushing_hw_detected_failure.3» e a3 ∧ «sem:alarm_halt_Flushing_hw_detected_failure.4» e a4 ∧ «sem:alarm_halt_Flushing_hw_detected_failure.5» e a5 ∧ «sem:alarm_halt_Flushing_hw_detected_failure.6» e a6

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.1» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Flushing_stop_pumping_completely.1/Q» e) (birth a) → («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.2`:  `assign la := iPCA_Types::LastAction::SafetyStopPump` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.2» (e : Env) (a : Occurrence) : Prop :=
  ((«alarm_halt_Flushing_hw_detected_failure.2/W» e) (birth a) → («alarm_halt_Flushing_hw_detected_failure.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.3`:  `assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.4`:  `send infusion_flow_rate.itm via infusion_flow_rate` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/Q» e) (birth a) → («go.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.5`:  `assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.5» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/W» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely.6`:  `send Pumping_Mode.itm via Pumping_Mode` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely.6» (e : Env) (a : Occurrence) : Prop :=
  ((«go.3/Q» e) (birth a) → («go.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `alarm_halt_Flushing_stop_pumping_completely`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:alarm_halt_Flushing_stop_pumping_completely» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a a1 ∧ Carry («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a1 a2 ∧ Carry («alarm_halt_Flushing_hw_detected_failure.2/Q» e) a2 a3 ∧ Carry («go.1/Q» e) a3 a4 ∧ Carry (M_WaitForRx e) a4 a5 ∧ Carry («go.3/Q» e) a5 a6 ∧ CarryDone (M_WaitForRx e) a6 a ∧
    «sem:alarm_halt_Flushing_stop_pumping_completely.1» e a1 ∧ «sem:alarm_halt_Flushing_stop_pumping_completely.2» e a2 ∧ «sem:alarm_halt_Flushing_stop_pumping_completely.3» e a3 ∧ «sem:alarm_halt_Flushing_stop_pumping_completely.4» e a4 ∧ «sem:alarm_halt_Flushing_stop_pumping_completely.5» e a5 ∧ «sem:alarm_halt_Flushing_stop_pumping_completely.6» e a6

open PCA_2.Rate_Controller.i in
section
theorem «tri:go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) :
    Triple (M_powerOn e) a («go.1/Q» e) :=
  reduce_assignment h (fun t h => («go.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) :
    Triple («go.1/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («go.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:go.3» (e : Env) (a : Occurrence) (h : «sem:go.3» e a) :
    Triple (M_WaitForRx e) a («go.3/Q» e) :=
  reduce_assignment h (fun t h => («go.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.4» (e : Env) (a : Occurrence) (h : «sem:go.4» e a) :
    Triple («go.3/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («go.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:go» (e : Env) (a : Occurrence) (h : «sem:go» e a) :
    Triple (M_powerOn e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:go.1» e a1 hs1)) hc1 («tri:go.2» e a2 hs2)) hc2 («tri:go.3» e a3 hs3)) hc3 («tri:go.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:rxo.1» (e : Env) (a : Occurrence) (h : «sem:rxo.1» e a) :
    Triple («rxo.1/Q» e) a («rxo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:rxo» (e : Env) (a : Occurrence) (h : «sem:rxo» e a) :
    Triple («rxo.1/Q» e) a (M_CheckPBR e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:rxo.1» e a1 hs1))
       hd (fun t h => («rxo.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pbrok.1» (e : Env) (a : Occurrence) (h : «sem:pbrok.1» e a) :
    Triple («pbrok/P» e) a (M_RxApproved e) :=
  reduce_assignment h (fun t h => («pbrok.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pbrok.2» (e : Env) (a : Occurrence) (h : «sem:pbrok.2» e a) :
    Triple (M_RxApproved e) a (M_RxApproved e) :=
  reduce_assignment h (fun t h => («pbrok.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pbrok» (e : Env) (a : Occurrence) (h : «sem:pbrok» e a) :
    Triple («pbrok/P» e) a (M_RxApproved e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:pbrok.1» e a1 hs1)) hc1 («tri:pbrok.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:rxpri.1» (e : Env) (a : Occurrence) (h : «sem:rxpri.1» e a) :
    Triple («rxpri.1/Q» e) a («rxpri.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:rxpri.2» (e : Env) (a : Occurrence) (h : «sem:rxpri.2» e a) :
    Triple («rxpri.1/Q» e) a («rxpri.2/Q» e) :=
  reduce_assignment h (fun t h => («rxpri.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:rxpri.3» (e : Env) (a : Occurrence) (h : «sem:rxpri.3» e a) :
    Triple («rxpri.2/Q» e) a («rxpri.3/Q» e) :=
  reduce_assignment h (fun t h => («rxpri.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:rxpri.4» (e : Env) (a : Occurrence) (h : «sem:rxpri.4» e a) :
    Triple («rxpri.3/Q» e) a («rxpri.4/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («rxpri.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:rxpri.5» (e : Env) (a : Occurrence) (h : «sem:rxpri.5» e a) :
    Triple («rxpri.4/Q» e) a («rxpri.5/Q» e) :=
  reduce_assignment h (fun t h => («rxpri.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:rxpri.6» (e : Env) (a : Occurrence) (h : «sem:rxpri.6» e a) :
    Triple («rxpri.5/Q» e) a (M_Priming e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («rxpri.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:rxpri» (e : Env) (a : Occurrence) (h : «sem:rxpri» e a) :
    Triple («rxpri.1/Q» e) a (M_Priming e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:rxpri.1» e a1 hs1)) hc1 («tri:rxpri.2» e a2 hs2)) hc2 («tri:rxpri.3» e a3 hs3)) hc3 («tri:rxpri.4» e a4 hs4)) hc4 («tri:rxpri.5» e a5 hs5)) hc5 («tri:rxpri.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:prd_end_priming.1» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.1» e a) :
    Triple («prd_end_priming.1/Q» e) a («prd_end_priming.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:prd_end_priming.2» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.2» e a) :
    Triple («prd_end_priming.1/Q» e) a («prd_end_priming.2/Q» e) :=
  reduce_assignment h (fun t h => («prd_end_priming.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:prd_end_priming.3» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.3» e a) :
    Triple («prd_end_priming.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («prd_end_priming.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:prd_end_priming.4» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («prd_end_priming.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:prd_end_priming.5» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («prd_end_priming.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:prd_end_priming.6» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («prd_end_priming.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:prd_end_priming» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming» e a) :
    Triple («prd_end_priming.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:prd_end_priming.1» e a1 hs1)) hc1 («tri:prd_end_priming.2» e a2 hs2)) hc2 («tri:prd_end_priming.3» e a3 hs3)) hc3 («tri:prd_end_priming.4» e a4 hs4)) hc4 («tri:prd_end_priming.5» e a5 hs5)) hc5 («tri:prd_end_priming.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:prd_timeout.1» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.1» e a) :
    Triple («prd_end_priming.2/W» e) a («prd_end_priming.2/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:prd_timeout.2» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.2» e a) :
    Triple («prd_end_priming.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («prd_timeout.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:prd_timeout.3» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.3» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («prd_timeout.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:prd_timeout.4» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.4» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («prd_timeout.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:prd_timeout.5» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.5» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («prd_timeout.5.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:prd_timeout» (e : Env) (a : Occurrence) (h : «sem:prd_timeout» e a) :
    Triple («prd_end_priming.2/W» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:prd_timeout.1» e a1 hs1)) hc1 («tri:prd_timeout.2» e a2 hs2)) hc2 («tri:prd_timeout.3» e a3 hs3)) hc3 («tri:prd_timeout.4» e a4 hs4)) hc4 («tri:prd_timeout.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:pri.1» (e : Env) (a : Occurrence) (h : «sem:pri.1» e a) :
    Triple («pri.1/Q» e) a («pri.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pri.2» (e : Env) (a : Occurrence) (h : «sem:pri.2» e a) :
    Triple («pri.1/Q» e) a («pri.2/Q» e) :=
  reduce_assignment h (fun t h => («pri.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pri.3» (e : Env) (a : Occurrence) (h : «sem:pri.3» e a) :
    Triple («pri.2/Q» e) a («pri.3/Q» e) :=
  reduce_assignment h (fun t h => («pri.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pri.4» (e : Env) (a : Occurrence) (h : «sem:pri.4» e a) :
    Triple («pri.3/Q» e) a (M_Priming e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pri.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pri.5» (e : Env) (a : Occurrence) (h : «sem:pri.5» e a) :
    Triple (M_Priming e) a («pri.5/Q» e) :=
  reduce_assignment h (fun t h => («pri.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pri.6» (e : Env) (a : Occurrence) (h : «sem:pri.6» e a) :
    Triple («pri.5/Q» e) a (M_Priming e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pri.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pri» (e : Env) (a : Occurrence) (h : «sem:pri» e a) :
    Triple («pri.1/Q» e) a (M_Priming e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:pri.1» e a1 hs1)) hc1 («tri:pri.2» e a2 hs2)) hc2 («tri:pri.3» e a3 hs3)) hc3 («tri:pri.4» e a4 hs4)) hc4 («tri:pri.5» e a5 hs5)) hc5 («tri:pri.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:sap.1» (e : Env) (a : Occurrence) (h : «sem:sap.1» e a) :
    Triple («sap.1/Q» e) a («sap.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:sap.2» (e : Env) (a : Occurrence) (h : «sem:sap.2» e a) :
    Triple («sap.1/Q» e) a («sap.2/Q» e) :=
  reduce_assignment h (fun t h => («sap.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sap.3» (e : Env) (a : Occurrence) (h : «sem:sap.3» e a) :
    Triple («sap.2/Q» e) a («sap.3/Q» e) :=
  reduce_assignment h (fun t h => («sap.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sap.4» (e : Env) (a : Occurrence) (h : «sem:sap.4» e a) :
    Triple («sap.3/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («sap.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:sap.5» (e : Env) (a : Occurrence) (h : «sem:sap.5» e a) :
    Triple (M_PumpBasalRate e) a («sap.5/Q» e) :=
  reduce_assignment h (fun t h => («sap.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sap.6» (e : Env) (a : Occurrence) (h : «sem:sap.6» e a) :
    Triple («sap.5/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («sap.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:sap» (e : Env) (a : Occurrence) (h : «sem:sap» e a) :
    Triple («sap.1/Q» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:sap.1» e a1 hs1)) hc1 («tri:sap.2» e a2 hs2)) hc2 («tri:sap.3» e a3 hs3)) hc3 («tri:sap.4» e a4 hs4)) hc4 («tri:sap.5» e a5 hs5)) hc5 («tri:sap.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:patient_button.1» (e : Env) (a : Occurrence) (h : «sem:patient_button.1» e a) :
    Triple («patient_button.1/Q» e) a («patient_button.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:patient_button.2» (e : Env) (a : Occurrence) (h : «sem:patient_button.2» e a) :
    Triple («patient_button.1/Q» e) a («patient_button.2/Q» e) :=
  reduce_assignment h (fun t h => («patient_button.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:patient_button.3» (e : Env) (a : Occurrence) (h : «sem:patient_button.3» e a) :
    Triple («patient_button.2/Q» e) a («patient_button.3/Q» e) :=
  reduce_assignment h (fun t h => («patient_button.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:patient_button.4» (e : Env) (a : Occurrence) (h : «sem:patient_button.4» e a) :
    Triple («patient_button.3/Q» e) a (M_PumpPatientButtonVTBI e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («patient_button.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:patient_button.5» (e : Env) (a : Occurrence) (h : «sem:patient_button.5» e a) :
    Triple (M_PumpPatientButtonVTBI e) a («patient_button.5/Q» e) :=
  reduce_assignment h (fun t h => («patient_button.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:patient_button.6» (e : Env) (a : Occurrence) (h : «sem:patient_button.6» e a) :
    Triple («patient_button.5/Q» e) a (M_PumpPatientButtonVTBI e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («patient_button.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:patient_button» (e : Env) (a : Occurrence) (h : «sem:patient_button» e a) :
    Triple («patient_button.1/Q» e) a (M_PumpPatientButtonVTBI e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:patient_button.1» e a1 hs1)) hc1 («tri:patient_button.2» e a2 hs2)) hc2 («tri:patient_button.3» e a3 hs3)) hc3 («tri:patient_button.4» e a4 hs4)) hc4 («tri:patient_button.5» e a5 hs5)) hc5 («tri:patient_button.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:vtbi_delivered.1» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.1» e a) :
    Triple («vtbi_delivered.1/W» e) a («vtbi_delivered.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:vtbi_delivered.2» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.2» e a) :
    Triple («vtbi_delivered.1/Q» e) a («sap.3/Q» e) :=
  reduce_assignment h (fun t h => («vtbi_delivered.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:vtbi_delivered.3» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.3» e a) :
    Triple («sap.3/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («vtbi_delivered.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:vtbi_delivered.4» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.4» e a) :
    Triple (M_PumpBasalRate e) a («sap.5/Q» e) :=
  reduce_assignment h (fun t h => («vtbi_delivered.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:vtbi_delivered.5» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.5» e a) :
    Triple («sap.5/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («vtbi_delivered.5.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:vtbi_delivered» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered» e a) :
    Triple («vtbi_delivered.1/W» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:vtbi_delivered.1» e a1 hs1)) hc1 («tri:vtbi_delivered.2» e a2 hs2)) hc2 («tri:vtbi_delivered.3» e a3 hs3)) hc3 («tri:vtbi_delivered.4» e a4 hs4)) hc4 («tri:vtbi_delivered.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:choose_duration.1» (e : Env) (a : Occurrence) (h : «sem:choose_duration.1» e a) :
    Triple («choose_duration.1/Q» e) a («choose_duration.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:choose_duration.2» (e : Env) (a : Occurrence) (h : «sem:choose_duration.2» e a) :
    Triple («choose_duration.1/Q» e) a (M_PumpBasalRate e) :=
  reduce_assignment h (fun t h => («choose_duration.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:choose_duration» (e : Env) (a : Occurrence) (h : «sem:choose_duration» e a) :
    Triple («choose_duration.1/Q» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:choose_duration.1» e a1 hs1)) hc1 («tri:choose_duration.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:square_request.1» (e : Env) (a : Occurrence) (h : «sem:square_request.1» e a) :
    Triple («square_request.1/Q» e) a («square_request.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:square_request» (e : Env) (a : Occurrence) (h : «sem:square_request» e a) :
    Triple («square_request.1/Q» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:square_request.1» e a1 hs1))
       hd (fun t h => («square_request.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_refused.1» (e : Env) (a : Occurrence) (h : «sem:square_refused.1» e a) :
    Triple («square_refused/P» e) a (M_PumpBasalRate e) :=
  (reduce_send_event_port (M := («square_refused/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («square_refused.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_refused» (e : Env) (a : Occurrence) (h : «sem:square_refused» e a) :
    Triple («square_refused/P» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:square_refused.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:square_bolus.1» (e : Env) (a : Occurrence) (h : «sem:square_bolus.1» e a) :
    Triple («square_bolus/P» e) a («square_bolus.1/Q» e) :=
  reduce_assignment h (fun t h => («square_bolus.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_bolus.2» (e : Env) (a : Occurrence) (h : «sem:square_bolus.2» e a) :
    Triple («square_bolus.1/Q» e) a («square_bolus.1/Q» e) :=
  reduce_assignment h (fun t h => («square_bolus.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_bolus.3» (e : Env) (a : Occurrence) (h : «sem:square_bolus.3» e a) :
    Triple («square_bolus.1/Q» e) a («square_bolus.3/Q» e) :=
  reduce_assignment h (fun t h => («square_bolus.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_bolus.4» (e : Env) (a : Occurrence) (h : «sem:square_bolus.4» e a) :
    Triple («square_bolus.3/Q» e) a («square_bolus.4/Q» e) :=
  reduce_assignment h (fun t h => («square_bolus.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_bolus.5» (e : Env) (a : Occurrence) (h : «sem:square_bolus.5» e a) :
    Triple («square_bolus.4/Q» e) a (M_PumpCCBRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («square_bolus.5.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_bolus.6» (e : Env) (a : Occurrence) (h : «sem:square_bolus.6» e a) :
    Triple (M_PumpCCBRate e) a («square_bolus.6/Q» e) :=
  reduce_assignment h (fun t h => («square_bolus.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_bolus.7» (e : Env) (a : Occurrence) (h : «sem:square_bolus.7» e a) :
    Triple («square_bolus.6/Q» e) a (M_PumpCCBRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («square_bolus.7.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_bolus» (e : Env) (a : Occurrence) (h : «sem:square_bolus» e a) :
    Triple («square_bolus/P» e) a (M_PumpCCBRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_step (span_one («tri:square_bolus.1» e a1 hs1)) hc1 («tri:square_bolus.2» e a2 hs2)) hc2 («tri:square_bolus.3» e a3 hs3)) hc3 («tri:square_bolus.4» e a4 hs4)) hc4 («tri:square_bolus.5» e a5 hs5)) hc5 («tri:square_bolus.6» e a6 hs6)) hc6 («tri:square_bolus.7» e a7 hs7))
       hd (fun _ h => h)

theorem «tri:square_delivered.1» (e : Env) (a : Occurrence) (h : «sem:square_delivered.1» e a) :
    Triple («vtbi_delivered.1/W» e) a («vtbi_delivered.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:square_delivered.2» (e : Env) (a : Occurrence) (h : «sem:square_delivered.2» e a) :
    Triple («vtbi_delivered.1/Q» e) a («sap.3/Q» e) :=
  reduce_assignment h (fun t h => («square_delivered.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_delivered.3» (e : Env) (a : Occurrence) (h : «sem:square_delivered.3» e a) :
    Triple («sap.3/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («square_delivered.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_delivered.4» (e : Env) (a : Occurrence) (h : «sem:square_delivered.4» e a) :
    Triple (M_PumpBasalRate e) a («sap.5/Q» e) :=
  reduce_assignment h (fun t h => («square_delivered.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:square_delivered.5» (e : Env) (a : Occurrence) (h : «sem:square_delivered.5» e a) :
    Triple («sap.5/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («square_delivered.5.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:square_delivered» (e : Env) (a : Occurrence) (h : «sem:square_delivered» e a) :
    Triple («vtbi_delivered.1/W» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:square_delivered.1» e a1 hs1)) hc1 («tri:square_delivered.2» e a2 hs2)) hc2 («tri:square_delivered.3» e a3 hs3)) hc3 («tri:square_delivered.4» e a4 hs4)) hc4 («tri:square_delivered.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:pb_square.1» (e : Env) (a : Occurrence) (h : «sem:pb_square.1» e a) :
    Triple («pb_square.1/Q» e) a («pb_square.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pb_square.2» (e : Env) (a : Occurrence) (h : «sem:pb_square.2» e a) :
    Triple («pb_square.1/Q» e) a («square_bolus.1/Q» e) :=
  reduce_assignment h (fun t h => («pb_square.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square.3» (e : Env) (a : Occurrence) (h : «sem:pb_square.3» e a) :
    Triple («square_bolus.1/Q» e) a («pb_square.3/Q» e) :=
  reduce_assignment h (fun t h => («pb_square.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square.4» (e : Env) (a : Occurrence) (h : «sem:pb_square.4» e a) :
    Triple («pb_square.3/Q» e) a («pb_square.4/Q» e) :=
  reduce_assignment h (fun t h => («pb_square.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square.5» (e : Env) (a : Occurrence) (h : «sem:pb_square.5» e a) :
    Triple («pb_square.4/Q» e) a (M_ButtonDuringSquare e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pb_square.5.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pb_square.6» (e : Env) (a : Occurrence) (h : «sem:pb_square.6» e a) :
    Triple (M_ButtonDuringSquare e) a («pb_square.6/Q» e) :=
  reduce_assignment h (fun t h => («pb_square.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square.7» (e : Env) (a : Occurrence) (h : «sem:pb_square.7» e a) :
    Triple («pb_square.6/Q» e) a (M_ButtonDuringSquare e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pb_square.7.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pb_square» (e : Env) (a : Occurrence) (h : «sem:pb_square» e a) :
    Triple («pb_square.1/Q» e) a (M_ButtonDuringSquare e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_step (span_one («tri:pb_square.1» e a1 hs1)) hc1 («tri:pb_square.2» e a2 hs2)) hc2 («tri:pb_square.3» e a3 hs3)) hc3 («tri:pb_square.4» e a4 hs4)) hc4 («tri:pb_square.5» e a5 hs5)) hc5 («tri:pb_square.6» e a6 hs6)) hc6 («tri:pb_square.7» e a7 hs7))
       hd (fun _ h => h)

theorem «tri:pb_square_delivered.1» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.1» e a) :
    Triple («square_bolus.1/Q» e) a («square_bolus.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:pb_square_delivered.2» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.2» e a) :
    Triple («square_bolus.1/Q» e) a («pb_square_delivered.2/Q» e) :=
  reduce_assignment h (fun t h => («pb_square_delivered.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square_delivered.3» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.3» e a) :
    Triple («pb_square_delivered.2/Q» e) a («square_bolus.4/Q» e) :=
  reduce_assignment h (fun t h => («pb_square_delivered.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square_delivered.4» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.4» e a) :
    Triple («square_bolus.4/Q» e) a (M_PumpCCBRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pb_square_delivered.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pb_square_delivered.5» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.5» e a) :
    Triple (M_PumpCCBRate e) a («square_bolus.6/Q» e) :=
  reduce_assignment h (fun t h => («pb_square_delivered.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pb_square_delivered.6» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.6» e a) :
    Triple («square_bolus.6/Q» e) a (M_PumpCCBRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («pb_square_delivered.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pb_square_delivered» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered» e a) :
    Triple («square_bolus.1/Q» e) a (M_PumpCCBRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:pb_square_delivered.1» e a1 hs1)) hc1 («tri:pb_square_delivered.2» e a2 hs2)) hc2 («tri:pb_square_delivered.3» e a3 hs3)) hc3 («tri:pb_square_delivered.4» e a4 hs4)) hc4 («tri:pb_square_delivered.5» e a5 hs5)) hc5 («tri:pb_square_delivered.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.1» e a) :
    Triple («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.2» e a) :
    Triple («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpCCBRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure» e a) :
    Triple («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpCCBRate_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpCCBRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely» e a) :
    Triple («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.1» e a) :
    Triple («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.2» e a) :
    Triple («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpBasalRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure» e a) :
    Triple («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpBasalRate_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpBasalRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely» e a) :
    Triple («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e a) :
    Triple («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_ButtonDuringSquare.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.1» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a («alarm_kvo_ButtonDuringSquare.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_ButtonDuringSquare.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.2» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a («alarm_kvo_ButtonDuringSquare.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_ButtonDuringSquare.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_ButtonDuringSquare.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.3» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_ButtonDuringSquare.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_ButtonDuringSquare.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_ButtonDuringSquare.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_ButtonDuringSquare.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_ButtonDuringSquare.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_ButtonDuringSquare.1» e a1 hs1)) hc1 («tri:alarm_kvo_ButtonDuringSquare.2» e a2 hs2)) hc2 («tri:alarm_kvo_ButtonDuringSquare.3» e a3 hs3)) hc3 («tri:alarm_kvo_ButtonDuringSquare.4» e a4 hs4)) hc4 («tri:alarm_kvo_ButtonDuringSquare.5» e a5 hs5)) hc5 («tri:alarm_kvo_ButtonDuringSquare.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_PumpCCBRate.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.1» e a) :
    Triple («alarm_kvo_PumpCCBRate.1/Q» e) a («alarm_kvo_PumpCCBRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_PumpCCBRate.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.2» e a) :
    Triple («alarm_kvo_PumpCCBRate.1/Q» e) a («alarm_kvo_ButtonDuringSquare.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpCCBRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpCCBRate.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.3» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpCCBRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpCCBRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpCCBRate.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpCCBRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpCCBRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate» e a) :
    Triple («alarm_kvo_PumpCCBRate.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_PumpCCBRate.1» e a1 hs1)) hc1 («tri:alarm_kvo_PumpCCBRate.2» e a2 hs2)) hc2 («tri:alarm_kvo_PumpCCBRate.3» e a3 hs3)) hc3 («tri:alarm_kvo_PumpCCBRate.4» e a4 hs4)) hc4 («tri:alarm_kvo_PumpCCBRate.5» e a5 hs5)) hc5 («tri:alarm_kvo_PumpCCBRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_PumpBasalRate.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.1» e a) :
    Triple («alarm_kvo_PumpBasalRate.1/Q» e) a («alarm_kvo_PumpBasalRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_PumpBasalRate.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.2» e a) :
    Triple («alarm_kvo_PumpBasalRate.1/Q» e) a («alarm_kvo_ButtonDuringSquare.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpBasalRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpBasalRate.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.3» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpBasalRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpBasalRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpBasalRate.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpBasalRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpBasalRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate» e a) :
    Triple («alarm_kvo_PumpBasalRate.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_PumpBasalRate.1» e a1 hs1)) hc1 («tri:alarm_kvo_PumpBasalRate.2» e a2 hs2)) hc2 («tri:alarm_kvo_PumpBasalRate.3» e a3 hs3)) hc3 («tri:alarm_kvo_PumpBasalRate.4» e a4 hs4)) hc4 («tri:alarm_kvo_PumpBasalRate.5» e a5 hs5)) hc5 («tri:alarm_kvo_PumpBasalRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.1» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a («alarm_kvo_ButtonDuringSquare.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.2» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a («alarm_kvo_ButtonDuringSquare.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpPatientButtonVTBI.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.3» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpPatientButtonVTBI.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpPatientButtonVTBI.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpPatientButtonVTBI.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpPatientButtonVTBI.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_PumpPatientButtonVTBI.1» e a1 hs1)) hc1 («tri:alarm_kvo_PumpPatientButtonVTBI.2» e a2 hs2)) hc2 («tri:alarm_kvo_PumpPatientButtonVTBI.3» e a3 hs3)) hc3 («tri:alarm_kvo_PumpPatientButtonVTBI.4» e a4 hs4)) hc4 («tri:alarm_kvo_PumpPatientButtonVTBI.5» e a5 hs5)) hc5 («tri:alarm_kvo_PumpPatientButtonVTBI.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_PumpBasalRate.1» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.1» e a) :
    Triple («stop_PumpBasalRate.1/Q» e) a («stop_PumpBasalRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_PumpBasalRate.2» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.2» e a) :
    Triple («stop_PumpBasalRate.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpBasalRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpBasalRate.3» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpBasalRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpBasalRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpBasalRate.5» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpBasalRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpBasalRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate» e a) :
    Triple («stop_PumpBasalRate.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_PumpBasalRate.1» e a1 hs1)) hc1 («tri:stop_PumpBasalRate.2» e a2 hs2)) hc2 («tri:stop_PumpBasalRate.3» e a3 hs3)) hc3 («tri:stop_PumpBasalRate.4» e a4 hs4)) hc4 («tri:stop_PumpBasalRate.5» e a5 hs5)) hc5 («tri:stop_PumpBasalRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.1» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a («stop_PumpPatientButtonVTBI.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.2» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpPatientButtonVTBI.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpPatientButtonVTBI.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpPatientButtonVTBI.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpPatientButtonVTBI.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpPatientButtonVTBI.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_PumpPatientButtonVTBI.1» e a1 hs1)) hc1 («tri:stop_PumpPatientButtonVTBI.2» e a2 hs2)) hc2 («tri:stop_PumpPatientButtonVTBI.3» e a3 hs3)) hc3 («tri:stop_PumpPatientButtonVTBI.4» e a4 hs4)) hc4 («tri:stop_PumpPatientButtonVTBI.5» e a5 hs5)) hc5 («tri:stop_PumpPatientButtonVTBI.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_PumpCCBRate.1» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.1» e a) :
    Triple («stop_PumpCCBRate.1/Q» e) a («stop_PumpCCBRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_PumpCCBRate.2» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.2» e a) :
    Triple («stop_PumpCCBRate.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpCCBRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpCCBRate.3» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpCCBRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpCCBRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpCCBRate.5» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpCCBRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpCCBRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate» e a) :
    Triple («stop_PumpCCBRate.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_PumpCCBRate.1» e a1 hs1)) hc1 («tri:stop_PumpCCBRate.2» e a2 hs2)) hc2 («tri:stop_PumpCCBRate.3» e a3 hs3)) hc3 («tri:stop_PumpCCBRate.4» e a4 hs4)) hc4 («tri:stop_PumpCCBRate.5» e a5 hs5)) hc5 («tri:stop_PumpCCBRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_ButtonDuringSquare.1» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.1» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a («stop_PumpPatientButtonVTBI.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_ButtonDuringSquare.2» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.2» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_ButtonDuringSquare.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_ButtonDuringSquare.3» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_ButtonDuringSquare.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_ButtonDuringSquare.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_ButtonDuringSquare.5» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_ButtonDuringSquare.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_ButtonDuringSquare.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare» e a) :
    Triple («stop_PumpPatientButtonVTBI.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_ButtonDuringSquare.1» e a1 hs1)) hc1 («tri:stop_ButtonDuringSquare.2» e a2 hs2)) hc2 («tri:stop_ButtonDuringSquare.3» e a3 hs3)) hc3 («tri:stop_ButtonDuringSquare.4» e a4 hs4)) hc4 («tri:stop_ButtonDuringSquare.5» e a5 hs5)) hc5 («tri:stop_ButtonDuringSquare.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_PumpKVORate.1» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.1» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a («stop_PumpKVORate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_PumpKVORate.2» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.2» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpKVORate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpKVORate.3» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpKVORate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpKVORate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpKVORate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpKVORate.5» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpKVORate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpKVORate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpKVORate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_PumpKVORate.1» e a1 hs1)) hc1 («tri:stop_PumpKVORate.2» e a2 hs2)) hc2 («tri:stop_PumpKVORate.3» e a3 hs3)) hc3 («tri:stop_PumpKVORate.4» e a4 hs4)) hc4 («tri:stop_PumpKVORate.5» e a5 hs5)) hc5 («tri:stop_PumpKVORate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.1» e a) :
    Triple («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.2» e a) :
    Triple («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_WaitForStart_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_WaitForStart_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_WaitForStart_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure» e a) :
    Triple («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_WaitForStart_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_WaitForStart_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_WaitForStart_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_WaitForStart_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_WaitForStart_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_WaitForStart_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_WaitForStart_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely» e a) :
    Triple («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_WaitForStart_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_WaitForStart_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_WaitForStart_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_WaitForStart_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_WaitForStart_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_WaitForStart_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_Priming_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.1» e a) :
    Triple («alarm_halt_Priming_hw_detected_failure.1/Q» e) a («alarm_halt_Priming_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_Priming_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.2» e a) :
    Triple («alarm_halt_Priming_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Priming_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Priming_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Priming_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Priming_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure» e a) :
    Triple («alarm_halt_Priming_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_Priming_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_Priming_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_Priming_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_Priming_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_Priming_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_Priming_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_Priming_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a («alarm_halt_Priming_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_Priming_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Priming_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Priming_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Priming_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Priming_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Priming_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Priming_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely» e a) :
    Triple («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_Priming_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_Priming_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_Priming_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_Priming_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_Priming_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_Priming_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.1» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.2» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpKVORate_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpKVORate_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpKVORate_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpKVORate_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpKVORate_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpKVORate_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpKVORate_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_WaitForStart.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.1» e a) :
    Triple («alarm_kvo_WaitForStart.1/Q» e) a («alarm_kvo_WaitForStart.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_WaitForStart.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.2» e a) :
    Triple («alarm_kvo_WaitForStart.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_WaitForStart.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_WaitForStart.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_WaitForStart.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_WaitForStart.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_WaitForStart.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_WaitForStart.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_WaitForStart.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_WaitForStart.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_WaitForStart.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart» e a) :
    Triple («alarm_kvo_WaitForStart.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_WaitForStart.1» e a1 hs1)) hc1 («tri:alarm_kvo_WaitForStart.2» e a2 hs2)) hc2 («tri:alarm_kvo_WaitForStart.3» e a3 hs3)) hc3 («tri:alarm_kvo_WaitForStart.4» e a4 hs4)) hc4 («tri:alarm_kvo_WaitForStart.5» e a5 hs5)) hc5 («tri:alarm_kvo_WaitForStart.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_Priming.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.1» e a) :
    Triple («alarm_kvo_Priming.1/Q» e) a («alarm_kvo_Priming.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_Priming.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.2» e a) :
    Triple («alarm_kvo_Priming.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_Priming.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_Priming.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_Priming.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_Priming.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_Priming.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_Priming.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_Priming.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_Priming.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_Priming.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_Priming» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming» e a) :
    Triple («alarm_kvo_Priming.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_Priming.1» e a1 hs1)) hc1 («tri:alarm_kvo_Priming.2» e a2 hs2)) hc2 («tri:alarm_kvo_Priming.3» e a3 hs3)) hc3 («tri:alarm_kvo_Priming.4» e a4 hs4)) hc4 («tri:alarm_kvo_Priming.5» e a5 hs5)) hc5 («tri:alarm_kvo_Priming.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:network_kvo_PumpBasalRate.1» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.1» e a) :
    Triple («network_kvo_PumpBasalRate.1/Q» e) a («network_kvo_PumpBasalRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_kvo_PumpBasalRate.2» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.2» e a) :
    Triple («network_kvo_PumpBasalRate.1/Q» e) a («network_kvo_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpBasalRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpBasalRate.3» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.3» e a) :
    Triple («network_kvo_PumpBasalRate.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpBasalRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpBasalRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpBasalRate.5» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpBasalRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpBasalRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate» e a) :
    Triple («network_kvo_PumpBasalRate.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:network_kvo_PumpBasalRate.1» e a1 hs1)) hc1 («tri:network_kvo_PumpBasalRate.2» e a2 hs2)) hc2 («tri:network_kvo_PumpBasalRate.3» e a3 hs3)) hc3 («tri:network_kvo_PumpBasalRate.4» e a4 hs4)) hc4 («tri:network_kvo_PumpBasalRate.5» e a5 hs5)) hc5 («tri:network_kvo_PumpBasalRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:network_kvo_PumpPatientButtonVTBI.1» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.1» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a («network_kvo_PumpPatientButtonVTBI.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_kvo_PumpPatientButtonVTBI.2» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.2» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a («network_kvo_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpPatientButtonVTBI.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpPatientButtonVTBI.3» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.3» e a) :
    Triple («network_kvo_PumpBasalRate.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpPatientButtonVTBI.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpPatientButtonVTBI.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpPatientButtonVTBI.5» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpPatientButtonVTBI.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpPatientButtonVTBI.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:network_kvo_PumpPatientButtonVTBI.1» e a1 hs1)) hc1 («tri:network_kvo_PumpPatientButtonVTBI.2» e a2 hs2)) hc2 («tri:network_kvo_PumpPatientButtonVTBI.3» e a3 hs3)) hc3 («tri:network_kvo_PumpPatientButtonVTBI.4» e a4 hs4)) hc4 («tri:network_kvo_PumpPatientButtonVTBI.5» e a5 hs5)) hc5 («tri:network_kvo_PumpPatientButtonVTBI.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:network_kvo_PumpCCBRate.1» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.1» e a) :
    Triple («network_kvo_PumpCCBRate.1/Q» e) a («network_kvo_PumpCCBRate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_kvo_PumpCCBRate.2» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.2» e a) :
    Triple («network_kvo_PumpCCBRate.1/Q» e) a («network_kvo_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpCCBRate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpCCBRate.3» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.3» e a) :
    Triple («network_kvo_PumpBasalRate.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpCCBRate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpCCBRate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpCCBRate.5» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_PumpCCBRate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_PumpCCBRate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate» e a) :
    Triple («network_kvo_PumpCCBRate.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:network_kvo_PumpCCBRate.1» e a1 hs1)) hc1 («tri:network_kvo_PumpCCBRate.2» e a2 hs2)) hc2 («tri:network_kvo_PumpCCBRate.3» e a3 hs3)) hc3 («tri:network_kvo_PumpCCBRate.4» e a4 hs4)) hc4 («tri:network_kvo_PumpCCBRate.5» e a5 hs5)) hc5 («tri:network_kvo_PumpCCBRate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:network_kvo_ButtonDuringSquare.1» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.1» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a («network_kvo_PumpPatientButtonVTBI.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_kvo_ButtonDuringSquare.2» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.2» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a («network_kvo_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_ButtonDuringSquare.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_ButtonDuringSquare.3» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.3» e a) :
    Triple («network_kvo_PumpBasalRate.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_ButtonDuringSquare.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_ButtonDuringSquare.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_ButtonDuringSquare.5» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («network_kvo_ButtonDuringSquare.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:network_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («network_kvo_ButtonDuringSquare.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:network_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare» e a) :
    Triple («network_kvo_PumpPatientButtonVTBI.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:network_kvo_ButtonDuringSquare.1» e a1 hs1)) hc1 («tri:network_kvo_ButtonDuringSquare.2» e a2 hs2)) hc2 («tri:network_kvo_ButtonDuringSquare.3» e a3 hs3)) hc3 («tri:network_kvo_ButtonDuringSquare.4» e a4 hs4)) hc4 («tri:network_kvo_ButtonDuringSquare.5» e a5 hs5)) hc5 («tri:network_kvo_ButtonDuringSquare.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:resume_network_kvo.1» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.1» e a) :
    Triple («resume_network_kvo.1/Q» e) a («resume_network_kvo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:resume_network_kvo.2» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.2» e a) :
    Triple («resume_network_kvo.1/Q» e) a («sap.2/Q» e) :=
  reduce_assignment h (fun t h => («resume_network_kvo.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:resume_network_kvo.3» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.3» e a) :
    Triple («sap.2/Q» e) a («sap.3/Q» e) :=
  reduce_assignment h (fun t h => («resume_network_kvo.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:resume_network_kvo.4» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.4» e a) :
    Triple («sap.3/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («resume_network_kvo.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:resume_network_kvo.5» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.5» e a) :
    Triple (M_PumpBasalRate e) a («sap.5/Q» e) :=
  reduce_assignment h (fun t h => («resume_network_kvo.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:resume_network_kvo.6» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.6» e a) :
    Triple («sap.5/Q» e) a (M_PumpBasalRate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («resume_network_kvo.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:resume_network_kvo» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo» e a) :
    Triple («resume_network_kvo.1/Q» e) a (M_PumpBasalRate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:resume_network_kvo.1» e a1 hs1)) hc1 («tri:resume_network_kvo.2» e a2 hs2)) hc2 («tri:resume_network_kvo.3» e a3 hs3)) hc3 («tri:resume_network_kvo.4» e a4 hs4)) hc4 («tri:resume_network_kvo.5» e a5 hs5)) hc5 («tri:resume_network_kvo.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_kvo_PumpNetworkKVORate.1» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.1» e a) :
    Triple («alarm_kvo_PumpNetworkKVORate.1/Q» e) a («alarm_kvo_PumpNetworkKVORate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_kvo_PumpNetworkKVORate.2» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.2» e a) :
    Triple («alarm_kvo_PumpNetworkKVORate.1/Q» e) a («alarm_kvo_ButtonDuringSquare.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpNetworkKVORate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpNetworkKVORate.3» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.3» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.2/Q» e) a («alarm_kvo_ButtonDuringSquare.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpNetworkKVORate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.4» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.3/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpNetworkKVORate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpNetworkKVORate.5» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.5» e a) :
    Triple (M_PumpKVORate e) a («alarm_kvo_ButtonDuringSquare.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_kvo_PumpNetworkKVORate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_kvo_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.6» e a) :
    Triple («alarm_kvo_ButtonDuringSquare.5/Q» e) a (M_PumpKVORate e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_kvo_PumpNetworkKVORate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_kvo_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate» e a) :
    Triple («alarm_kvo_PumpNetworkKVORate.1/Q» e) a (M_PumpKVORate e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_kvo_PumpNetworkKVORate.1» e a1 hs1)) hc1 («tri:alarm_kvo_PumpNetworkKVORate.2» e a2 hs2)) hc2 («tri:alarm_kvo_PumpNetworkKVORate.3» e a3 hs3)) hc3 («tri:alarm_kvo_PumpNetworkKVORate.4» e a4 hs4)) hc4 («tri:alarm_kvo_PumpNetworkKVORate.5» e a5 hs5)) hc5 («tri:alarm_kvo_PumpNetworkKVORate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure» e a) :
    Triple («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_ButtonDuringSquare_hw_detected_failure.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e a) :
    Triple («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:stop_PumpNetworkKVORate.1» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.1» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a («stop_PumpKVORate.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_PumpNetworkKVORate.2» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.2» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a («stop_PumpBasalRate.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpNetworkKVORate.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpNetworkKVORate.3» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.3» e a) :
    Triple («stop_PumpBasalRate.2/Q» e) a («prd_end_priming.3/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpNetworkKVORate.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.4» e a) :
    Triple («prd_end_priming.3/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpNetworkKVORate.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpNetworkKVORate.5» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.5» e a) :
    Triple (M_WaitForStart e) a («prd_end_priming.5/Q» e) :=
  reduce_assignment h (fun t h => («stop_PumpNetworkKVORate.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:stop_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.6» e a) :
    Triple («prd_end_priming.5/Q» e) a (M_WaitForStart e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («stop_PumpNetworkKVORate.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate» e a) :
    Triple («stop_PumpKVORate.1/Q» e) a (M_WaitForStart e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:stop_PumpNetworkKVORate.1» e a1 hs1)) hc1 («tri:stop_PumpNetworkKVORate.2» e a2 hs2)) hc2 («tri:stop_PumpNetworkKVORate.3» e a3 hs3)) hc3 («tri:stop_PumpNetworkKVORate.4» e a4 hs4)) hc4 («tri:stop_PumpNetworkKVORate.5» e a5 hs5)) hc5 («tri:stop_PumpNetworkKVORate.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:flush_WaitForStart.1» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.1» e a) :
    Triple («flush_WaitForStart.1/Q» e) a («flush_WaitForStart.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:flush_WaitForStart.2» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.2» e a) :
    Triple («flush_WaitForStart.1/Q» e) a («flush_WaitForStart.2/Q» e) :=
  reduce_assignment h (fun t h => («flush_WaitForStart.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_WaitForStart.3» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.3» e a) :
    Triple («flush_WaitForStart.2/Q» e) a («flush_WaitForStart.3/Q» e) :=
  reduce_assignment h (fun t h => («flush_WaitForStart.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_WaitForStart.4» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.4» e a) :
    Triple («flush_WaitForStart.3/Q» e) a (M_Flushing e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («flush_WaitForStart.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:flush_WaitForStart.5» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.5» e a) :
    Triple (M_Flushing e) a («flush_WaitForStart.5/Q» e) :=
  reduce_assignment h (fun t h => («flush_WaitForStart.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_WaitForStart.6» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.6» e a) :
    Triple («flush_WaitForStart.5/Q» e) a (M_Flushing e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («flush_WaitForStart.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:flush_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart» e a) :
    Triple («flush_WaitForStart.1/Q» e) a (M_Flushing e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:flush_WaitForStart.1» e a1 hs1)) hc1 («tri:flush_WaitForStart.2» e a2 hs2)) hc2 («tri:flush_WaitForStart.3» e a3 hs3)) hc3 («tri:flush_WaitForStart.4» e a4 hs4)) hc4 («tri:flush_WaitForStart.5» e a5 hs5)) hc5 («tri:flush_WaitForStart.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:flush_PumpingSuspended.1» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.1» e a) :
    Triple («flush_WaitForStart.1/Q» e) a («flush_WaitForStart.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:flush_PumpingSuspended.2» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.2» e a) :
    Triple («flush_WaitForStart.1/Q» e) a («flush_WaitForStart.2/Q» e) :=
  reduce_assignment h (fun t h => («flush_PumpingSuspended.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_PumpingSuspended.3» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.3» e a) :
    Triple («flush_WaitForStart.2/Q» e) a («flush_WaitForStart.3/Q» e) :=
  reduce_assignment h (fun t h => («flush_PumpingSuspended.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_PumpingSuspended.4» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.4» e a) :
    Triple («flush_WaitForStart.3/Q» e) a (M_Flushing e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («flush_PumpingSuspended.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:flush_PumpingSuspended.5» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.5» e a) :
    Triple (M_Flushing e) a («flush_WaitForStart.5/Q» e) :=
  reduce_assignment h (fun t h => («flush_PumpingSuspended.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:flush_PumpingSuspended.6» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.6» e a) :
    Triple («flush_WaitForStart.5/Q» e) a (M_Flushing e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («flush_PumpingSuspended.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:flush_PumpingSuspended» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended» e a) :
    Triple («flush_WaitForStart.1/Q» e) a (M_Flushing e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:flush_PumpingSuspended.1» e a1 hs1)) hc1 («tri:flush_PumpingSuspended.2» e a2 hs2)) hc2 («tri:flush_PumpingSuspended.3» e a3 hs3)) hc3 («tri:flush_PumpingSuspended.4» e a4 hs4)) hc4 («tri:flush_PumpingSuspended.5» e a5 hs5)) hc5 («tri:flush_PumpingSuspended.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:end_flush.1» (e : Env) (a : Occurrence) (h : «sem:end_flush.1» e a) :
    Triple («end_flush.1/Q» e) a («end_flush.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:end_flush.2» (e : Env) (a : Occurrence) (h : «sem:end_flush.2» e a) :
    Triple («end_flush.1/Q» e) a («end_flush.2/Q» e) :=
  reduce_assignment h (fun t h => («end_flush.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:end_flush.3» (e : Env) (a : Occurrence) (h : «sem:end_flush.3» e a) :
    Triple («end_flush.2/Q» e) a («go.1/Q» e) :=
  reduce_assignment h (fun t h => («end_flush.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:end_flush.4» (e : Env) (a : Occurrence) (h : «sem:end_flush.4» e a) :
    Triple («go.1/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («end_flush.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:end_flush.5» (e : Env) (a : Occurrence) (h : «sem:end_flush.5» e a) :
    Triple (M_WaitForRx e) a («go.3/Q» e) :=
  reduce_assignment h (fun t h => («end_flush.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:end_flush.6» (e : Env) (a : Occurrence) (h : «sem:end_flush.6» e a) :
    Triple («go.3/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («end_flush.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:end_flush» (e : Env) (a : Occurrence) (h : «sem:end_flush» e a) :
    Triple («end_flush.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:end_flush.1» e a1 hs1)) hc1 («tri:end_flush.2» e a2 hs2)) hc2 («tri:end_flush.3» e a3 hs3)) hc3 («tri:end_flush.4» e a4 hs4)) hc4 («tri:end_flush.5» e a5 hs5)) hc5 («tri:end_flush.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_Flushing_hw_detected_failure.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.1» e a) :
    Triple («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a («alarm_halt_Flushing_hw_detected_failure.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_Flushing_hw_detected_failure.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.2» e a) :
    Triple («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a («alarm_halt_Flushing_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_hw_detected_failure.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_hw_detected_failure.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.3» e a) :
    Triple («alarm_halt_Flushing_hw_detected_failure.2/Q» e) a («go.1/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_hw_detected_failure.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.4» e a) :
    Triple («go.1/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Flushing_hw_detected_failure.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Flushing_hw_detected_failure.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.5» e a) :
    Triple (M_WaitForRx e) a («go.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_hw_detected_failure.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.6» e a) :
    Triple («go.3/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Flushing_hw_detected_failure.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Flushing_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure» e a) :
    Triple («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_Flushing_hw_detected_failure.1» e a1 hs1)) hc1 («tri:alarm_halt_Flushing_hw_detected_failure.2» e a2 hs2)) hc2 («tri:alarm_halt_Flushing_hw_detected_failure.3» e a3 hs3)) hc3 («tri:alarm_halt_Flushing_hw_detected_failure.4» e a4 hs4)) hc4 («tri:alarm_halt_Flushing_hw_detected_failure.5» e a5 hs5)) hc5 («tri:alarm_halt_Flushing_hw_detected_failure.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.1» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.1» e a) :
    Triple («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.2» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.2» e a) :
    Triple («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a («alarm_halt_Flushing_hw_detected_failure.2/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_stop_pumping_completely.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.3» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.3» e a) :
    Triple («alarm_halt_Flushing_hw_detected_failure.2/Q» e) a («go.1/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_stop_pumping_completely.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.4» e a) :
    Triple («go.1/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Flushing_stop_pumping_completely.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.5» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.5» e a) :
    Triple (M_WaitForRx e) a («go.3/Q» e) :=
  reduce_assignment h (fun t h => («alarm_halt_Flushing_stop_pumping_completely.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:alarm_halt_Flushing_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.6» e a) :
    Triple («go.3/Q» e) a (M_WaitForRx e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun t h => («alarm_halt_Flushing_stop_pumping_completely.6.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:alarm_halt_Flushing_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely» e a) :
    Triple («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a (M_WaitForRx e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:alarm_halt_Flushing_stop_pumping_completely.1» e a1 hs1)) hc1 («tri:alarm_halt_Flushing_stop_pumping_completely.2» e a2 hs2)) hc2 («tri:alarm_halt_Flushing_stop_pumping_completely.3» e a3 hs3)) hc3 («tri:alarm_halt_Flushing_stop_pumping_completely.4» e a4 hs4)) hc4 («tri:alarm_halt_Flushing_stop_pumping_completely.5» e a5 hs5)) hc5 («tri:alarm_halt_Flushing_stop_pumping_completely.6» e a6 hs6))
       hd (fun _ h => h)

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:go.2@go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) (hP : («go.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («go.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:go.2@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:go.1» e a1 hs1 p1)
     exact «out:go.2@go.2» e a2 hs2 p2

theorem «out:go.4@go.4» (e : Env) (a : Occurrence) (h : «sem:go.4» e a) (hP : («go.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («go.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:go.4@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:go.1» e a1 hs1 p1)
     have p3 := hc2 («tri:go.2» e a2 hs2 p2)
     have p4 := hc3 («tri:go.3» e a3 hs3 p3)
     exact «out:go.4@go.4» e a4 hs4 p4

theorem «out:rxpri.4@rxpri.4» (e : Env) (a : Occurrence) (h : «sem:rxpri.4» e a) (hP : («rxpri.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («rxpri.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:rxpri.4@rxpri» (e : Env) (a : Occurrence) (h : «sem:rxpri» e a) (hP : («rxpri.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:rxpri.1» e a1 hs1 p1)
     have p3 := hc2 («tri:rxpri.2» e a2 hs2 p2)
     have p4 := hc3 («tri:rxpri.3» e a3 hs3 p3)
     exact «out:rxpri.4@rxpri.4» e a4 hs4 p4

theorem «out:rxpri.6@rxpri.6» (e : Env) (a : Occurrence) (h : «sem:rxpri.6» e a) (hP : («rxpri.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («rxpri.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:rxpri.6@rxpri» (e : Env) (a : Occurrence) (h : «sem:rxpri» e a) (hP : («rxpri.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:rxpri.1» e a1 hs1 p1)
     have p3 := hc2 («tri:rxpri.2» e a2 hs2 p2)
     have p4 := hc3 («tri:rxpri.3» e a3 hs3 p3)
     have p5 := hc4 («tri:rxpri.4» e a4 hs4 p4)
     have p6 := hc5 («tri:rxpri.5» e a5 hs5 p5)
     exact «out:rxpri.6@rxpri.6» e a6 hs6 p6

theorem «out:prd_end_priming.4@prd_end_priming.4» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («prd_end_priming.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:prd_end_priming.4@prd_end_priming» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming» e a) (hP : («prd_end_priming.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:prd_end_priming.1» e a1 hs1 p1)
     have p3 := hc2 («tri:prd_end_priming.2» e a2 hs2 p2)
     have p4 := hc3 («tri:prd_end_priming.3» e a3 hs3 p3)
     exact «out:prd_end_priming.4@prd_end_priming.4» e a4 hs4 p4

theorem «out:prd_end_priming.6@prd_end_priming.6» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («prd_end_priming.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:prd_end_priming.6@prd_end_priming» (e : Env) (a : Occurrence) (h : «sem:prd_end_priming» e a) (hP : («prd_end_priming.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:prd_end_priming.1» e a1 hs1 p1)
     have p3 := hc2 («tri:prd_end_priming.2» e a2 hs2 p2)
     have p4 := hc3 («tri:prd_end_priming.3» e a3 hs3 p3)
     have p5 := hc4 («tri:prd_end_priming.4» e a4 hs4 p4)
     have p6 := hc5 («tri:prd_end_priming.5» e a5 hs5 p5)
     exact «out:prd_end_priming.6@prd_end_priming.6» e a6 hs6 p6

theorem «out:prd_timeout.3@prd_timeout.3» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.3» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («prd_timeout.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:prd_timeout.3@prd_timeout» (e : Env) (a : Occurrence) (h : «sem:prd_timeout» e a) (hP : («prd_end_priming.2/W» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:prd_timeout.1» e a1 hs1 p1)
     have p3 := hc2 («tri:prd_timeout.2» e a2 hs2 p2)
     exact «out:prd_timeout.3@prd_timeout.3» e a3 hs3 p3

theorem «out:prd_timeout.5@prd_timeout.5» (e : Env) (a : Occurrence) (h : «sem:prd_timeout.5» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («prd_timeout.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:prd_timeout.5@prd_timeout» (e : Env) (a : Occurrence) (h : «sem:prd_timeout» e a) (hP : («prd_end_priming.2/W» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:prd_timeout.1» e a1 hs1 p1)
     have p3 := hc2 («tri:prd_timeout.2» e a2 hs2 p2)
     have p4 := hc3 («tri:prd_timeout.3» e a3 hs3 p3)
     have p5 := hc4 («tri:prd_timeout.4» e a4 hs4 p4)
     exact «out:prd_timeout.5@prd_timeout.5» e a5 hs5 p5

theorem «out:pri.4@pri.4» (e : Env) (a : Occurrence) (h : «sem:pri.4» e a) (hP : («pri.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («pri.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pri.4@pri» (e : Env) (a : Occurrence) (h : «sem:pri» e a) (hP : («pri.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pri.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pri.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pri.3» e a3 hs3 p3)
     exact «out:pri.4@pri.4» e a4 hs4 p4

theorem «out:pri.6@pri.6» (e : Env) (a : Occurrence) (h : «sem:pri.6» e a) (hP : («pri.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («pri.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pri.6@pri» (e : Env) (a : Occurrence) (h : «sem:pri» e a) (hP : («pri.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pri.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pri.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pri.3» e a3 hs3 p3)
     have p5 := hc4 («tri:pri.4» e a4 hs4 p4)
     have p6 := hc5 («tri:pri.5» e a5 hs5 p5)
     exact «out:pri.6@pri.6» e a6 hs6 p6

theorem «out:sap.4@sap.4» (e : Env) (a : Occurrence) (h : «sem:sap.4» e a) (hP : («sap.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («sap.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:sap.4@sap» (e : Env) (a : Occurrence) (h : «sem:sap» e a) (hP : («sap.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:sap.1» e a1 hs1 p1)
     have p3 := hc2 («tri:sap.2» e a2 hs2 p2)
     have p4 := hc3 («tri:sap.3» e a3 hs3 p3)
     exact «out:sap.4@sap.4» e a4 hs4 p4

theorem «out:sap.6@sap.6» (e : Env) (a : Occurrence) (h : «sem:sap.6» e a) (hP : («sap.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («sap.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:sap.6@sap» (e : Env) (a : Occurrence) (h : «sem:sap» e a) (hP : («sap.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:sap.1» e a1 hs1 p1)
     have p3 := hc2 («tri:sap.2» e a2 hs2 p2)
     have p4 := hc3 («tri:sap.3» e a3 hs3 p3)
     have p5 := hc4 («tri:sap.4» e a4 hs4 p4)
     have p6 := hc5 («tri:sap.5» e a5 hs5 p5)
     exact «out:sap.6@sap.6» e a6 hs6 p6

theorem «out:patient_button.4@patient_button.4» (e : Env) (a : Occurrence) (h : «sem:patient_button.4» e a) (hP : («patient_button.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («patient_button.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:patient_button.4@patient_button» (e : Env) (a : Occurrence) (h : «sem:patient_button» e a) (hP : («patient_button.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:patient_button.1» e a1 hs1 p1)
     have p3 := hc2 («tri:patient_button.2» e a2 hs2 p2)
     have p4 := hc3 («tri:patient_button.3» e a3 hs3 p3)
     exact «out:patient_button.4@patient_button.4» e a4 hs4 p4

theorem «out:patient_button.6@patient_button.6» (e : Env) (a : Occurrence) (h : «sem:patient_button.6» e a) (hP : («patient_button.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («patient_button.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:patient_button.6@patient_button» (e : Env) (a : Occurrence) (h : «sem:patient_button» e a) (hP : («patient_button.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:patient_button.1» e a1 hs1 p1)
     have p3 := hc2 («tri:patient_button.2» e a2 hs2 p2)
     have p4 := hc3 («tri:patient_button.3» e a3 hs3 p3)
     have p5 := hc4 («tri:patient_button.4» e a4 hs4 p4)
     have p6 := hc5 («tri:patient_button.5» e a5 hs5 p5)
     exact «out:patient_button.6@patient_button.6» e a6 hs6 p6

theorem «out:vtbi_delivered.3@vtbi_delivered.3» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.3» e a) (hP : («sap.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («vtbi_delivered.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:vtbi_delivered.3@vtbi_delivered» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered» e a) (hP : («vtbi_delivered.1/W» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:vtbi_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:vtbi_delivered.2» e a2 hs2 p2)
     exact «out:vtbi_delivered.3@vtbi_delivered.3» e a3 hs3 p3

theorem «out:vtbi_delivered.5@vtbi_delivered.5» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered.5» e a) (hP : («sap.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («vtbi_delivered.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:vtbi_delivered.5@vtbi_delivered» (e : Env) (a : Occurrence) (h : «sem:vtbi_delivered» e a) (hP : («vtbi_delivered.1/W» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:vtbi_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:vtbi_delivered.2» e a2 hs2 p2)
     have p4 := hc3 («tri:vtbi_delivered.3» e a3 hs3 p3)
     have p5 := hc4 («tri:vtbi_delivered.4» e a4 hs4 p4)
     exact «out:vtbi_delivered.5@vtbi_delivered.5» e a5 hs5 p5

theorem «out:square_refused.1@square_refused.1» (e : Env) (a : Occurrence) (h : «sem:square_refused.1» e a) (hP : («square_refused/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_refused (effectiveEnd snd) ∧ («bolus_refused/M» e) (birth snd) :=
  ⟨a, h.2, («square_refused.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_refused.1@square_refused» (e : Env) (a : Occurrence) (h : «sem:square_refused» e a) (hP : («square_refused/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_refused (effectiveEnd snd) ∧ («bolus_refused/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:square_refused.1@square_refused.1» e a1 hs1 p1

theorem «out:square_bolus.5@square_bolus.5» (e : Env) (a : Occurrence) (h : «sem:square_bolus.5» e a) (hP : («square_bolus.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («square_bolus.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_bolus.5@square_bolus» (e : Env) (a : Occurrence) (h : «sem:square_bolus» e a) (hP : («square_bolus/P» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:square_bolus.1» e a1 hs1 p1)
     have p3 := hc2 («tri:square_bolus.2» e a2 hs2 p2)
     have p4 := hc3 («tri:square_bolus.3» e a3 hs3 p3)
     have p5 := hc4 («tri:square_bolus.4» e a4 hs4 p4)
     exact «out:square_bolus.5@square_bolus.5» e a5 hs5 p5

theorem «out:square_bolus.7@square_bolus.7» (e : Env) (a : Occurrence) (h : «sem:square_bolus.7» e a) (hP : («square_bolus.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («square_bolus.7.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_bolus.7@square_bolus» (e : Env) (a : Occurrence) (h : «sem:square_bolus» e a) (hP : («square_bolus/P» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:square_bolus.1» e a1 hs1 p1)
     have p3 := hc2 («tri:square_bolus.2» e a2 hs2 p2)
     have p4 := hc3 («tri:square_bolus.3» e a3 hs3 p3)
     have p5 := hc4 («tri:square_bolus.4» e a4 hs4 p4)
     have p6 := hc5 («tri:square_bolus.5» e a5 hs5 p5)
     have p7 := hc6 («tri:square_bolus.6» e a6 hs6 p6)
     exact «out:square_bolus.7@square_bolus.7» e a7 hs7 p7

theorem «out:square_delivered.3@square_delivered.3» (e : Env) (a : Occurrence) (h : «sem:square_delivered.3» e a) (hP : («sap.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («square_delivered.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_delivered.3@square_delivered» (e : Env) (a : Occurrence) (h : «sem:square_delivered» e a) (hP : («vtbi_delivered.1/W» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:square_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:square_delivered.2» e a2 hs2 p2)
     exact «out:square_delivered.3@square_delivered.3» e a3 hs3 p3

theorem «out:square_delivered.5@square_delivered.5» (e : Env) (a : Occurrence) (h : «sem:square_delivered.5» e a) (hP : («sap.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («square_delivered.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:square_delivered.5@square_delivered» (e : Env) (a : Occurrence) (h : «sem:square_delivered» e a) (hP : («vtbi_delivered.1/W» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:square_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:square_delivered.2» e a2 hs2 p2)
     have p4 := hc3 («tri:square_delivered.3» e a3 hs3 p3)
     have p5 := hc4 («tri:square_delivered.4» e a4 hs4 p4)
     exact «out:square_delivered.5@square_delivered.5» e a5 hs5 p5

theorem «out:pb_square.5@pb_square.5» (e : Env) (a : Occurrence) (h : «sem:pb_square.5» e a) (hP : («pb_square.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («pb_square.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pb_square.5@pb_square» (e : Env) (a : Occurrence) (h : «sem:pb_square» e a) (hP : («pb_square.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pb_square.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pb_square.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pb_square.3» e a3 hs3 p3)
     have p5 := hc4 («tri:pb_square.4» e a4 hs4 p4)
     exact «out:pb_square.5@pb_square.5» e a5 hs5 p5

theorem «out:pb_square.7@pb_square.7» (e : Env) (a : Occurrence) (h : «sem:pb_square.7» e a) (hP : («pb_square.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («pb_square.7.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pb_square.7@pb_square» (e : Env) (a : Occurrence) (h : «sem:pb_square» e a) (hP : («pb_square.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pb_square.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pb_square.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pb_square.3» e a3 hs3 p3)
     have p5 := hc4 («tri:pb_square.4» e a4 hs4 p4)
     have p6 := hc5 («tri:pb_square.5» e a5 hs5 p5)
     have p7 := hc6 («tri:pb_square.6» e a6 hs6 p6)
     exact «out:pb_square.7@pb_square.7» e a7 hs7 p7

theorem «out:pb_square_delivered.4@pb_square_delivered.4» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.4» e a) (hP : («square_bolus.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («pb_square_delivered.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pb_square_delivered.4@pb_square_delivered» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered» e a) (hP : («square_bolus.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pb_square_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pb_square_delivered.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pb_square_delivered.3» e a3 hs3 p3)
     exact «out:pb_square_delivered.4@pb_square_delivered.4» e a4 hs4 p4

theorem «out:pb_square_delivered.6@pb_square_delivered.6» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered.6» e a) (hP : («square_bolus.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («pb_square_delivered.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:pb_square_delivered.6@pb_square_delivered» (e : Env) (a : Occurrence) (h : «sem:pb_square_delivered» e a) (hP : («square_bolus.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pb_square_delivered.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pb_square_delivered.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pb_square_delivered.3» e a3 hs3 p3)
     have p5 := hc4 («tri:pb_square_delivered.4» e a4 hs4 p4)
     have p6 := hc5 («tri:pb_square_delivered.5» e a5 hs5 p5)
     exact «out:pb_square_delivered.6@pb_square_delivered.6» e a6 hs6 p6

theorem «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.4@alarm_halt_ButtonDuringSquare_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_ButtonDuringSquare_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.4@alarm_halt_ButtonDuringSquare_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure» e a) (hP : («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.4@alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.6@alarm_halt_ButtonDuringSquare_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_ButtonDuringSquare_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.6@alarm_halt_ButtonDuringSquare_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure» e a) (hP : («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_ButtonDuringSquare_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.6@alarm_halt_ButtonDuringSquare_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4@alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_ButtonDuringSquare_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4@alarm_halt_ButtonDuringSquare_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely» e a) (hP : («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4@alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6@alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_ButtonDuringSquare_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6@alarm_halt_ButtonDuringSquare_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely» e a) (hP : («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6@alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpCCBRate_hw_detected_failure.4@alarm_halt_PumpCCBRate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpCCBRate_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpCCBRate_hw_detected_failure.4@alarm_halt_PumpCCBRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure» e a) (hP : («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpCCBRate_hw_detected_failure.4@alarm_halt_PumpCCBRate_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpCCBRate_hw_detected_failure.6@alarm_halt_PumpCCBRate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpCCBRate_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpCCBRate_hw_detected_failure.6@alarm_halt_PumpCCBRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_hw_detected_failure» e a) (hP : («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpCCBRate_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpCCBRate_hw_detected_failure.6@alarm_halt_PumpCCBRate_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpCCBRate_stop_pumping_completely.4@alarm_halt_PumpCCBRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpCCBRate_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpCCBRate_stop_pumping_completely.4@alarm_halt_PumpCCBRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpCCBRate_stop_pumping_completely.4@alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpCCBRate_stop_pumping_completely.6@alarm_halt_PumpCCBRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpCCBRate_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpCCBRate_stop_pumping_completely.6@alarm_halt_PumpCCBRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpCCBRate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpCCBRate_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpCCBRate_stop_pumping_completely.6@alarm_halt_PumpCCBRate_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpBasalRate_hw_detected_failure.4@alarm_halt_PumpBasalRate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpBasalRate_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpBasalRate_hw_detected_failure.4@alarm_halt_PumpBasalRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure» e a) (hP : («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpBasalRate_hw_detected_failure.4@alarm_halt_PumpBasalRate_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpBasalRate_hw_detected_failure.6@alarm_halt_PumpBasalRate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpBasalRate_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpBasalRate_hw_detected_failure.6@alarm_halt_PumpBasalRate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_hw_detected_failure» e a) (hP : («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpBasalRate_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpBasalRate_hw_detected_failure.6@alarm_halt_PumpBasalRate_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpBasalRate_stop_pumping_completely.4@alarm_halt_PumpBasalRate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpBasalRate_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpBasalRate_stop_pumping_completely.4@alarm_halt_PumpBasalRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpBasalRate_stop_pumping_completely.4@alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpBasalRate_stop_pumping_completely.6@alarm_halt_PumpBasalRate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpBasalRate_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpBasalRate_stop_pumping_completely.6@alarm_halt_PumpBasalRate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpBasalRate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpBasalRate_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpBasalRate_stop_pumping_completely.6@alarm_halt_PumpBasalRate_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e a) (hP : («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e a) (hP : («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e a) (hP : («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e a) (hP : («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_kvo_ButtonDuringSquare.4@alarm_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_ButtonDuringSquare.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_ButtonDuringSquare.4@alarm_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare» e a) (hP : («alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_ButtonDuringSquare.3» e a3 hs3 p3)
     exact «out:alarm_kvo_ButtonDuringSquare.4@alarm_kvo_ButtonDuringSquare.4» e a4 hs4 p4

theorem «out:alarm_kvo_ButtonDuringSquare.6@alarm_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_ButtonDuringSquare.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_ButtonDuringSquare.6@alarm_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_ButtonDuringSquare» e a) (hP : («alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_ButtonDuringSquare.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_ButtonDuringSquare.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_ButtonDuringSquare.5» e a5 hs5 p5)
     exact «out:alarm_kvo_ButtonDuringSquare.6@alarm_kvo_ButtonDuringSquare.6» e a6 hs6 p6

theorem «out:alarm_kvo_PumpCCBRate.4@alarm_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpCCBRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpCCBRate.4@alarm_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate» e a) (hP : («alarm_kvo_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpCCBRate.3» e a3 hs3 p3)
     exact «out:alarm_kvo_PumpCCBRate.4@alarm_kvo_PumpCCBRate.4» e a4 hs4 p4

theorem «out:alarm_kvo_PumpCCBRate.6@alarm_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpCCBRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpCCBRate.6@alarm_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpCCBRate» e a) (hP : («alarm_kvo_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpCCBRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_PumpCCBRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_PumpCCBRate.5» e a5 hs5 p5)
     exact «out:alarm_kvo_PumpCCBRate.6@alarm_kvo_PumpCCBRate.6» e a6 hs6 p6

theorem «out:alarm_kvo_PumpBasalRate.4@alarm_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpBasalRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpBasalRate.4@alarm_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate» e a) (hP : («alarm_kvo_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpBasalRate.3» e a3 hs3 p3)
     exact «out:alarm_kvo_PumpBasalRate.4@alarm_kvo_PumpBasalRate.4» e a4 hs4 p4

theorem «out:alarm_kvo_PumpBasalRate.6@alarm_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpBasalRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpBasalRate.6@alarm_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpBasalRate» e a) (hP : («alarm_kvo_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpBasalRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_PumpBasalRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_PumpBasalRate.5» e a5 hs5 p5)
     exact «out:alarm_kvo_PumpBasalRate.6@alarm_kvo_PumpBasalRate.6» e a6 hs6 p6

theorem «out:alarm_kvo_PumpPatientButtonVTBI.4@alarm_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpPatientButtonVTBI.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpPatientButtonVTBI.4@alarm_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI» e a) (hP : («alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     exact «out:alarm_kvo_PumpPatientButtonVTBI.4@alarm_kvo_PumpPatientButtonVTBI.4» e a4 hs4 p4

theorem «out:alarm_kvo_PumpPatientButtonVTBI.6@alarm_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpPatientButtonVTBI.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpPatientButtonVTBI.6@alarm_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpPatientButtonVTBI» e a) (hP : («alarm_kvo_ButtonDuringSquare.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_PumpPatientButtonVTBI.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_PumpPatientButtonVTBI.5» e a5 hs5 p5)
     exact «out:alarm_kvo_PumpPatientButtonVTBI.6@alarm_kvo_PumpPatientButtonVTBI.6» e a6 hs6 p6

theorem «out:stop_PumpBasalRate.4@stop_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_PumpBasalRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpBasalRate.4@stop_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate» e a) (hP : («stop_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpBasalRate.3» e a3 hs3 p3)
     exact «out:stop_PumpBasalRate.4@stop_PumpBasalRate.4» e a4 hs4 p4

theorem «out:stop_PumpBasalRate.6@stop_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_PumpBasalRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpBasalRate.6@stop_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpBasalRate» e a) (hP : («stop_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpBasalRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_PumpBasalRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_PumpBasalRate.5» e a5 hs5 p5)
     exact «out:stop_PumpBasalRate.6@stop_PumpBasalRate.6» e a6 hs6 p6

theorem «out:stop_PumpPatientButtonVTBI.4@stop_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_PumpPatientButtonVTBI.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpPatientButtonVTBI.4@stop_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI» e a) (hP : («stop_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     exact «out:stop_PumpPatientButtonVTBI.4@stop_PumpPatientButtonVTBI.4» e a4 hs4 p4

theorem «out:stop_PumpPatientButtonVTBI.6@stop_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_PumpPatientButtonVTBI.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpPatientButtonVTBI.6@stop_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:stop_PumpPatientButtonVTBI» e a) (hP : («stop_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_PumpPatientButtonVTBI.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_PumpPatientButtonVTBI.5» e a5 hs5 p5)
     exact «out:stop_PumpPatientButtonVTBI.6@stop_PumpPatientButtonVTBI.6» e a6 hs6 p6

theorem «out:stop_PumpCCBRate.4@stop_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_PumpCCBRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpCCBRate.4@stop_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate» e a) (hP : («stop_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpCCBRate.3» e a3 hs3 p3)
     exact «out:stop_PumpCCBRate.4@stop_PumpCCBRate.4» e a4 hs4 p4

theorem «out:stop_PumpCCBRate.6@stop_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_PumpCCBRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpCCBRate.6@stop_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpCCBRate» e a) (hP : («stop_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpCCBRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_PumpCCBRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_PumpCCBRate.5» e a5 hs5 p5)
     exact «out:stop_PumpCCBRate.6@stop_PumpCCBRate.6» e a6 hs6 p6

theorem «out:stop_ButtonDuringSquare.4@stop_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_ButtonDuringSquare.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_ButtonDuringSquare.4@stop_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare» e a) (hP : («stop_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_ButtonDuringSquare.3» e a3 hs3 p3)
     exact «out:stop_ButtonDuringSquare.4@stop_ButtonDuringSquare.4» e a4 hs4 p4

theorem «out:stop_ButtonDuringSquare.6@stop_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_ButtonDuringSquare.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_ButtonDuringSquare.6@stop_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:stop_ButtonDuringSquare» e a) (hP : («stop_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_ButtonDuringSquare.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_ButtonDuringSquare.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_ButtonDuringSquare.5» e a5 hs5 p5)
     exact «out:stop_ButtonDuringSquare.6@stop_ButtonDuringSquare.6» e a6 hs6 p6

theorem «out:stop_PumpKVORate.4@stop_PumpKVORate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_PumpKVORate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpKVORate.4@stop_PumpKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate» e a) (hP : («stop_PumpKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpKVORate.3» e a3 hs3 p3)
     exact «out:stop_PumpKVORate.4@stop_PumpKVORate.4» e a4 hs4 p4

theorem «out:stop_PumpKVORate.6@stop_PumpKVORate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_PumpKVORate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpKVORate.6@stop_PumpKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpKVORate» e a) (hP : («stop_PumpKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpKVORate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_PumpKVORate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_PumpKVORate.5» e a5 hs5 p5)
     exact «out:stop_PumpKVORate.6@stop_PumpKVORate.6» e a6 hs6 p6

theorem «out:alarm_halt_WaitForStart_hw_detected_failure.4@alarm_halt_WaitForStart_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_WaitForStart_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_WaitForStart_hw_detected_failure.4@alarm_halt_WaitForStart_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure» e a) (hP : («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_WaitForStart_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_WaitForStart_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_WaitForStart_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_WaitForStart_hw_detected_failure.4@alarm_halt_WaitForStart_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_WaitForStart_hw_detected_failure.6@alarm_halt_WaitForStart_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_WaitForStart_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_WaitForStart_hw_detected_failure.6@alarm_halt_WaitForStart_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_hw_detected_failure» e a) (hP : («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_WaitForStart_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_WaitForStart_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_WaitForStart_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_WaitForStart_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_WaitForStart_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_WaitForStart_hw_detected_failure.6@alarm_halt_WaitForStart_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_WaitForStart_stop_pumping_completely.4@alarm_halt_WaitForStart_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_WaitForStart_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_WaitForStart_stop_pumping_completely.4@alarm_halt_WaitForStart_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely» e a) (hP : («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_WaitForStart_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_WaitForStart_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_WaitForStart_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_WaitForStart_stop_pumping_completely.4@alarm_halt_WaitForStart_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_WaitForStart_stop_pumping_completely.6@alarm_halt_WaitForStart_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_WaitForStart_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_WaitForStart_stop_pumping_completely.6@alarm_halt_WaitForStart_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_WaitForStart_stop_pumping_completely» e a) (hP : («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_WaitForStart_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_WaitForStart_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_WaitForStart_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_WaitForStart_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_WaitForStart_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_WaitForStart_stop_pumping_completely.6@alarm_halt_WaitForStart_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_halt_Priming_hw_detected_failure.4@alarm_halt_Priming_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Priming_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Priming_hw_detected_failure.4@alarm_halt_Priming_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure» e a) (hP : («alarm_halt_Priming_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Priming_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Priming_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Priming_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_Priming_hw_detected_failure.4@alarm_halt_Priming_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_Priming_hw_detected_failure.6@alarm_halt_Priming_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Priming_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Priming_hw_detected_failure.6@alarm_halt_Priming_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_hw_detected_failure» e a) (hP : («alarm_halt_Priming_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Priming_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Priming_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Priming_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_Priming_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_Priming_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_Priming_hw_detected_failure.6@alarm_halt_Priming_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_Priming_stop_pumping_completely.4@alarm_halt_Priming_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Priming_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Priming_stop_pumping_completely.4@alarm_halt_Priming_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely» e a) (hP : («alarm_halt_Priming_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Priming_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Priming_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Priming_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_Priming_stop_pumping_completely.4@alarm_halt_Priming_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_Priming_stop_pumping_completely.6@alarm_halt_Priming_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Priming_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Priming_stop_pumping_completely.6@alarm_halt_Priming_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Priming_stop_pumping_completely» e a) (hP : («alarm_halt_Priming_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Priming_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Priming_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Priming_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_Priming_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_Priming_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_Priming_stop_pumping_completely.6@alarm_halt_Priming_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpKVORate_hw_detected_failure.4@alarm_halt_PumpKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpKVORate_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpKVORate_hw_detected_failure.4@alarm_halt_PumpKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure» e a) (hP : («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpKVORate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpKVORate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpKVORate_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpKVORate_hw_detected_failure.4@alarm_halt_PumpKVORate_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpKVORate_hw_detected_failure.6@alarm_halt_PumpKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpKVORate_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpKVORate_hw_detected_failure.6@alarm_halt_PumpKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_hw_detected_failure» e a) (hP : («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpKVORate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpKVORate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpKVORate_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpKVORate_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpKVORate_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpKVORate_hw_detected_failure.6@alarm_halt_PumpKVORate_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpKVORate_stop_pumping_completely.4@alarm_halt_PumpKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpKVORate_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpKVORate_stop_pumping_completely.4@alarm_halt_PumpKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpKVORate_stop_pumping_completely.4@alarm_halt_PumpKVORate_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpKVORate_stop_pumping_completely.6@alarm_halt_PumpKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpKVORate_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpKVORate_stop_pumping_completely.6@alarm_halt_PumpKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpKVORate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpKVORate_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpKVORate_stop_pumping_completely.6@alarm_halt_PumpKVORate_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:alarm_kvo_WaitForStart.4@alarm_kvo_WaitForStart.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_WaitForStart.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_WaitForStart.4@alarm_kvo_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart» e a) (hP : («alarm_kvo_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_WaitForStart.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_WaitForStart.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_WaitForStart.3» e a3 hs3 p3)
     exact «out:alarm_kvo_WaitForStart.4@alarm_kvo_WaitForStart.4» e a4 hs4 p4

theorem «out:alarm_kvo_WaitForStart.6@alarm_kvo_WaitForStart.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_WaitForStart.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_WaitForStart.6@alarm_kvo_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_WaitForStart» e a) (hP : («alarm_kvo_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_WaitForStart.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_WaitForStart.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_WaitForStart.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_WaitForStart.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_WaitForStart.5» e a5 hs5 p5)
     exact «out:alarm_kvo_WaitForStart.6@alarm_kvo_WaitForStart.6» e a6 hs6 p6

theorem «out:alarm_kvo_Priming.4@alarm_kvo_Priming.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_Priming.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_Priming.4@alarm_kvo_Priming» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming» e a) (hP : («alarm_kvo_Priming.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_Priming.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_Priming.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_Priming.3» e a3 hs3 p3)
     exact «out:alarm_kvo_Priming.4@alarm_kvo_Priming.4» e a4 hs4 p4

theorem «out:alarm_kvo_Priming.6@alarm_kvo_Priming.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_Priming.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_Priming.6@alarm_kvo_Priming» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_Priming» e a) (hP : («alarm_kvo_Priming.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_Priming.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_Priming.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_Priming.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_Priming.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_Priming.5» e a5 hs5 p5)
     exact «out:alarm_kvo_Priming.6@alarm_kvo_Priming.6» e a6 hs6 p6

theorem «out:network_kvo_PumpBasalRate.4@network_kvo_PumpBasalRate.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpBasalRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpBasalRate.4@network_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate» e a) (hP : («network_kvo_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpBasalRate.3» e a3 hs3 p3)
     exact «out:network_kvo_PumpBasalRate.4@network_kvo_PumpBasalRate.4» e a4 hs4 p4

theorem «out:network_kvo_PumpBasalRate.6@network_kvo_PumpBasalRate.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpBasalRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpBasalRate.6@network_kvo_PumpBasalRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpBasalRate» e a) (hP : («network_kvo_PumpBasalRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpBasalRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpBasalRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpBasalRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:network_kvo_PumpBasalRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:network_kvo_PumpBasalRate.5» e a5 hs5 p5)
     exact «out:network_kvo_PumpBasalRate.6@network_kvo_PumpBasalRate.6» e a6 hs6 p6

theorem «out:network_kvo_PumpPatientButtonVTBI.4@network_kvo_PumpPatientButtonVTBI.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpPatientButtonVTBI.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpPatientButtonVTBI.4@network_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI» e a) (hP : («network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     exact «out:network_kvo_PumpPatientButtonVTBI.4@network_kvo_PumpPatientButtonVTBI.4» e a4 hs4 p4

theorem «out:network_kvo_PumpPatientButtonVTBI.6@network_kvo_PumpPatientButtonVTBI.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpPatientButtonVTBI.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpPatientButtonVTBI.6@network_kvo_PumpPatientButtonVTBI» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpPatientButtonVTBI» e a) (hP : («network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpPatientButtonVTBI.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpPatientButtonVTBI.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpPatientButtonVTBI.3» e a3 hs3 p3)
     have p5 := hc4 («tri:network_kvo_PumpPatientButtonVTBI.4» e a4 hs4 p4)
     have p6 := hc5 («tri:network_kvo_PumpPatientButtonVTBI.5» e a5 hs5 p5)
     exact «out:network_kvo_PumpPatientButtonVTBI.6@network_kvo_PumpPatientButtonVTBI.6» e a6 hs6 p6

theorem «out:network_kvo_PumpCCBRate.4@network_kvo_PumpCCBRate.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpCCBRate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpCCBRate.4@network_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate» e a) (hP : («network_kvo_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpCCBRate.3» e a3 hs3 p3)
     exact «out:network_kvo_PumpCCBRate.4@network_kvo_PumpCCBRate.4» e a4 hs4 p4

theorem «out:network_kvo_PumpCCBRate.6@network_kvo_PumpCCBRate.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («network_kvo_PumpCCBRate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_PumpCCBRate.6@network_kvo_PumpCCBRate» (e : Env) (a : Occurrence) (h : «sem:network_kvo_PumpCCBRate» e a) (hP : («network_kvo_PumpCCBRate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_PumpCCBRate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_PumpCCBRate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_PumpCCBRate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:network_kvo_PumpCCBRate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:network_kvo_PumpCCBRate.5» e a5 hs5 p5)
     exact «out:network_kvo_PumpCCBRate.6@network_kvo_PumpCCBRate.6» e a6 hs6 p6

theorem «out:network_kvo_ButtonDuringSquare.4@network_kvo_ButtonDuringSquare.4» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («network_kvo_ButtonDuringSquare.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_ButtonDuringSquare.4@network_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare» e a) (hP : («network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_ButtonDuringSquare.3» e a3 hs3 p3)
     exact «out:network_kvo_ButtonDuringSquare.4@network_kvo_ButtonDuringSquare.4» e a4 hs4 p4

theorem «out:network_kvo_ButtonDuringSquare.6@network_kvo_ButtonDuringSquare.6» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («network_kvo_ButtonDuringSquare.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:network_kvo_ButtonDuringSquare.6@network_kvo_ButtonDuringSquare» (e : Env) (a : Occurrence) (h : «sem:network_kvo_ButtonDuringSquare» e a) (hP : («network_kvo_PumpPatientButtonVTBI.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:network_kvo_ButtonDuringSquare.1» e a1 hs1 p1)
     have p3 := hc2 («tri:network_kvo_ButtonDuringSquare.2» e a2 hs2 p2)
     have p4 := hc3 («tri:network_kvo_ButtonDuringSquare.3» e a3 hs3 p3)
     have p5 := hc4 («tri:network_kvo_ButtonDuringSquare.4» e a4 hs4 p4)
     have p6 := hc5 («tri:network_kvo_ButtonDuringSquare.5» e a5 hs5 p5)
     exact «out:network_kvo_ButtonDuringSquare.6@network_kvo_ButtonDuringSquare.6» e a6 hs6 p6

theorem «out:resume_network_kvo.4@resume_network_kvo.4» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.4» e a) (hP : («sap.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («resume_network_kvo.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:resume_network_kvo.4@resume_network_kvo» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo» e a) (hP : («resume_network_kvo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:resume_network_kvo.1» e a1 hs1 p1)
     have p3 := hc2 («tri:resume_network_kvo.2» e a2 hs2 p2)
     have p4 := hc3 («tri:resume_network_kvo.3» e a3 hs3 p3)
     exact «out:resume_network_kvo.4@resume_network_kvo.4» e a4 hs4 p4

theorem «out:resume_network_kvo.6@resume_network_kvo.6» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo.6» e a) (hP : («sap.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («resume_network_kvo.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:resume_network_kvo.6@resume_network_kvo» (e : Env) (a : Occurrence) (h : «sem:resume_network_kvo» e a) (hP : («resume_network_kvo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:resume_network_kvo.1» e a1 hs1 p1)
     have p3 := hc2 («tri:resume_network_kvo.2» e a2 hs2 p2)
     have p4 := hc3 («tri:resume_network_kvo.3» e a3 hs3 p3)
     have p5 := hc4 («tri:resume_network_kvo.4» e a4 hs4 p4)
     have p6 := hc5 («tri:resume_network_kvo.5» e a5 hs5 p5)
     exact «out:resume_network_kvo.6@resume_network_kvo.6» e a6 hs6 p6

theorem «out:alarm_kvo_PumpNetworkKVORate.4@alarm_kvo_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.4» e a) (hP : («alarm_kvo_ButtonDuringSquare.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpNetworkKVORate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpNetworkKVORate.4@alarm_kvo_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate» e a) (hP : («alarm_kvo_PumpNetworkKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpNetworkKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpNetworkKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpNetworkKVORate.3» e a3 hs3 p3)
     exact «out:alarm_kvo_PumpNetworkKVORate.4@alarm_kvo_PumpNetworkKVORate.4» e a4 hs4 p4

theorem «out:alarm_kvo_PumpNetworkKVORate.6@alarm_kvo_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate.6» e a) (hP : («alarm_kvo_ButtonDuringSquare.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_kvo_PumpNetworkKVORate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_kvo_PumpNetworkKVORate.6@alarm_kvo_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:alarm_kvo_PumpNetworkKVORate» e a) (hP : («alarm_kvo_PumpNetworkKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_kvo_PumpNetworkKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_kvo_PumpNetworkKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_kvo_PumpNetworkKVORate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_kvo_PumpNetworkKVORate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_kvo_PumpNetworkKVORate.5» e a5 hs5 p5)
     exact «out:alarm_kvo_PumpNetworkKVORate.6@alarm_kvo_PumpNetworkKVORate.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4@alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpNetworkKVORate_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4@alarm_halt_PumpNetworkKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure» e a) (hP : («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4@alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6@alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpNetworkKVORate_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6@alarm_halt_PumpNetworkKVORate_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure» e a) (hP : («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6@alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4@alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4@alarm_halt_PumpNetworkKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4@alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6@alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6@alarm_halt_PumpNetworkKVORate_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e a) (hP : («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6@alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» e a6 hs6 p6

theorem «out:stop_PumpNetworkKVORate.4@stop_PumpNetworkKVORate.4» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.4» e a) (hP : («prd_end_priming.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («stop_PumpNetworkKVORate.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpNetworkKVORate.4@stop_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate» e a) (hP : («stop_PumpKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpNetworkKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpNetworkKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpNetworkKVORate.3» e a3 hs3 p3)
     exact «out:stop_PumpNetworkKVORate.4@stop_PumpNetworkKVORate.4» e a4 hs4 p4

theorem «out:stop_PumpNetworkKVORate.6@stop_PumpNetworkKVORate.6» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate.6» e a) (hP : («prd_end_priming.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («stop_PumpNetworkKVORate.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:stop_PumpNetworkKVORate.6@stop_PumpNetworkKVORate» (e : Env) (a : Occurrence) (h : «sem:stop_PumpNetworkKVORate» e a) (hP : («stop_PumpKVORate.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_PumpNetworkKVORate.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_PumpNetworkKVORate.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_PumpNetworkKVORate.3» e a3 hs3 p3)
     have p5 := hc4 («tri:stop_PumpNetworkKVORate.4» e a4 hs4 p4)
     have p6 := hc5 («tri:stop_PumpNetworkKVORate.5» e a5 hs5 p5)
     exact «out:stop_PumpNetworkKVORate.6@stop_PumpNetworkKVORate.6» e a6 hs6 p6

theorem «out:flush_WaitForStart.4@flush_WaitForStart.4» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.4» e a) (hP : («flush_WaitForStart.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («flush_WaitForStart.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:flush_WaitForStart.4@flush_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart» e a) (hP : («flush_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:flush_WaitForStart.1» e a1 hs1 p1)
     have p3 := hc2 («tri:flush_WaitForStart.2» e a2 hs2 p2)
     have p4 := hc3 («tri:flush_WaitForStart.3» e a3 hs3 p3)
     exact «out:flush_WaitForStart.4@flush_WaitForStart.4» e a4 hs4 p4

theorem «out:flush_WaitForStart.6@flush_WaitForStart.6» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart.6» e a) (hP : («flush_WaitForStart.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («flush_WaitForStart.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:flush_WaitForStart.6@flush_WaitForStart» (e : Env) (a : Occurrence) (h : «sem:flush_WaitForStart» e a) (hP : («flush_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:flush_WaitForStart.1» e a1 hs1 p1)
     have p3 := hc2 («tri:flush_WaitForStart.2» e a2 hs2 p2)
     have p4 := hc3 («tri:flush_WaitForStart.3» e a3 hs3 p3)
     have p5 := hc4 («tri:flush_WaitForStart.4» e a4 hs4 p4)
     have p6 := hc5 («tri:flush_WaitForStart.5» e a5 hs5 p5)
     exact «out:flush_WaitForStart.6@flush_WaitForStart.6» e a6 hs6 p6

theorem «out:flush_PumpingSuspended.4@flush_PumpingSuspended.4» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.4» e a) (hP : («flush_WaitForStart.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («flush_PumpingSuspended.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:flush_PumpingSuspended.4@flush_PumpingSuspended» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended» e a) (hP : («flush_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:flush_PumpingSuspended.1» e a1 hs1 p1)
     have p3 := hc2 («tri:flush_PumpingSuspended.2» e a2 hs2 p2)
     have p4 := hc3 («tri:flush_PumpingSuspended.3» e a3 hs3 p3)
     exact «out:flush_PumpingSuspended.4@flush_PumpingSuspended.4» e a4 hs4 p4

theorem «out:flush_PumpingSuspended.6@flush_PumpingSuspended.6» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended.6» e a) (hP : («flush_WaitForStart.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («flush_PumpingSuspended.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:flush_PumpingSuspended.6@flush_PumpingSuspended» (e : Env) (a : Occurrence) (h : «sem:flush_PumpingSuspended» e a) (hP : («flush_WaitForStart.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:flush_PumpingSuspended.1» e a1 hs1 p1)
     have p3 := hc2 («tri:flush_PumpingSuspended.2» e a2 hs2 p2)
     have p4 := hc3 («tri:flush_PumpingSuspended.3» e a3 hs3 p3)
     have p5 := hc4 («tri:flush_PumpingSuspended.4» e a4 hs4 p4)
     have p6 := hc5 («tri:flush_PumpingSuspended.5» e a5 hs5 p5)
     exact «out:flush_PumpingSuspended.6@flush_PumpingSuspended.6» e a6 hs6 p6

theorem «out:end_flush.4@end_flush.4» (e : Env) (a : Occurrence) (h : «sem:end_flush.4» e a) (hP : («go.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («end_flush.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:end_flush.4@end_flush» (e : Env) (a : Occurrence) (h : «sem:end_flush» e a) (hP : («end_flush.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:end_flush.1» e a1 hs1 p1)
     have p3 := hc2 («tri:end_flush.2» e a2 hs2 p2)
     have p4 := hc3 («tri:end_flush.3» e a3 hs3 p3)
     exact «out:end_flush.4@end_flush.4» e a4 hs4 p4

theorem «out:end_flush.6@end_flush.6» (e : Env) (a : Occurrence) (h : «sem:end_flush.6» e a) (hP : («go.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («end_flush.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:end_flush.6@end_flush» (e : Env) (a : Occurrence) (h : «sem:end_flush» e a) (hP : («end_flush.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:end_flush.1» e a1 hs1 p1)
     have p3 := hc2 («tri:end_flush.2» e a2 hs2 p2)
     have p4 := hc3 («tri:end_flush.3» e a3 hs3 p3)
     have p5 := hc4 («tri:end_flush.4» e a4 hs4 p4)
     have p6 := hc5 («tri:end_flush.5» e a5 hs5 p5)
     exact «out:end_flush.6@end_flush.6» e a6 hs6 p6

theorem «out:alarm_halt_Flushing_hw_detected_failure.4@alarm_halt_Flushing_hw_detected_failure.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.4» e a) (hP : («go.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Flushing_hw_detected_failure.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Flushing_hw_detected_failure.4@alarm_halt_Flushing_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure» e a) (hP : («alarm_halt_Flushing_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Flushing_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Flushing_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Flushing_hw_detected_failure.3» e a3 hs3 p3)
     exact «out:alarm_halt_Flushing_hw_detected_failure.4@alarm_halt_Flushing_hw_detected_failure.4» e a4 hs4 p4

theorem «out:alarm_halt_Flushing_hw_detected_failure.6@alarm_halt_Flushing_hw_detected_failure.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure.6» e a) (hP : («go.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Flushing_hw_detected_failure.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Flushing_hw_detected_failure.6@alarm_halt_Flushing_hw_detected_failure» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_hw_detected_failure» e a) (hP : («alarm_halt_Flushing_hw_detected_failure.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Flushing_hw_detected_failure.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Flushing_hw_detected_failure.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Flushing_hw_detected_failure.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_Flushing_hw_detected_failure.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_Flushing_hw_detected_failure.5» e a5 hs5 p5)
     exact «out:alarm_halt_Flushing_hw_detected_failure.6@alarm_halt_Flushing_hw_detected_failure.6» e a6 hs6 p6

theorem «out:alarm_halt_Flushing_stop_pumping_completely.4@alarm_halt_Flushing_stop_pumping_completely.4» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.4» e a) (hP : («go.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Flushing_stop_pumping_completely.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Flushing_stop_pumping_completely.4@alarm_halt_Flushing_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely» e a) (hP : («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Flushing_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Flushing_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Flushing_stop_pumping_completely.3» e a3 hs3 p3)
     exact «out:alarm_halt_Flushing_stop_pumping_completely.4@alarm_halt_Flushing_stop_pumping_completely.4» e a4 hs4 p4

theorem «out:alarm_halt_Flushing_stop_pumping_completely.6@alarm_halt_Flushing_stop_pumping_completely.6» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely.6» e a) (hP : («go.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  ⟨a, («alarm_halt_Flushing_stop_pumping_completely.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:alarm_halt_Flushing_stop_pumping_completely.6@alarm_halt_Flushing_stop_pumping_completely» (e : Env) (a : Occurrence) (h : «sem:alarm_halt_Flushing_stop_pumping_completely» e a) (hP : («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:alarm_halt_Flushing_stop_pumping_completely.1» e a1 hs1 p1)
     have p3 := hc2 («tri:alarm_halt_Flushing_stop_pumping_completely.2» e a2 hs2 p2)
     have p4 := hc3 («tri:alarm_halt_Flushing_stop_pumping_completely.3» e a3 hs3 p3)
     have p5 := hc4 («tri:alarm_halt_Flushing_stop_pumping_completely.4» e a4 hs4 p4)
     have p6 := hc5 («tri:alarm_halt_Flushing_stop_pumping_completely.5» e a5 hs5 p5)
     exact «out:alarm_halt_Flushing_stop_pumping_completely.6@alarm_halt_Flushing_stop_pumping_completely.6» e a6 hs6 p6

end

/-! ## Its state machine -/

inductive State | powerOn | WaitForRx | CheckPBR | Crash | RxApproved | Priming | WaitForStart | PumpBasalRate | PumpPatientButtonVTBI | CheckDuration | PumpCCBRate | ButtonDuringSquare | PumpingSuspended | PumpKVORate | PumpNetworkKVORate | Flushing

inductive Trans
  | go
  | rxo
  | pbr0
  | pbrok
  | rxpri
  | prd_end_priming
  | prd_timeout
  | pri
  | sap
  | patient_button
  | vtbi_delivered
  | choose_duration
  | square_request
  | square_refused
  | square_bolus
  | square_delivered
  | pb_square
  | pb_square_delivered
  | alarm_halt_ButtonDuringSquare_hw_detected_failure
  | alarm_halt_ButtonDuringSquare_stop_pumping_completely
  | alarm_halt_PumpCCBRate_hw_detected_failure
  | alarm_halt_PumpCCBRate_stop_pumping_completely
  | alarm_halt_PumpBasalRate_hw_detected_failure
  | alarm_halt_PumpBasalRate_stop_pumping_completely
  | alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
  | alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
  | alarm_kvo_ButtonDuringSquare
  | alarm_kvo_PumpCCBRate
  | alarm_kvo_PumpBasalRate
  | alarm_kvo_PumpPatientButtonVTBI
  | stop_PumpBasalRate
  | stop_PumpPatientButtonVTBI
  | stop_PumpCCBRate
  | stop_ButtonDuringSquare
  | stop_PumpKVORate
  | alarm_halt_WaitForStart_hw_detected_failure
  | alarm_halt_WaitForStart_stop_pumping_completely
  | alarm_halt_Priming_hw_detected_failure
  | alarm_halt_Priming_stop_pumping_completely
  | alarm_halt_PumpKVORate_hw_detected_failure
  | alarm_halt_PumpKVORate_stop_pumping_completely
  | alarm_kvo_WaitForStart
  | alarm_kvo_Priming
  | network_kvo_PumpBasalRate
  | network_kvo_PumpPatientButtonVTBI
  | network_kvo_PumpCCBRate
  | network_kvo_ButtonDuringSquare
  | resume_network_kvo
  | alarm_kvo_PumpNetworkKVORate
  | alarm_halt_PumpNetworkKVORate_hw_detected_failure
  | alarm_halt_PumpNetworkKVORate_stop_pumping_completely
  | stop_PumpNetworkKVORate
  | flush_WaitForStart
  | flush_PumpingSuspended
  | end_flush
  | alarm_halt_Flushing_hw_detected_failure
  | alarm_halt_Flushing_stop_pumping_completely

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .WaitForRx => (M_WaitForRx e)
  | .CheckPBR => (M_CheckPBR e)
  | .Crash => (M_WaitForRx e)
  | .RxApproved => (M_RxApproved e)
  | .Priming => (M_Priming e)
  | .WaitForStart => (M_WaitForStart e)
  | .PumpBasalRate => (M_PumpBasalRate e)
  | .PumpPatientButtonVTBI => (M_PumpPatientButtonVTBI e)
  | .CheckDuration => (M_PumpBasalRate e)
  | .PumpCCBRate => (M_PumpCCBRate e)
  | .ButtonDuringSquare => (M_ButtonDuringSquare e)
  | .PumpingSuspended => (M_WaitForRx e)
  | .PumpKVORate => (M_PumpKVORate e)
  | .PumpNetworkKVORate => (M_PumpKVORate e)
  | .Flushing => (M_Flushing e)

def source : Trans → State
  | .go => .powerOn
  | .rxo => .WaitForRx
  | .pbr0 => .CheckPBR
  | .pbrok => .CheckPBR
  | .rxpri => .RxApproved
  | .prd_end_priming => .Priming
  | .prd_timeout => .Priming
  | .pri => .WaitForStart
  | .sap => .WaitForStart
  | .patient_button => .PumpBasalRate
  | .vtbi_delivered => .PumpPatientButtonVTBI
  | .choose_duration => .PumpBasalRate
  | .square_request => .PumpBasalRate
  | .square_refused => .CheckDuration
  | .square_bolus => .CheckDuration
  | .square_delivered => .PumpCCBRate
  | .pb_square => .PumpCCBRate
  | .pb_square_delivered => .ButtonDuringSquare
  | .alarm_halt_ButtonDuringSquare_hw_detected_failure => .ButtonDuringSquare
  | .alarm_halt_ButtonDuringSquare_stop_pumping_completely => .ButtonDuringSquare
  | .alarm_halt_PumpCCBRate_hw_detected_failure => .PumpCCBRate
  | .alarm_halt_PumpCCBRate_stop_pumping_completely => .PumpCCBRate
  | .alarm_halt_PumpBasalRate_hw_detected_failure => .PumpBasalRate
  | .alarm_halt_PumpBasalRate_stop_pumping_completely => .PumpBasalRate
  | .alarm_halt_PumpPatientButtonVTBI_hw_detected_failure => .PumpPatientButtonVTBI
  | .alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely => .PumpPatientButtonVTBI
  | .alarm_kvo_ButtonDuringSquare => .ButtonDuringSquare
  | .alarm_kvo_PumpCCBRate => .PumpCCBRate
  | .alarm_kvo_PumpBasalRate => .PumpBasalRate
  | .alarm_kvo_PumpPatientButtonVTBI => .PumpPatientButtonVTBI
  | .stop_PumpBasalRate => .PumpBasalRate
  | .stop_PumpPatientButtonVTBI => .PumpPatientButtonVTBI
  | .stop_PumpCCBRate => .PumpCCBRate
  | .stop_ButtonDuringSquare => .ButtonDuringSquare
  | .stop_PumpKVORate => .PumpKVORate
  | .alarm_halt_WaitForStart_hw_detected_failure => .WaitForStart
  | .alarm_halt_WaitForStart_stop_pumping_completely => .WaitForStart
  | .alarm_halt_Priming_hw_detected_failure => .Priming
  | .alarm_halt_Priming_stop_pumping_completely => .Priming
  | .alarm_halt_PumpKVORate_hw_detected_failure => .PumpKVORate
  | .alarm_halt_PumpKVORate_stop_pumping_completely => .PumpKVORate
  | .alarm_kvo_WaitForStart => .WaitForStart
  | .alarm_kvo_Priming => .Priming
  | .network_kvo_PumpBasalRate => .PumpBasalRate
  | .network_kvo_PumpPatientButtonVTBI => .PumpPatientButtonVTBI
  | .network_kvo_PumpCCBRate => .PumpCCBRate
  | .network_kvo_ButtonDuringSquare => .ButtonDuringSquare
  | .resume_network_kvo => .PumpNetworkKVORate
  | .alarm_kvo_PumpNetworkKVORate => .PumpNetworkKVORate
  | .alarm_halt_PumpNetworkKVORate_hw_detected_failure => .PumpNetworkKVORate
  | .alarm_halt_PumpNetworkKVORate_stop_pumping_completely => .PumpNetworkKVORate
  | .stop_PumpNetworkKVORate => .PumpNetworkKVORate
  | .flush_WaitForStart => .WaitForStart
  | .flush_PumpingSuspended => .PumpingSuspended
  | .end_flush => .Flushing
  | .alarm_halt_Flushing_hw_detected_failure => .Flushing
  | .alarm_halt_Flushing_stop_pumping_completely => .Flushing

def target : Trans → State
  | .go => .WaitForRx
  | .rxo => .CheckPBR
  | .pbr0 => .Crash
  | .pbrok => .RxApproved
  | .rxpri => .Priming
  | .prd_end_priming => .WaitForStart
  | .prd_timeout => .WaitForStart
  | .pri => .Priming
  | .sap => .PumpBasalRate
  | .patient_button => .PumpPatientButtonVTBI
  | .vtbi_delivered => .PumpBasalRate
  | .choose_duration => .PumpBasalRate
  | .square_request => .CheckDuration
  | .square_refused => .PumpBasalRate
  | .square_bolus => .PumpCCBRate
  | .square_delivered => .PumpBasalRate
  | .pb_square => .ButtonDuringSquare
  | .pb_square_delivered => .PumpCCBRate
  | .alarm_halt_ButtonDuringSquare_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_ButtonDuringSquare_stop_pumping_completely => .PumpingSuspended
  | .alarm_halt_PumpCCBRate_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_PumpCCBRate_stop_pumping_completely => .PumpingSuspended
  | .alarm_halt_PumpBasalRate_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_PumpBasalRate_stop_pumping_completely => .PumpingSuspended
  | .alarm_halt_PumpPatientButtonVTBI_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely => .PumpingSuspended
  | .alarm_kvo_ButtonDuringSquare => .PumpKVORate
  | .alarm_kvo_PumpCCBRate => .PumpKVORate
  | .alarm_kvo_PumpBasalRate => .PumpKVORate
  | .alarm_kvo_PumpPatientButtonVTBI => .PumpKVORate
  | .stop_PumpBasalRate => .WaitForStart
  | .stop_PumpPatientButtonVTBI => .WaitForStart
  | .stop_PumpCCBRate => .WaitForStart
  | .stop_ButtonDuringSquare => .WaitForStart
  | .stop_PumpKVORate => .PumpingSuspended
  | .alarm_halt_WaitForStart_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_WaitForStart_stop_pumping_completely => .PumpingSuspended
  | .alarm_halt_Priming_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_Priming_stop_pumping_completely => .PumpingSuspended
  | .alarm_halt_PumpKVORate_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_PumpKVORate_stop_pumping_completely => .PumpingSuspended
  | .alarm_kvo_WaitForStart => .PumpingSuspended
  | .alarm_kvo_Priming => .PumpingSuspended
  | .network_kvo_PumpBasalRate => .PumpNetworkKVORate
  | .network_kvo_PumpPatientButtonVTBI => .PumpNetworkKVORate
  | .network_kvo_PumpCCBRate => .PumpNetworkKVORate
  | .network_kvo_ButtonDuringSquare => .PumpNetworkKVORate
  | .resume_network_kvo => .PumpBasalRate
  | .alarm_kvo_PumpNetworkKVORate => .PumpKVORate
  | .alarm_halt_PumpNetworkKVORate_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_PumpNetworkKVORate_stop_pumping_completely => .PumpingSuspended
  | .stop_PumpNetworkKVORate => .WaitForStart
  | .flush_WaitForStart => .Flushing
  | .flush_PumpingSuspended => .Flushing
  | .end_flush => .PumpingSuspended
  | .alarm_halt_Flushing_hw_detected_failure => .PumpingSuspended
  | .alarm_halt_Flushing_stop_pumping_completely => .PumpingSuspended

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .rxo, o => (X_rxo e o)
  | .pbr0, _ => (X_pbr0 e)
  | .pbrok, _ => (X_pbrok e)
  | .rxpri, o => (X_rxpri e o)
  | .prd_end_priming, o => (X_prd_end_priming e o)
  | .prd_timeout, o => (X_prd_timeout e o)
  | .pri, o => (X_pri e o)
  | .sap, o => (X_sap e o)
  | .patient_button, o => (X_patient_button e o)
  | .vtbi_delivered, o => (X_vtbi_delivered e o)
  | .choose_duration, o => (X_choose_duration e o)
  | .square_request, o => (X_square_request e o)
  | .square_refused, _ => (X_square_refused e)
  | .square_bolus, _ => (X_square_bolus e)
  | .square_delivered, o => (X_square_delivered e o)
  | .pb_square, o => (X_pb_square e o)
  | .pb_square_delivered, o => (X_pb_square_delivered e o)
  | .alarm_halt_ButtonDuringSquare_hw_detected_failure, o => (X_alarm_halt_ButtonDuringSquare_hw_detected_failure e o)
  | .alarm_halt_ButtonDuringSquare_stop_pumping_completely, o => (X_alarm_halt_ButtonDuringSquare_stop_pumping_completely e o)
  | .alarm_halt_PumpCCBRate_hw_detected_failure, o => (X_alarm_halt_PumpCCBRate_hw_detected_failure e o)
  | .alarm_halt_PumpCCBRate_stop_pumping_completely, o => (X_alarm_halt_PumpCCBRate_stop_pumping_completely e o)
  | .alarm_halt_PumpBasalRate_hw_detected_failure, o => (X_alarm_halt_PumpBasalRate_hw_detected_failure e o)
  | .alarm_halt_PumpBasalRate_stop_pumping_completely, o => (X_alarm_halt_PumpBasalRate_stop_pumping_completely e o)
  | .alarm_halt_PumpPatientButtonVTBI_hw_detected_failure, o => (X_alarm_halt_PumpPatientButtonVTBI_hw_detected_failure e o)
  | .alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely, o => (X_alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely e o)
  | .alarm_kvo_ButtonDuringSquare, o => (X_alarm_kvo_ButtonDuringSquare e o)
  | .alarm_kvo_PumpCCBRate, o => (X_alarm_kvo_PumpCCBRate e o)
  | .alarm_kvo_PumpBasalRate, o => (X_alarm_kvo_PumpBasalRate e o)
  | .alarm_kvo_PumpPatientButtonVTBI, o => (X_alarm_kvo_PumpPatientButtonVTBI e o)
  | .stop_PumpBasalRate, o => (X_stop_PumpBasalRate e o)
  | .stop_PumpPatientButtonVTBI, o => (X_stop_PumpPatientButtonVTBI e o)
  | .stop_PumpCCBRate, o => (X_stop_PumpCCBRate e o)
  | .stop_ButtonDuringSquare, o => (X_stop_ButtonDuringSquare e o)
  | .stop_PumpKVORate, o => (X_stop_PumpKVORate e o)
  | .alarm_halt_WaitForStart_hw_detected_failure, o => (X_alarm_halt_WaitForStart_hw_detected_failure e o)
  | .alarm_halt_WaitForStart_stop_pumping_completely, o => (X_alarm_halt_WaitForStart_stop_pumping_completely e o)
  | .alarm_halt_Priming_hw_detected_failure, o => (X_alarm_halt_Priming_hw_detected_failure e o)
  | .alarm_halt_Priming_stop_pumping_completely, o => (X_alarm_halt_Priming_stop_pumping_completely e o)
  | .alarm_halt_PumpKVORate_hw_detected_failure, o => (X_alarm_halt_PumpKVORate_hw_detected_failure e o)
  | .alarm_halt_PumpKVORate_stop_pumping_completely, o => (X_alarm_halt_PumpKVORate_stop_pumping_completely e o)
  | .alarm_kvo_WaitForStart, o => (X_alarm_kvo_WaitForStart e o)
  | .alarm_kvo_Priming, o => (X_alarm_kvo_Priming e o)
  | .network_kvo_PumpBasalRate, o => (X_network_kvo_PumpBasalRate e o)
  | .network_kvo_PumpPatientButtonVTBI, o => (X_network_kvo_PumpPatientButtonVTBI e o)
  | .network_kvo_PumpCCBRate, o => (X_network_kvo_PumpCCBRate e o)
  | .network_kvo_ButtonDuringSquare, o => (X_network_kvo_ButtonDuringSquare e o)
  | .resume_network_kvo, o => (X_resume_network_kvo e o)
  | .alarm_kvo_PumpNetworkKVORate, o => (X_alarm_kvo_PumpNetworkKVORate e o)
  | .alarm_halt_PumpNetworkKVORate_hw_detected_failure, o => (X_alarm_halt_PumpNetworkKVORate_hw_detected_failure e o)
  | .alarm_halt_PumpNetworkKVORate_stop_pumping_completely, o => (X_alarm_halt_PumpNetworkKVORate_stop_pumping_completely e o)
  | .stop_PumpNetworkKVORate, o => (X_stop_PumpNetworkKVORate e o)
  | .flush_WaitForStart, o => (X_flush_WaitForStart e o)
  | .flush_PumpingSuspended, o => (X_flush_PumpingSuspended e o)
  | .end_flush, o => (X_end_flush e o)
  | .alarm_halt_Flushing_hw_detected_failure, o => (X_alarm_halt_Flushing_hw_detected_failure e o)
  | .alarm_halt_Flushing_stop_pumping_completely, o => (X_alarm_halt_Flushing_stop_pumping_completely e o)

def complete : State → Prop
  | .powerOn => False
  | .WaitForRx => True
  | .CheckPBR => False
  | .Crash => False
  | .RxApproved => True
  | .Priming => True
  | .WaitForStart => True
  | .PumpBasalRate => True
  | .PumpPatientButtonVTBI => True
  | .CheckDuration => False
  | .PumpCCBRate => True
  | .ButtonDuringSquare => True
  | .PumpingSuspended => True
  | .PumpKVORate => True
  | .PumpNetworkKVORate => True
  | .Flushing => True

def execution : State → Prop
  | .powerOn => True
  | .WaitForRx => False
  | .CheckPBR => True
  | .Crash => False
  | .RxApproved => False
  | .Priming => False
  | .WaitForStart => False
  | .PumpBasalRate => False
  | .PumpPatientButtonVTBI => False
  | .CheckDuration => True
  | .PumpCCBRate => False
  | .ButtonDuringSquare => False
  | .PumpingSuspended => False
  | .PumpKVORate => False
  | .PumpNetworkKVORate => False
  | .Flushing => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, a => ∃ eff : Occurrence, CarryTest (M_powerOn e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:go» e eff
  | .rxo, _, a => ∃ eff : Occurrence, CarryTest («rxo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:rxo» e eff
  | .pbr0, _, a => (M_WaitForRx e) (birth a) → (M_WaitForRx e) (effectiveEnd a)
  | .pbrok, _, a => ∃ eff : Occurrence, CarryTest («pbrok/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pbrok» e eff
  | .rxpri, _, a => ∃ eff : Occurrence, CarryTest («rxpri.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:rxpri» e eff
  | .prd_end_priming, _, a => ∃ eff : Occurrence, CarryTest («prd_end_priming.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:prd_end_priming» e eff
  | .prd_timeout, _, a => ∃ eff : Occurrence, CarryTest («prd_end_priming.2/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:prd_timeout» e eff
  | .pri, _, a => ∃ eff : Occurrence, CarryTest («pri.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pri» e eff
  | .sap, _, a => ∃ eff : Occurrence, CarryTest («sap.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:sap» e eff
  | .patient_button, _, a => ∃ eff : Occurrence, CarryTest («patient_button.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:patient_button» e eff
  | .vtbi_delivered, _, a => ∃ eff : Occurrence, CarryTest («vtbi_delivered.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:vtbi_delivered» e eff
  | .choose_duration, _, a => ∃ eff : Occurrence, CarryTest («choose_duration.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:choose_duration» e eff
  | .square_request, _, a => ∃ eff : Occurrence, CarryTest («square_request.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_request» e eff
  | .square_refused, _, a => ∃ eff : Occurrence, CarryTest («square_refused/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_refused» e eff
  | .square_bolus, _, a => ∃ eff : Occurrence, CarryTest («square_bolus/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_bolus» e eff
  | .square_delivered, _, a => ∃ eff : Occurrence, CarryTest («vtbi_delivered.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:square_delivered» e eff
  | .pb_square, _, a => ∃ eff : Occurrence, CarryTest («pb_square.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pb_square» e eff
  | .pb_square_delivered, _, a => ∃ eff : Occurrence, CarryTest («square_bolus.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pb_square_delivered» e eff
  | .alarm_halt_ButtonDuringSquare_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_ButtonDuringSquare_hw_detected_failure» e eff
  | .alarm_halt_ButtonDuringSquare_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_ButtonDuringSquare_stop_pumping_completely» e eff
  | .alarm_halt_PumpCCBRate_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpCCBRate_hw_detected_failure» e eff
  | .alarm_halt_PumpCCBRate_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpCCBRate_stop_pumping_completely» e eff
  | .alarm_halt_PumpBasalRate_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpBasalRate_hw_detected_failure» e eff
  | .alarm_halt_PumpBasalRate_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpBasalRate_stop_pumping_completely» e eff
  | .alarm_halt_PumpPatientButtonVTBI_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e eff
  | .alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e eff
  | .alarm_kvo_ButtonDuringSquare, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_ButtonDuringSquare.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_ButtonDuringSquare» e eff
  | .alarm_kvo_PumpCCBRate, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_PumpCCBRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_PumpCCBRate» e eff
  | .alarm_kvo_PumpBasalRate, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_PumpBasalRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_PumpBasalRate» e eff
  | .alarm_kvo_PumpPatientButtonVTBI, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_ButtonDuringSquare.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_PumpPatientButtonVTBI» e eff
  | .stop_PumpBasalRate, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpBasalRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_PumpBasalRate» e eff
  | .stop_PumpPatientButtonVTBI, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpPatientButtonVTBI.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_PumpPatientButtonVTBI» e eff
  | .stop_PumpCCBRate, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpCCBRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_PumpCCBRate» e eff
  | .stop_ButtonDuringSquare, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpPatientButtonVTBI.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_ButtonDuringSquare» e eff
  | .stop_PumpKVORate, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpKVORate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_PumpKVORate» e eff
  | .alarm_halt_WaitForStart_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_WaitForStart_hw_detected_failure» e eff
  | .alarm_halt_WaitForStart_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_WaitForStart_stop_pumping_completely» e eff
  | .alarm_halt_Priming_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_Priming_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_Priming_hw_detected_failure» e eff
  | .alarm_halt_Priming_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_Priming_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_Priming_stop_pumping_completely» e eff
  | .alarm_halt_PumpKVORate_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpKVORate_hw_detected_failure» e eff
  | .alarm_halt_PumpKVORate_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpKVORate_stop_pumping_completely» e eff
  | .alarm_kvo_WaitForStart, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_WaitForStart.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_WaitForStart» e eff
  | .alarm_kvo_Priming, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_Priming.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_Priming» e eff
  | .network_kvo_PumpBasalRate, _, a => ∃ eff : Occurrence, CarryTest («network_kvo_PumpBasalRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_kvo_PumpBasalRate» e eff
  | .network_kvo_PumpPatientButtonVTBI, _, a => ∃ eff : Occurrence, CarryTest («network_kvo_PumpPatientButtonVTBI.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_kvo_PumpPatientButtonVTBI» e eff
  | .network_kvo_PumpCCBRate, _, a => ∃ eff : Occurrence, CarryTest («network_kvo_PumpCCBRate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_kvo_PumpCCBRate» e eff
  | .network_kvo_ButtonDuringSquare, _, a => ∃ eff : Occurrence, CarryTest («network_kvo_PumpPatientButtonVTBI.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_kvo_ButtonDuringSquare» e eff
  | .resume_network_kvo, _, a => ∃ eff : Occurrence, CarryTest («resume_network_kvo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:resume_network_kvo» e eff
  | .alarm_kvo_PumpNetworkKVORate, _, a => ∃ eff : Occurrence, CarryTest («alarm_kvo_PumpNetworkKVORate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_kvo_PumpNetworkKVORate» e eff
  | .alarm_halt_PumpNetworkKVORate_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpNetworkKVORate_hw_detected_failure» e eff
  | .alarm_halt_PumpNetworkKVORate_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e eff
  | .stop_PumpNetworkKVORate, _, a => ∃ eff : Occurrence, CarryTest («stop_PumpKVORate.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_PumpNetworkKVORate» e eff
  | .flush_WaitForStart, _, a => ∃ eff : Occurrence, CarryTest («flush_WaitForStart.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:flush_WaitForStart» e eff
  | .flush_PumpingSuspended, _, a => ∃ eff : Occurrence, CarryTest («flush_WaitForStart.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:flush_PumpingSuspended» e eff
  | .end_flush, _, a => ∃ eff : Occurrence, CarryTest («end_flush.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:end_flush» e eff
  | .alarm_halt_Flushing_hw_detected_failure, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_Flushing_hw_detected_failure.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_Flushing_hw_detected_failure» e eff
  | .alarm_halt_Flushing_stop_pumping_completely, _, a => ∃ eff : Occurrence, CarryTest («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:alarm_halt_Flushing_stop_pumping_completely» e eff

/-- Rate_Controller.i's state machine as `PO.Machine` sees it. -/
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

open PCA_2.Rate_Controller.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- go:  powerOn -> WaitForRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.go o t → (M_powerOn e) t := fun t h => h.1
    exact fun hP => he ▸ «tri:go» e eff hs (hc (hpre _ hP))
  · -- rxo:  WaitForRx -> CheckPBR
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.rxo o t → («rxo.1/Q» e) t := fun t h => («rxo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:rxo» e eff hs (hc (hpre _ hP))
  · -- pbr0:  CheckPBR -> Crash
    exact triple_no_effect hp (fun t h => (pbr0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- pbrok:  CheckPBR -> RxApproved
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pbrok o t → («pbrok/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:pbrok» e eff hs (hc (hpre _ hP))
  · -- rxpri:  RxApproved -> Priming
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.rxpri o t → («rxpri.1/Q» e) t := fun t h => («rxpri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:rxpri» e eff hs (hc (hpre _ hP))
  · -- prd_end_priming:  Priming -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.prd_end_priming o t → («prd_end_priming.1/Q» e) t := fun t h => («prd_end_priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:prd_end_priming» e eff hs (hc (hpre _ hP))
  · -- prd_timeout:  Priming -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.prd_timeout o t → («prd_end_priming.2/W» e) t := fun t h => («prd_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:prd_timeout» e eff hs (hc (hpre _ hP))
  · -- pri:  WaitForStart -> Priming
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pri o t → («pri.1/Q» e) t := fun t h => («pri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:pri» e eff hs (hc (hpre _ hP))
  · -- sap:  WaitForStart -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.sap o t → («sap.1/Q» e) t := fun t h => («sap.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:sap» e eff hs (hc (hpre _ hP))
  · -- patient_button:  PumpBasalRate -> PumpPatientButtonVTBI
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.patient_button o t → («patient_button.1/Q» e) t := fun t h => («patient_button.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:patient_button» e eff hs (hc (hpre _ hP))
  · -- vtbi_delivered:  PumpPatientButtonVTBI -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.vtbi_delivered o t → («vtbi_delivered.1/W» e) t := fun t h => («vtbi_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:vtbi_delivered» e eff hs (hc (hpre _ hP))
  · -- choose_duration:  PumpBasalRate -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.choose_duration o t → («choose_duration.1/Q» e) t := fun t h => («choose_duration.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:choose_duration» e eff hs (hc (hpre _ hP))
  · -- square_request:  PumpBasalRate -> CheckDuration
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_request o t → («square_request.1/Q» e) t := fun t h => («square_request.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:square_request» e eff hs (hc (hpre _ hP))
  · -- square_refused:  CheckDuration -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_refused o t → («square_refused/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:square_refused» e eff hs (hc (hpre _ hP))
  · -- square_bolus:  CheckDuration -> PumpCCBRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_bolus o t → («square_bolus/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:square_bolus» e eff hs (hc (hpre _ hP))
  · -- square_delivered:  PumpCCBRate -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.square_delivered o t → («vtbi_delivered.1/W» e) t := fun t h => («square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:square_delivered» e eff hs (hc (hpre _ hP))
  · -- pb_square:  PumpCCBRate -> ButtonDuringSquare
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pb_square o t → («pb_square.1/Q» e) t := fun t h => («pb_square.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:pb_square» e eff hs (hc (hpre _ hP))
  · -- pb_square_delivered:  ButtonDuringSquare -> PumpCCBRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pb_square_delivered o t → («square_bolus.1/Q» e) t := fun t h => («pb_square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:pb_square_delivered» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_ButtonDuringSquare_hw_detected_failure:  ButtonDuringSquare -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure o t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_ButtonDuringSquare_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_ButtonDuringSquare_stop_pumping_completely:  ButtonDuringSquare -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely o t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_ButtonDuringSquare_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpCCBRate_hw_detected_failure:  PumpCCBRate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_hw_detected_failure o t → («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpCCBRate_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpCCBRate_stop_pumping_completely:  PumpCCBRate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_stop_pumping_completely o t → («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpCCBRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpBasalRate_hw_detected_failure:  PumpBasalRate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_hw_detected_failure o t → («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpBasalRate_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpBasalRate_stop_pumping_completely:  PumpBasalRate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_stop_pumping_completely o t → («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpBasalRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpPatientButtonVTBI_hw_detected_failure:  PumpPatientButtonVTBI -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure o t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely:  PumpPatientButtonVTBI -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely o t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_ButtonDuringSquare:  ButtonDuringSquare -> PumpKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_ButtonDuringSquare o t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_PumpCCBRate:  PumpCCBRate -> PumpKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpCCBRate o t → («alarm_kvo_PumpCCBRate.1/Q» e) t := fun t h => («alarm_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_PumpBasalRate:  PumpBasalRate -> PumpKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpBasalRate o t → («alarm_kvo_PumpBasalRate.1/Q» e) t := fun t h => («alarm_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_PumpPatientButtonVTBI:  PumpPatientButtonVTBI -> PumpKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpPatientButtonVTBI o t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))
  · -- stop_PumpBasalRate:  PumpBasalRate -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_PumpBasalRate o t → («stop_PumpBasalRate.1/Q» e) t := fun t h => («stop_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_PumpBasalRate» e eff hs (hc (hpre _ hP))
  · -- stop_PumpPatientButtonVTBI:  PumpPatientButtonVTBI -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_PumpPatientButtonVTBI o t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))
  · -- stop_PumpCCBRate:  PumpCCBRate -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_PumpCCBRate o t → («stop_PumpCCBRate.1/Q» e) t := fun t h => («stop_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_PumpCCBRate» e eff hs (hc (hpre _ hP))
  · -- stop_ButtonDuringSquare:  ButtonDuringSquare -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_ButtonDuringSquare o t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_ButtonDuringSquare» e eff hs (hc (hpre _ hP))
  · -- stop_PumpKVORate:  PumpKVORate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_PumpKVORate o t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_PumpKVORate» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_WaitForStart_hw_detected_failure:  WaitForStart -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_hw_detected_failure o t → («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_WaitForStart_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_WaitForStart_stop_pumping_completely:  WaitForStart -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_stop_pumping_completely o t → («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_WaitForStart_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_Priming_hw_detected_failure:  Priming -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_hw_detected_failure o t → («alarm_halt_Priming_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Priming_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_Priming_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_Priming_stop_pumping_completely:  Priming -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_stop_pumping_completely o t → («alarm_halt_Priming_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Priming_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_Priming_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpKVORate_hw_detected_failure:  PumpKVORate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_hw_detected_failure o t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpKVORate_stop_pumping_completely:  PumpKVORate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_stop_pumping_completely o t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_WaitForStart:  WaitForStart -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_WaitForStart o t → («alarm_kvo_WaitForStart.1/Q» e) t := fun t h => («alarm_kvo_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_WaitForStart» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_Priming:  Priming -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_Priming o t → («alarm_kvo_Priming.1/Q» e) t := fun t h => («alarm_kvo_Priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_Priming» e eff hs (hc (hpre _ hP))
  · -- network_kvo_PumpBasalRate:  PumpBasalRate -> PumpNetworkKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpBasalRate o t → («network_kvo_PumpBasalRate.1/Q» e) t := fun t h => («network_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))
  · -- network_kvo_PumpPatientButtonVTBI:  PumpPatientButtonVTBI -> PumpNetworkKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpPatientButtonVTBI o t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))
  · -- network_kvo_PumpCCBRate:  PumpCCBRate -> PumpNetworkKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpCCBRate o t → («network_kvo_PumpCCBRate.1/Q» e) t := fun t h => («network_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))
  · -- network_kvo_ButtonDuringSquare:  ButtonDuringSquare -> PumpNetworkKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_kvo_ButtonDuringSquare o t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))
  · -- resume_network_kvo:  PumpNetworkKVORate -> PumpBasalRate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.resume_network_kvo o t → («resume_network_kvo.1/Q» e) t := fun t h => («resume_network_kvo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:resume_network_kvo» e eff hs (hc (hpre _ hP))
  · -- alarm_kvo_PumpNetworkKVORate:  PumpNetworkKVORate -> PumpKVORate
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpNetworkKVORate o t → («alarm_kvo_PumpNetworkKVORate.1/Q» e) t := fun t h => («alarm_kvo_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_kvo_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpNetworkKVORate_hw_detected_failure:  PumpNetworkKVORate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure o t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpNetworkKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_PumpNetworkKVORate_stop_pumping_completely:  PumpNetworkKVORate -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely o t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))
  · -- stop_PumpNetworkKVORate:  PumpNetworkKVORate -> WaitForStart
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_PumpNetworkKVORate o t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))
  · -- flush_WaitForStart:  WaitForStart -> Flushing
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.flush_WaitForStart o t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:flush_WaitForStart» e eff hs (hc (hpre _ hP))
  · -- flush_PumpingSuspended:  PumpingSuspended -> Flushing
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.flush_PumpingSuspended o t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_PumpingSuspended.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:flush_PumpingSuspended» e eff hs (hc (hpre _ hP))
  · -- end_flush:  Flushing -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.end_flush o t → («end_flush.1/Q» e) t := fun t h => («end_flush.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:end_flush» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_Flushing_hw_detected_failure:  Flushing -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_hw_detected_failure o t → («alarm_halt_Flushing_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Flushing_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_Flushing_hw_detected_failure» e eff hs (hc (hpre _ hP))
  · -- alarm_halt_Flushing_stop_pumping_completely:  Flushing -> PumpingSuspended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_stop_pumping_completely o t → («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Flushing_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:alarm_halt_Flushing_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Rate_Controller.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · exact hs.elim
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hs.elim
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («CheckPBR/serban» e) t := (CheckPBR_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.pbr0, rfl, fun _ => h⟩
      · exact ⟨.pbrok, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · have h : («CheckDuration/serban» e) t := (CheckDuration_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.square_refused, rfl, fun _ => h⟩
      · exact ⟨.square_bolus, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- **Rate_Controller.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem PCA_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open PCA_2.Rate_Controller.i in
/-- Whenever `go` is taken, its send `go.2` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:go.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.go) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.go (r.stateOcc i) t → (M_powerOn e) t := fun t h => h.1
  exact «out:go.2@go» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `go` is taken, its send `go.4` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:go.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.go) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.go (r.stateOcc i) t → (M_powerOn e) t := fun t h => h.1
  exact «out:go.4@go» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `rxpri` is taken, its send `rxpri.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:rxpri.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.rxpri) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.rxpri (r.stateOcc i) t → («rxpri.1/Q» e) t := fun t h => («rxpri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:rxpri.4@rxpri» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `rxpri` is taken, its send `rxpri.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:rxpri.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.rxpri) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.rxpri (r.stateOcc i) t → («rxpri.1/Q» e) t := fun t h => («rxpri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:rxpri.6@rxpri» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `prd_end_priming` is taken, its send `prd_end_priming.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:prd_end_priming.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.prd_end_priming) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.prd_end_priming (r.stateOcc i) t → («prd_end_priming.1/Q» e) t := fun t h => («prd_end_priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:prd_end_priming.4@prd_end_priming» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `prd_end_priming` is taken, its send `prd_end_priming.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:prd_end_priming.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.prd_end_priming) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.prd_end_priming (r.stateOcc i) t → («prd_end_priming.1/Q» e) t := fun t h => («prd_end_priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:prd_end_priming.6@prd_end_priming» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `prd_timeout` is taken, its send `prd_timeout.3` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:prd_timeout.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.prd_timeout) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.prd_timeout (r.stateOcc i) t → («prd_end_priming.2/W» e) t := fun t h => («prd_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:prd_timeout.3@prd_timeout» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `prd_timeout` is taken, its send `prd_timeout.5` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:prd_timeout.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.prd_timeout) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.prd_timeout (r.stateOcc i) t → («prd_end_priming.2/W» e) t := fun t h => («prd_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:prd_timeout.5@prd_timeout» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pri` is taken, its send `pri.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:pri.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pri) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pri (r.stateOcc i) t → («pri.1/Q» e) t := fun t h => («pri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pri.4@pri» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pri` is taken, its send `pri.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:pri.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pri) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pri (r.stateOcc i) t → («pri.1/Q» e) t := fun t h => («pri.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pri.6@pri» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `sap` is taken, its send `sap.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:sap.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sap) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.sap (r.stateOcc i) t → («sap.1/Q» e) t := fun t h => («sap.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:sap.4@sap» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `sap` is taken, its send `sap.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:sap.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sap) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.sap (r.stateOcc i) t → («sap.1/Q» e) t := fun t h => («sap.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:sap.6@sap» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `patient_button` is taken, its send `patient_button.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:patient_button.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.patient_button) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.patient_button (r.stateOcc i) t → («patient_button.1/Q» e) t := fun t h => («patient_button.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:patient_button.4@patient_button» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `patient_button` is taken, its send `patient_button.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:patient_button.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.patient_button) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.patient_button (r.stateOcc i) t → («patient_button.1/Q» e) t := fun t h => («patient_button.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:patient_button.6@patient_button» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `vtbi_delivered` is taken, its send `vtbi_delivered.3` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:vtbi_delivered.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.vtbi_delivered) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.vtbi_delivered (r.stateOcc i) t → («vtbi_delivered.1/W» e) t := fun t h => («vtbi_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:vtbi_delivered.3@vtbi_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `vtbi_delivered` is taken, its send `vtbi_delivered.5` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:vtbi_delivered.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.vtbi_delivered) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.vtbi_delivered (r.stateOcc i) t → («vtbi_delivered.1/W» e) t := fun t h => («vtbi_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:vtbi_delivered.5@vtbi_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `square_refused` is taken, its send `square_refused.1` via `bolus_refused` is performed, with `bolus_refused`'s guaranty true when it starts. -/
theorem «sends:square_refused.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_refused) :
    ∃ snd : Occurrence, Occurs e.bolus_refused (effectiveEnd snd) ∧ («bolus_refused/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_refused (r.stateOcc i) t → («square_refused/P» e) t := fun t h => h
  exact «out:square_refused.1@square_refused» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `square_bolus` is taken, its send `square_bolus.5` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:square_bolus.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_bolus) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_bolus (r.stateOcc i) t → («square_bolus/P» e) t := fun t h => h
  exact «out:square_bolus.5@square_bolus» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `square_bolus` is taken, its send `square_bolus.7` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:square_bolus.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_bolus) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_bolus (r.stateOcc i) t → («square_bolus/P» e) t := fun t h => h
  exact «out:square_bolus.7@square_bolus» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `square_delivered` is taken, its send `square_delivered.3` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:square_delivered.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_delivered) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_delivered (r.stateOcc i) t → («vtbi_delivered.1/W» e) t := fun t h => («square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:square_delivered.3@square_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `square_delivered` is taken, its send `square_delivered.5` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:square_delivered.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.square_delivered) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.square_delivered (r.stateOcc i) t → («vtbi_delivered.1/W» e) t := fun t h => («square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:square_delivered.5@square_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pb_square` is taken, its send `pb_square.5` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:pb_square.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pb_square) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pb_square (r.stateOcc i) t → («pb_square.1/Q» e) t := fun t h => («pb_square.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pb_square.5@pb_square» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pb_square` is taken, its send `pb_square.7` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:pb_square.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pb_square) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pb_square (r.stateOcc i) t → («pb_square.1/Q» e) t := fun t h => («pb_square.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pb_square.7@pb_square» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pb_square_delivered` is taken, its send `pb_square_delivered.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:pb_square_delivered.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pb_square_delivered) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pb_square_delivered (r.stateOcc i) t → («square_bolus.1/Q» e) t := fun t h => («pb_square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pb_square_delivered.4@pb_square_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `pb_square_delivered` is taken, its send `pb_square_delivered.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:pb_square_delivered.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pb_square_delivered) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pb_square_delivered (r.stateOcc i) t → («square_bolus.1/Q» e) t := fun t h => («pb_square_delivered.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pb_square_delivered.6@pb_square_delivered» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_ButtonDuringSquare_hw_detected_failure` is taken, its send `alarm_halt_ButtonDuringSquare_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.4@alarm_halt_ButtonDuringSquare_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_ButtonDuringSquare_hw_detected_failure` is taken, its send `alarm_halt_ButtonDuringSquare_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_ButtonDuringSquare_hw_detected_failure.6@alarm_halt_ButtonDuringSquare_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_ButtonDuringSquare_stop_pumping_completely` is taken, its send `alarm_halt_ButtonDuringSquare_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4@alarm_halt_ButtonDuringSquare_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_ButtonDuringSquare_stop_pumping_completely` is taken, its send `alarm_halt_ButtonDuringSquare_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6@alarm_halt_ButtonDuringSquare_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpCCBRate_hw_detected_failure` is taken, its send `alarm_halt_PumpCCBRate_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpCCBRate_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpCCBRate_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpCCBRate_hw_detected_failure.4@alarm_halt_PumpCCBRate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpCCBRate_hw_detected_failure` is taken, its send `alarm_halt_PumpCCBRate_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpCCBRate_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpCCBRate_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpCCBRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpCCBRate_hw_detected_failure.6@alarm_halt_PumpCCBRate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpCCBRate_stop_pumping_completely` is taken, its send `alarm_halt_PumpCCBRate_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpCCBRate_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpCCBRate_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpCCBRate_stop_pumping_completely.4@alarm_halt_PumpCCBRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpCCBRate_stop_pumping_completely` is taken, its send `alarm_halt_PumpCCBRate_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpCCBRate_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpCCBRate_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpCCBRate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpCCBRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpCCBRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpCCBRate_stop_pumping_completely.6@alarm_halt_PumpCCBRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpBasalRate_hw_detected_failure` is taken, its send `alarm_halt_PumpBasalRate_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpBasalRate_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpBasalRate_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpBasalRate_hw_detected_failure.4@alarm_halt_PumpBasalRate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpBasalRate_hw_detected_failure` is taken, its send `alarm_halt_PumpBasalRate_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpBasalRate_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpBasalRate_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpBasalRate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpBasalRate_hw_detected_failure.6@alarm_halt_PumpBasalRate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpBasalRate_stop_pumping_completely` is taken, its send `alarm_halt_PumpBasalRate_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpBasalRate_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpBasalRate_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpBasalRate_stop_pumping_completely.4@alarm_halt_PumpBasalRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpBasalRate_stop_pumping_completely` is taken, its send `alarm_halt_PumpBasalRate_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpBasalRate_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpBasalRate_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpBasalRate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpBasalRate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpBasalRate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpBasalRate_stop_pumping_completely.6@alarm_halt_PumpBasalRate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure` is taken, its send `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure` is taken, its send `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6@alarm_halt_PumpPatientButtonVTBI_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely` is taken, its send `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely` is taken, its send `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_ButtonDuringSquare_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6@alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_ButtonDuringSquare` is taken, its send `alarm_kvo_ButtonDuringSquare.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_ButtonDuringSquare.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_ButtonDuringSquare) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_ButtonDuringSquare (r.stateOcc i) t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_ButtonDuringSquare.4@alarm_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_ButtonDuringSquare` is taken, its send `alarm_kvo_ButtonDuringSquare.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_ButtonDuringSquare.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_ButtonDuringSquare) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_ButtonDuringSquare (r.stateOcc i) t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_ButtonDuringSquare.6@alarm_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpCCBRate` is taken, its send `alarm_kvo_PumpCCBRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpCCBRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpCCBRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpCCBRate (r.stateOcc i) t → («alarm_kvo_PumpCCBRate.1/Q» e) t := fun t h => («alarm_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpCCBRate.4@alarm_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpCCBRate` is taken, its send `alarm_kvo_PumpCCBRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpCCBRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpCCBRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpCCBRate (r.stateOcc i) t → («alarm_kvo_PumpCCBRate.1/Q» e) t := fun t h => («alarm_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpCCBRate.6@alarm_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpBasalRate` is taken, its send `alarm_kvo_PumpBasalRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpBasalRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpBasalRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpBasalRate (r.stateOcc i) t → («alarm_kvo_PumpBasalRate.1/Q» e) t := fun t h => («alarm_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpBasalRate.4@alarm_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpBasalRate` is taken, its send `alarm_kvo_PumpBasalRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpBasalRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpBasalRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpBasalRate (r.stateOcc i) t → («alarm_kvo_PumpBasalRate.1/Q» e) t := fun t h => («alarm_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpBasalRate.6@alarm_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpPatientButtonVTBI` is taken, its send `alarm_kvo_PumpPatientButtonVTBI.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpPatientButtonVTBI.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpPatientButtonVTBI (r.stateOcc i) t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpPatientButtonVTBI.4@alarm_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpPatientButtonVTBI` is taken, its send `alarm_kvo_PumpPatientButtonVTBI.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpPatientButtonVTBI.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpPatientButtonVTBI (r.stateOcc i) t → («alarm_kvo_ButtonDuringSquare.1/Q» e) t := fun t h => («alarm_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpPatientButtonVTBI.6@alarm_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpBasalRate` is taken, its send `stop_PumpBasalRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpBasalRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpBasalRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpBasalRate (r.stateOcc i) t → («stop_PumpBasalRate.1/Q» e) t := fun t h => («stop_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpBasalRate.4@stop_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpBasalRate` is taken, its send `stop_PumpBasalRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpBasalRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpBasalRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpBasalRate (r.stateOcc i) t → («stop_PumpBasalRate.1/Q» e) t := fun t h => («stop_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpBasalRate.6@stop_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpPatientButtonVTBI` is taken, its send `stop_PumpPatientButtonVTBI.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpPatientButtonVTBI.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpPatientButtonVTBI (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpPatientButtonVTBI.4@stop_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpPatientButtonVTBI` is taken, its send `stop_PumpPatientButtonVTBI.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpPatientButtonVTBI.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpPatientButtonVTBI (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpPatientButtonVTBI.6@stop_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpCCBRate` is taken, its send `stop_PumpCCBRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpCCBRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpCCBRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpCCBRate (r.stateOcc i) t → («stop_PumpCCBRate.1/Q» e) t := fun t h => («stop_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpCCBRate.4@stop_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpCCBRate` is taken, its send `stop_PumpCCBRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpCCBRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpCCBRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpCCBRate (r.stateOcc i) t → («stop_PumpCCBRate.1/Q» e) t := fun t h => («stop_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpCCBRate.6@stop_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_ButtonDuringSquare` is taken, its send `stop_ButtonDuringSquare.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_ButtonDuringSquare.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_ButtonDuringSquare) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_ButtonDuringSquare (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_ButtonDuringSquare.4@stop_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_ButtonDuringSquare` is taken, its send `stop_ButtonDuringSquare.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_ButtonDuringSquare.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_ButtonDuringSquare) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_ButtonDuringSquare (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_ButtonDuringSquare.6@stop_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpKVORate` is taken, its send `stop_PumpKVORate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpKVORate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpKVORate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpKVORate.4@stop_PumpKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpKVORate` is taken, its send `stop_PumpKVORate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpKVORate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpKVORate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpKVORate.6@stop_PumpKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_WaitForStart_hw_detected_failure` is taken, its send `alarm_halt_WaitForStart_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_WaitForStart_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_WaitForStart_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_hw_detected_failure (r.stateOcc i) t → («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_WaitForStart_hw_detected_failure.4@alarm_halt_WaitForStart_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_WaitForStart_hw_detected_failure` is taken, its send `alarm_halt_WaitForStart_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_WaitForStart_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_WaitForStart_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_hw_detected_failure (r.stateOcc i) t → («alarm_halt_WaitForStart_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_WaitForStart_hw_detected_failure.6@alarm_halt_WaitForStart_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_WaitForStart_stop_pumping_completely` is taken, its send `alarm_halt_WaitForStart_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_WaitForStart_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_WaitForStart_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_WaitForStart_stop_pumping_completely.4@alarm_halt_WaitForStart_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_WaitForStart_stop_pumping_completely` is taken, its send `alarm_halt_WaitForStart_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_WaitForStart_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_WaitForStart_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_WaitForStart_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_WaitForStart_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_WaitForStart_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_WaitForStart_stop_pumping_completely.6@alarm_halt_WaitForStart_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Priming_hw_detected_failure` is taken, its send `alarm_halt_Priming_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Priming_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Priming_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_hw_detected_failure (r.stateOcc i) t → («alarm_halt_Priming_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Priming_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Priming_hw_detected_failure.4@alarm_halt_Priming_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Priming_hw_detected_failure` is taken, its send `alarm_halt_Priming_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Priming_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Priming_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_hw_detected_failure (r.stateOcc i) t → («alarm_halt_Priming_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Priming_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Priming_hw_detected_failure.6@alarm_halt_Priming_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Priming_stop_pumping_completely` is taken, its send `alarm_halt_Priming_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Priming_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Priming_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_Priming_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Priming_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Priming_stop_pumping_completely.4@alarm_halt_Priming_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Priming_stop_pumping_completely` is taken, its send `alarm_halt_Priming_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Priming_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Priming_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Priming_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_Priming_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Priming_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Priming_stop_pumping_completely.6@alarm_halt_Priming_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpKVORate_hw_detected_failure` is taken, its send `alarm_halt_PumpKVORate_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpKVORate_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpKVORate_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpKVORate_hw_detected_failure.4@alarm_halt_PumpKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpKVORate_hw_detected_failure` is taken, its send `alarm_halt_PumpKVORate_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpKVORate_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpKVORate_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpKVORate_hw_detected_failure.6@alarm_halt_PumpKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpKVORate_stop_pumping_completely` is taken, its send `alarm_halt_PumpKVORate_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpKVORate_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpKVORate_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpKVORate_stop_pumping_completely.4@alarm_halt_PumpKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpKVORate_stop_pumping_completely` is taken, its send `alarm_halt_PumpKVORate_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpKVORate_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpKVORate_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpKVORate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpKVORate_stop_pumping_completely.6@alarm_halt_PumpKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_WaitForStart` is taken, its send `alarm_kvo_WaitForStart.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_WaitForStart.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_WaitForStart) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_WaitForStart (r.stateOcc i) t → («alarm_kvo_WaitForStart.1/Q» e) t := fun t h => («alarm_kvo_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_WaitForStart.4@alarm_kvo_WaitForStart» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_WaitForStart` is taken, its send `alarm_kvo_WaitForStart.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_WaitForStart.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_WaitForStart) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_WaitForStart (r.stateOcc i) t → («alarm_kvo_WaitForStart.1/Q» e) t := fun t h => («alarm_kvo_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_WaitForStart.6@alarm_kvo_WaitForStart» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_Priming` is taken, its send `alarm_kvo_Priming.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_Priming.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_Priming) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_Priming (r.stateOcc i) t → («alarm_kvo_Priming.1/Q» e) t := fun t h => («alarm_kvo_Priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_Priming.4@alarm_kvo_Priming» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_Priming` is taken, its send `alarm_kvo_Priming.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_Priming.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_Priming) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_Priming (r.stateOcc i) t → («alarm_kvo_Priming.1/Q» e) t := fun t h => («alarm_kvo_Priming.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_Priming.6@alarm_kvo_Priming» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpBasalRate` is taken, its send `network_kvo_PumpBasalRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpBasalRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpBasalRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpBasalRate (r.stateOcc i) t → («network_kvo_PumpBasalRate.1/Q» e) t := fun t h => («network_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpBasalRate.4@network_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpBasalRate` is taken, its send `network_kvo_PumpBasalRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpBasalRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpBasalRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpBasalRate (r.stateOcc i) t → («network_kvo_PumpBasalRate.1/Q» e) t := fun t h => («network_kvo_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpBasalRate.6@network_kvo_PumpBasalRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpPatientButtonVTBI` is taken, its send `network_kvo_PumpPatientButtonVTBI.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpPatientButtonVTBI.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpPatientButtonVTBI (r.stateOcc i) t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpPatientButtonVTBI.4@network_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpPatientButtonVTBI` is taken, its send `network_kvo_PumpPatientButtonVTBI.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpPatientButtonVTBI.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpPatientButtonVTBI (r.stateOcc i) t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpPatientButtonVTBI.6@network_kvo_PumpPatientButtonVTBI» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpCCBRate` is taken, its send `network_kvo_PumpCCBRate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpCCBRate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpCCBRate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpCCBRate (r.stateOcc i) t → («network_kvo_PumpCCBRate.1/Q» e) t := fun t h => («network_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpCCBRate.4@network_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_PumpCCBRate` is taken, its send `network_kvo_PumpCCBRate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_PumpCCBRate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_PumpCCBRate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_PumpCCBRate (r.stateOcc i) t → («network_kvo_PumpCCBRate.1/Q» e) t := fun t h => («network_kvo_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_PumpCCBRate.6@network_kvo_PumpCCBRate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_ButtonDuringSquare` is taken, its send `network_kvo_ButtonDuringSquare.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_ButtonDuringSquare.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_ButtonDuringSquare) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_ButtonDuringSquare (r.stateOcc i) t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_ButtonDuringSquare.4@network_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `network_kvo_ButtonDuringSquare` is taken, its send `network_kvo_ButtonDuringSquare.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:network_kvo_ButtonDuringSquare.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.network_kvo_ButtonDuringSquare) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.network_kvo_ButtonDuringSquare (r.stateOcc i) t → («network_kvo_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («network_kvo_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:network_kvo_ButtonDuringSquare.6@network_kvo_ButtonDuringSquare» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `resume_network_kvo` is taken, its send `resume_network_kvo.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:resume_network_kvo.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.resume_network_kvo) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.resume_network_kvo (r.stateOcc i) t → («resume_network_kvo.1/Q» e) t := fun t h => («resume_network_kvo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:resume_network_kvo.4@resume_network_kvo» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `resume_network_kvo` is taken, its send `resume_network_kvo.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:resume_network_kvo.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.resume_network_kvo) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.resume_network_kvo (r.stateOcc i) t → («resume_network_kvo.1/Q» e) t := fun t h => («resume_network_kvo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:resume_network_kvo.6@resume_network_kvo» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpNetworkKVORate` is taken, its send `alarm_kvo_PumpNetworkKVORate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpNetworkKVORate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpNetworkKVORate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpNetworkKVORate (r.stateOcc i) t → («alarm_kvo_PumpNetworkKVORate.1/Q» e) t := fun t h => («alarm_kvo_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpNetworkKVORate.4@alarm_kvo_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_kvo_PumpNetworkKVORate` is taken, its send `alarm_kvo_PumpNetworkKVORate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_kvo_PumpNetworkKVORate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_kvo_PumpNetworkKVORate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_kvo_PumpNetworkKVORate (r.stateOcc i) t → («alarm_kvo_PumpNetworkKVORate.1/Q» e) t := fun t h => («alarm_kvo_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_kvo_PumpNetworkKVORate.6@alarm_kvo_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpNetworkKVORate_hw_detected_failure` is taken, its send `alarm_halt_PumpNetworkKVORate_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4@alarm_halt_PumpNetworkKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpNetworkKVORate_hw_detected_failure` is taken, its send `alarm_halt_PumpNetworkKVORate_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure (r.stateOcc i) t → («alarm_halt_PumpKVORate_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6@alarm_halt_PumpNetworkKVORate_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpNetworkKVORate_stop_pumping_completely` is taken, its send `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4@alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_PumpNetworkKVORate_stop_pumping_completely` is taken, its send `alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_PumpKVORate_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6@alarm_halt_PumpNetworkKVORate_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpNetworkKVORate` is taken, its send `stop_PumpNetworkKVORate.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpNetworkKVORate.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpNetworkKVORate) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpNetworkKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpNetworkKVORate.4@stop_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `stop_PumpNetworkKVORate` is taken, its send `stop_PumpNetworkKVORate.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:stop_PumpNetworkKVORate.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpNetworkKVORate) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpNetworkKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_PumpNetworkKVORate.6@stop_PumpNetworkKVORate» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `flush_WaitForStart` is taken, its send `flush_WaitForStart.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:flush_WaitForStart.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_WaitForStart) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_WaitForStart (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:flush_WaitForStart.4@flush_WaitForStart» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `flush_WaitForStart` is taken, its send `flush_WaitForStart.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:flush_WaitForStart.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_WaitForStart) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_WaitForStart (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:flush_WaitForStart.6@flush_WaitForStart» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `flush_PumpingSuspended` is taken, its send `flush_PumpingSuspended.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:flush_PumpingSuspended.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_PumpingSuspended) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_PumpingSuspended (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_PumpingSuspended.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:flush_PumpingSuspended.4@flush_PumpingSuspended» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `flush_PumpingSuspended` is taken, its send `flush_PumpingSuspended.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:flush_PumpingSuspended.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_PumpingSuspended) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_PumpingSuspended (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_PumpingSuspended.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:flush_PumpingSuspended.6@flush_PumpingSuspended» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `end_flush` is taken, its send `end_flush.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:end_flush.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.end_flush) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.end_flush (r.stateOcc i) t → («end_flush.1/Q» e) t := fun t h => («end_flush.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:end_flush.4@end_flush» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `end_flush` is taken, its send `end_flush.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:end_flush.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.end_flush) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.end_flush (r.stateOcc i) t → («end_flush.1/Q» e) t := fun t h => («end_flush.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:end_flush.6@end_flush» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Flushing_hw_detected_failure` is taken, its send `alarm_halt_Flushing_hw_detected_failure.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Flushing_hw_detected_failure.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_hw_detected_failure) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_hw_detected_failure (r.stateOcc i) t → («alarm_halt_Flushing_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Flushing_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Flushing_hw_detected_failure.4@alarm_halt_Flushing_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Flushing_hw_detected_failure` is taken, its send `alarm_halt_Flushing_hw_detected_failure.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Flushing_hw_detected_failure.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_hw_detected_failure) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_hw_detected_failure (r.stateOcc i) t → («alarm_halt_Flushing_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Flushing_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Flushing_hw_detected_failure.6@alarm_halt_Flushing_hw_detected_failure» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Flushing_stop_pumping_completely` is taken, its send `alarm_halt_Flushing_stop_pumping_completely.4` via `infusion_flow_rate` is performed, with `infusion_flow_rate`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Flushing_stop_pumping_completely.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, («infusion_flow_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Flushing_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Flushing_stop_pumping_completely.4@alarm_halt_Flushing_stop_pumping_completely» e eff hs (hc (hpre _ hP))

open PCA_2.Rate_Controller.i in
/-- Whenever `alarm_halt_Flushing_stop_pumping_completely` is taken, its send `alarm_halt_Flushing_stop_pumping_completely.6` via `Pumping_Mode` is performed, with `Pumping_Mode`'s guaranties and value true when it starts. -/
theorem «sends:alarm_halt_Flushing_stop_pumping_completely.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, («Pumping_Mode/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Flushing_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:alarm_halt_Flushing_stop_pumping_completely.6@alarm_halt_Flushing_stop_pumping_completely» e eff hs (hc (hpre _ hP))

end PCA
