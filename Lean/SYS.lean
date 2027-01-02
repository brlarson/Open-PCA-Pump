import PO
import SYS_0
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

/-!
# SYS:  its components with subcomponents are correct

Written by the SFS Proof Assistant's `Composite.py` from `SYS_0.po`, its obligations proved in
`SYS_0.lean`:  regenerate it, rather than edit it, when they change.

Each component with a connection obligation (9, 88 connections) is correct, as
`PO.Composite` says (VCgen's compositional VCs):  at every instant, what each connection's source
end asserts -- a subcomponent's guaranty, with its assumptions, or a value sent -- its target end
may rely on -- the connected subcomponent's assumption, or the value expected.  For each:

- `Env`:  its obligations' features, and their assumptions (every instant's);
- `Conn`, `Val`, `source`, `target`:  its connections, the value each carries, and its ends'
  assertions, the terms of its obligations' theorems;
- `vcs`:  its VCs, its obligations;  `<Component>_<impl>_correct`, by `PO.composite_correct`.

Components whose every connection's VC is trivially true (its target end asserts nothing), and so
correct with no obligation:  `Communications.i`, `Network_Controller.i`, `Firewall.i`, `PCB.clock`,
`Security_Process.i`, `Security_Threads.i`, `Storage_Process.i`, `iPCA_Network_Controller.i`,
`Control_Panel.i`, `PCB_iPCA.i`, `iPCA_Operation.i`, `Security_Process_iPCA.i`.
-/

/-! ## Generic_Medical_Function.i -/

namespace SYS.Generic_Medical_Function_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Generic_Medical_Function.i's features, as its obligations bind them. -/
structure Env where
  DRUG_LIBRARY : KerML.Root.Element
  iPCA_Assertions : Occurrence

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `communication_subsystem.maintenance_processor.from_maintenance.load_drug_library to operation_subsystem.from_maintenance.load_drug_library` -/
  | mo_t_c_3_value

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .mo_t_c_3_value => Set Item

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .mo_t_c_3_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .mo_t_c_3_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)

/-- `Generic_Medical_Function.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Generic_Medical_Function.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | mo_t_c_3_value =>
      exact SYS_0.Generic_Medical_Function.i.mo_t_c_3_value v e.DRUG_LIBRARY e.iPCA_Assertions t h

/-- **`Generic_Medical_Function.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Generic_Medical_Function_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Generic_Medical_Function_i

/-! ## Safety.i -/

namespace SYS.Safety_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Safety.i's features, as its obligations bind them. -/
structure Env where
  POST_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  TM_FAIL : KerML.Root.Element

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `error_detect.illuminate to led.illuminate` -/
  | i

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .i => Unit

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .i, _ => fun condNow =>
    (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.TM_FAIL t) trueItem))))))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .i, _ => fun condNow =>
    ∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem)))))

/-- `Safety.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Safety.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | i =>
      exact SYS_0.Safety.i.i e.POST_FAIL e.iPCA_Assertions e.RAM_FAIL e.ROM_FAIL e.CPU_FAIL e.TM_FAIL t
        h

/-- **`Safety.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Safety_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Safety_i

/-! ## Open_PCA_Context.i -/

namespace SYS.Open_PCA_Context_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Open_PCA_Context.i's features, as its obligations bind them. -/
structure Env where
  INFUSION_RATE : KerML.Root.Element
  iPCA_Assertions : Occurrence

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `pca_pump.func.sensors_actuators.act.drug_outlet to patient.infused_drug` -/
  | infusion_set_1_value
  /-- `pca_pump.board.tube_connector.drug_outlet to patient.infused_drug` -/
  | infusion_set_2_value

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .infusion_set_1_value => ℝ
  | .infusion_set_2_value => ℝ

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .infusion_set_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
  | .infusion_set_2_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .infusion_set_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
  | .infusion_set_2_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))

/-- `Open_PCA_Context.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Open_PCA_Context.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | infusion_set_1_value =>
      exact SYS_0.Open_PCA_Context.i.infusion_set_1_value v e.INFUSION_RATE e.iPCA_Assertions t h
    | infusion_set_2_value =>
      exact SYS_0.Open_PCA_Context.i.infusion_set_2_value v e.INFUSION_RATE e.iPCA_Assertions t h

/-- **`Open_PCA_Context.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Open_PCA_Context_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Open_PCA_Context_i

/-! ## PCA_Function.i -/

namespace SYS.PCA_Function_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- PCA_Function.i's features, as its obligations bind them, and their assumptions (every obligation's `A`), which hold at every instant. -/
structure Env where
  itm : KerML.Root.Element
  value : KerML.Root.Element
  code : KerML.Root.Element
  cryp_o_sec : Occurrence
  DRUG_CODE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  PATIENT_PRESCRIPTION : KerML.Root.Element
  DRUG_LIBRARY : KerML.Root.Element
  PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop
  patient_button_request : Occurrence
  PATIENT_BUTTON_REQUEST : KerML.Root.Element
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  last_patient_bolus : KerML.Root.Element
  patient_bolus_checker : Occurrence
  LAST_PATIENT_BOLUS : KerML.Root.Element
  minimum_time_between_bolus : Occurrence
  bolus_allowed : KerML.Root.Element
  vtbi : Occurrence
  PRESCRIBED_VTBI : KerML.Root.Element
  max_drug_per_hour : Occurrence
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  drug_in_last_hour : Occurrence
  DRUG_IN_LAST_HOUR : KerML.Root.Element
  at_max_drug_per_hour : Occurrence
  begin_infusion : Occurrence
  patient_request_not_too_soon : Occurrence
  la : KerML.Root.Element
  rate_controller : Occurrence
  LAST_ACTION_A : KerML.Root.Element
  square_duration : KerML.Root.Element
  SQUARE_BOLUS_DURATION : KerML.Root.Element
  RxOKAY : KerML.Root.Element
  Samples_Per_Hour : KerML.Root.Element
  iPCA_Properties : Occurrence
  Period : ℝ
  INFUSION_RATE : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  patient_bolus_rate : Occurrence
  SQUARE_BOLUS_RATE : KerML.Root.Element
  square_bolus_rate : Occurrence
  BASAL_RATE : KerML.Root.Element
  basal_rate : Occurrence
  Prime_Rate : KerML.Root.Element
  Max_Rate : KerML.Root.Element
  Maximum_Bolus_Duration : KerML.Root.Element
  KVO_Rate : KerML.Root.Element
  bolus_refused : Occurrence
  patient_request_too_soon : Occurrence
  prescription : Occurrence
  CLINICIAN_APPROVED_SOFT_LIMIT : KerML.Root.Element
  begin_priming : Occurrence
  check_prescription : Occurrence
  display_message : Occurrence
  empty_reservoir : Occurrence
  low_reservoir : Occurrence
  prescription_okay : Occurrence
  PRIME_FAIL : KerML.Root.Element
  NEW_EVENT_RECORD : KerML.Root.Element
  log_event : Occurrence
  LONG_PAUSE : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element
  get_drug_record : Occurrence
  load_drug_library : Occurrence
  dl : KerML.Root.Element
  drug_library : Occurrence
  records : KerML.Root.Element
  Drug_Library_Size : KerML.Root.Element
  DRUG_NOT_IN_LIBRARY : KerML.Root.Element
  dc : KerML.Root.Element
  k : KerML.Root.Element
  confirm_soft_limit_exception : Occurrence
  drug_not_in_library : Occurrence
  reject_soft_limit_exception : Occurrence
  the_drug_record : Occurrence
  myRx : KerML.Root.Element
  vtbi_feature : KerML.Root.Element
  prescription_checker : Occurrence
  myDrugRecord : KerML.Root.Element
  vtbi_lower_hard : KerML.Root.Element
  vtbi_upper_hard : KerML.Root.Element
  basal_flow_rate : KerML.Root.Element
  basal_rate_lower_hard : KerML.Root.Element
  basal_rate_upper_hard : KerML.Root.Element
  patient_bolus_rate_feature : KerML.Root.Element
  patient_bolus_rate_upper_hard : KerML.Root.Element
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  drug_name : KerML.Root.Element
  name : KerML.Root.Element
  concentration : KerML.Root.Element
  vtbi_lower_soft : KerML.Root.Element
  vtbi_upper_soft : KerML.Root.Element
  basal_rate_lower_soft : KerML.Root.Element
  basal_rate_upper_soft : KerML.Root.Element
  patient_bolus_rate_upper_soft : KerML.Root.Element
  square_bolus_rate_typical : KerML.Root.Element
  max_drug_per_hour_feature : KerML.Root.Element
  minimum_time_between_bolus_feature : KerML.Root.Element
  infusion_flow_rate : Occurrence
  total : KerML.Root.Element
  max_drug_watcher : Occurrence
  MAX_DOSE_INFUSED : KerML.Root.Element
  num_samples : KerML.Root.Element
  Rate_Controller : Occurrence
  Near_Max_Drug_Per_Hour_Factor : KerML.Root.Element
  authentication_pass : Occurrence
  pumping_mode : Occurrence
  volume : KerML.Root.Element
  reservoir_tracker : Occurrence
  Low_Reservoir_Volume : KerML.Root.Element
  Empty_Reservoir_Volume : KerML.Root.Element
  upstream_flow_rate : Occurrence
  UPSTREAM_FLOW_RATE : KerML.Root.Element
  PCA_Period : KerML.Root.Element
  remaining_btty_time : KerML.Root.Element
  pwr : Occurrence
  REMAINING_BATTERY_TIME : KerML.Root.Element
  Battery_Voltage : Occurrence
  BATTERY_VOLTAGE : KerML.Root.Element
  Battery_Current : Occurrence
  BATTERY_CURRENT : KerML.Root.Element
  Power_Voltage : Occurrence
  POWER_VOLTAGE : KerML.Root.Element
  Defective_Battery_Voltage : KerML.Root.Element
  Low_Battery_Voltage : KerML.Root.Element
  Minimum_Power_Voltage : KerML.Root.Element
  Maximum_Power_Voltage : KerML.Root.Element
  Power_Failure_Voltage : KerML.Root.Element
  AIR_IN_LINE : KerML.Root.Element
  MEASURED_FLOW_RATE : KerML.Root.Element
  halt : Occurrence
  PUMP_OVERHEATED : KerML.Root.Element
  FIRST_OF_THREE : KerML.Root.Element
  Alert_Sequence_Period_s : KerML.Root.Element
  TM_FAIL : KerML.Root.Element
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  UPSTREAM_OCCLUSION : KerML.Root.Element
  DOWNSTREAM_OCCLUSION : KerML.Root.Element
  rate : Occurrence
  DOOR_OPEN : KerML.Root.Element
  alert_stop_start : Occurrence
  basal_overinfusion : Occurrence
  basal_underinfusion : Occurrence
  battery_backup : Occurrence
  bolus_overinfusion : Occurrence
  bolus_underinfusion : Occurrence
  bolus_withheld : Occurrence
  bubble : Occurrence
  defective_btty : Occurrence
  door_opened : Occurrence
  downstream_occlusion : Occurrence
  empty_res : Occurrence
  hard_limit_violation : Occurrence
  long_pause : Occurrence
  low_battery_warning : Occurrence
  low_res : Occurrence
  max_dose_warning : Occurrence
  no_power : Occurrence
  priming_failure : Occurrence
  pump_hpt : Occurrence
  security_fault : Occurrence
  square_bolus_overinfusion : Occurrence
  square_bolus_underinfusion : Occurrence
  supply_failure : Occurrence
  upstream_occlusion : Occurrence
  voltage_oor : Occurrence
  BASAL_OVER_INFUSION : KerML.Root.Element
  BOLUS_OVER_INFUSION : KerML.Root.Element
  SQUARE_OVER_INFUSION : KerML.Root.Element
  BASAL_UNDER_INFUSION : KerML.Root.Element
  BOLUS_UNDER_INFUSION : KerML.Root.Element
  SQUARE_UNDER_INFUSION : KerML.Root.Element
  SECURITY_FAULT : KerML.Root.Element
  issued_max_dose : KerML.Root.Element
  alarm_thr : Occurrence
  issued_defective_battery : KerML.Root.Element
  issued_low_battery : KerML.Root.Element
  issued_voltage_oor : KerML.Root.Element
  issued_supply_failure : KerML.Root.Element
  issued_battery_backup : KerML.Root.Element
  issued_basal_over : KerML.Root.Element
  issued_bolus_over : KerML.Root.Element
  issued_square_bolus_over : KerML.Root.Element
  issued_basal_under : KerML.Root.Element
  issued_bolus_under : KerML.Root.Element
  issued_square_bolus_under : KerML.Root.Element
  POST_FAIL : KerML.Root.Element
  BOLUS_WITHHELD : KerML.Root.Element
  SOFT_LIMIT : KerML.Root.Element
  INPUT_NEEDED : KerML.Root.Element
  assume : ∀ condNow : Time,
    (∀ (x : Time), Assert.DSLAnd.conj (PATIENT_REQUEST_NOT_TOO_SOON x → Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem) (Assert.DSLNot.neg (∃
    (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem) (Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t)))) → PATIENT_REQUEST_NOT_TOO_SOON x))

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `security_subsystem.security_process.controller.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription` -/
  | cryp_o_sec_10
  /-- `security_subsystem.security_process.controller.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription` -/
  | cryp_o_sec_10_value
  /-- `security_subsystem.security_process.controller.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription` -/
  | cryp_o_sec_12
  /-- `security_subsystem.security_process.controller.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription` -/
  | cryp_o_sec_12_value
  /-- `communication_subsystem.maintenance_processor.from_maintenance.load_drug_library to operation_subsystem.operation_process.drug_library.load_drug_library` -/
  | mo_t_c_1_value
  /-- `operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_request_not_too_soon to gui_subsystem.control_panel.ui_process.ui_thread.patient_request_not_too_soon` -/
  | o_g_9
  /-- `operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_request_too_soon to gui_subsystem.control_panel.ui_process.ui_thread.patient_request_too_soon` -/
  | o_g_10
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.bolus_refused to gui_subsystem.control_panel.ui_process.ui_thread.bolus_refused` -/
  | o_g_11
  /-- `gui_subsystem.control_panel.ui_process.ui_thread.confirm_soft_limit_exception to operation_subsystem.operation_process.operation_threads.prescription_checker.confirm_soft_limit_exception` -/
  | o_g_21
  /-- `gui_subsystem.control_panel.ui_process.ui_thread.reject_soft_limit_exception to operation_subsystem.operation_process.operation_threads.prescription_checker.reject_soft_limit_exception` -/
  | o_g_23
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate to safety_subsystem.alarm_process.flow_rate.infusion_flow_rate` -/
  | o_s_1_value
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate to safety_subsystem.error_detect.to_operation.infusion_flow_rate` -/
  | o_s_2_value
  /-- `operation_subsystem.operation_process.operation_threads.boss.priming_failure to safety_subsystem.alarm_process.alarm_thr.priming_failure` -/
  | o_s_3
  /-- `operation_subsystem.operation_process.drug_library.no_drug_found to safety_subsystem.alarm_process.alarm_thr.drug_not_in_library` -/
  | o_s_5
  /-- `operation_subsystem.operation_process.operation_threads.prescription_checker.hard_limit_violated to safety_subsystem.alarm_process.alarm_thr.hard_limit_violation` -/
  | o_s_7
  /-- `operation_subsystem.operation_process.operation_threads.max_drug_watcher.at_max_drug_per_hour to safety_subsystem.alarm_process.alarm_thr.max_dose_warning` -/
  | o_s_9
  /-- `operation_subsystem.operation_process.operation_threads.patient_bolus_checker.bolus_withheld to safety_subsystem.alarm_process.alarm_thr.bolus_withheld` -/
  | o_s_11
  /-- `operation_subsystem.operation_process.operation_threads.patient_bolus_checker.bolus_withheld to safety_subsystem.error_detect.to_operation.bolus_withheld` -/
  | o_s_12
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.Pumping_Mode to safety_subsystem.alarm_process.flow_rate.pumping_mode` -/
  | o_s_17_value
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.Pumping_Mode to safety_subsystem.alarm_process.alarm_thr.pumping_mode` -/
  | o_s_18_value
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.Pumping_Mode to safety_subsystem.error_detect.to_operation.Pumping_Mode` -/
  | o_s_19_value
  /-- `operation_subsystem.operation_process.operation_threads.bolus_authorizer.long_pause to safety_subsystem.alarm_process.alarm_thr.long_pause` -/
  | o_s_34
  /-- `operation_subsystem.operation_process.operation_threads.bolus_authorizer.long_pause to safety_subsystem.error_detect.to_operation.long_pause` -/
  | o_s_35
  /-- `operation_subsystem.operation_process.operation_threads.boss.long_pause to safety_subsystem.alarm_process.alarm_thr.long_pause` -/
  | o_s_36
  /-- `operation_subsystem.operation_process.operation_threads.boss.long_pause to safety_subsystem.error_detect.to_operation.long_pause` -/
  | o_s_37
  /-- `operation_subsystem.operation_process.operation_threads.reservoir_tracker.low_reservoir to safety_subsystem.alarm_process.alarm_thr.low_res` -/
  | o_s_38
  /-- `operation_subsystem.operation_process.operation_threads.reservoir_tracker.low_reservoir to safety_subsystem.error_detect.to_operation.low_reservoir` -/
  | o_s_39
  /-- `operation_subsystem.operation_process.operation_threads.reservoir_tracker.empty_reservoir to safety_subsystem.alarm_process.alarm_thr.empty_res` -/
  | o_s_40
  /-- `operation_subsystem.operation_process.operation_threads.reservoir_tracker.empty_reservoir to safety_subsystem.error_detect.to_operation.empty_reservoir` -/
  | o_s_41
  /-- `operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate to sensors_actuators.pump.rate` -/
  | o_sa_1_value
  /-- `sensors_actuators.button.request_bolus to operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_button_request` -/
  | o_sa_5
  /-- `sensors_actuators.upstream.upstream_flow_rate to operation_subsystem.operation_process.operation_threads.reservoir_tracker.upstream_flow_rate` -/
  | o_sa_7_value
  /-- `power_subsystem.pwr.low_battery_warning to safety_subsystem.alarm_process.alarm_thr.low_battery_warning` -/
  | p_s_1
  /-- `power_subsystem.pwr.voltage_oor to safety_subsystem.alarm_process.alarm_thr.voltage_oor` -/
  | p_s_2
  /-- `power_subsystem.pwr.Defective_Battery to safety_subsystem.alarm_process.alarm_thr.defective_btty` -/
  | p_s_3
  /-- `power_subsystem.pwr.supply_failure to safety_subsystem.alarm_process.alarm_thr.supply_failure` -/
  | p_s_4
  /-- `power_subsystem.pwr.battery_backup to safety_subsystem.alarm_process.alarm_thr.battery_backup` -/
  | p_s_5
  /-- `power_subsystem.pwr.no_power to safety_subsystem.alarm_process.alarm_thr.no_power` -/
  | p_s_6
  /-- `sensors_actuators.downstream.bubble_detected to safety_subsystem.alarm_process.alarm_thr.bubble` -/
  | s_p_1
  /-- `sensors_actuators.downstream.downstream_flow_rate to safety_subsystem.alarm_process.flow_rate.downstream_flow_rate` -/
  | s_p_3_value
  /-- `sensors_actuators.pump.pump_too_hot to safety_subsystem.alarm_process.alarm_thr.pump_hpt` -/
  | s_p_4
  /-- `sensors_actuators.downstream.downstream_occlusion to safety_subsystem.alarm_process.alarm_thr.downstream_occlusion` -/
  | s_p_5
  /-- `sensors_actuators.upstream.upstream_occlusion to safety_subsystem.alarm_process.alarm_thr.upstream_occlusion` -/
  | s_p_6
  /-- `sensors_actuators.from_safety.door_open to safety_subsystem.alarm_process.to_peripherals.door_open` -/
  | s_p_7_value
  /-- `sensors_actuators.reservoir.door_opened to safety_subsystem.alarm_process.alarm_thr.door_opened` -/
  | s_p_8
  /-- `safety_subsystem.alarm_process.alarm_thr.alarm to communication_subsystem.network_controller.nit.alarm.alarm` -/
  | sa_c_1_value
  /-- `safety_subsystem.alarm_process.alarm_thr.warning to communication_subsystem.network_controller.nit.alarm.warning` -/
  | sa_c_2_value
  /-- `security_subsystem.security_process.controller.crypto_control.security_fault to safety_subsystem.alarm_process.alarm_thr.security_fault` -/
  | sec_s
  /-- `safety_subsystem.alarm_process.alarm_thr.stop_pumping_completely to sensors_actuators.pump.halt` -/
  | ha_1
  /-- `safety_subsystem.error_detect.halt to sensors_actuators.pump.halt` -/
  | ha_2

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .cryp_o_sec_10 => Unit
  | .cryp_o_sec_10_value => Set Item
  | .cryp_o_sec_12 => Unit
  | .cryp_o_sec_12_value => Set Item
  | .mo_t_c_1_value => Set Item
  | .o_g_9 => Unit
  | .o_g_10 => Unit
  | .o_g_11 => Unit
  | .o_g_21 => Unit
  | .o_g_23 => Unit
  | .o_s_1_value => ℝ
  | .o_s_2_value => ℝ
  | .o_s_3 => Unit
  | .o_s_5 => Unit
  | .o_s_7 => Unit
  | .o_s_9 => Unit
  | .o_s_11 => Unit
  | .o_s_12 => Unit
  | .o_s_17_value => Set Item
  | .o_s_18_value => Set Item
  | .o_s_19_value => Set Item
  | .o_s_34 => Unit
  | .o_s_35 => Unit
  | .o_s_36 => Unit
  | .o_s_37 => Unit
  | .o_s_38 => Unit
  | .o_s_39 => Unit
  | .o_s_40 => Unit
  | .o_s_41 => Unit
  | .o_sa_1_value => ℝ
  | .o_sa_5 => Unit
  | .o_sa_7_value => ℝ
  | .p_s_1 => Unit
  | .p_s_2 => Unit
  | .p_s_3 => Unit
  | .p_s_4 => Unit
  | .p_s_5 => Unit
  | .p_s_6 => Unit
  | .s_p_1 => Unit
  | .s_p_3_value => ℝ
  | .s_p_4 => Unit
  | .s_p_5 => Unit
  | .s_p_6 => Unit
  | .s_p_7_value => Set Item
  | .s_p_8 => Unit
  | .sa_c_1_value => Set Item
  | .sa_c_2_value => Set Item
  | .sec_s => Unit
  | .ha_1 => Unit
  | .ha_2 => Unit

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .cryp_o_sec_10, _ => fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.cryp_o_sec e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .cryp_o_sec_10_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)
  | .cryp_o_sec_12, _ => fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.cryp_o_sec e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .cryp_o_sec_12_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)
  | .mo_t_c_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)
  | .o_g_9, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.patient_bolus_checker e.last_patient_bolus condNow)
    (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get e.patient_bolus_checker
    e.MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR
    condNow))) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLNot.neg
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get
    e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow)))))))))))))
  | .o_g_10, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.patient_bolus_checker e.last_patient_bolus condNow)
    (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get e.patient_bolus_checker
    e.MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR
    condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_button_request)
    condNow) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get
    e.patient_bolus_checker e.last_patient_bolus condNow))) (Assert.DSLLe.le (seconds condNow -
    realOf (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (seconds (instantOf
    (Get e.patient_bolus_checker e.last_patient_bolus condNow))))))))))))))
  | .o_g_11, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow)))))))))))))))))))))))
  | .o_g_21, _ => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow →
    e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_request_too_soon) condNow → Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON
    (instantOf (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow))) (Assert.DSLLe.le (seconds
    condNow - realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (seconds
    (instantOf (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)))))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_refused) condNow → Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow)))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow)
    (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem))))
  | .o_g_23, _ => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow →
    e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_request_too_soon) condNow → Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON
    (instantOf (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow))) (Assert.DSLLe.le (seconds
    condNow - realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (seconds
    (instantOf (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)))))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_refused) condNow → Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow)))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow)
    (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem))))
  | .o_s_1_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show ℝ from
    val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.rate_controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.rate_controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.rate_controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow))))))))))))))))))))
  | .o_s_2_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show ℝ from
    val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.rate_controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.rate_controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.rate_controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow))))))))))))))))))))
  | .o_s_3, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PRIME_FAIL condNow) trueItem))))))
  | .o_s_5, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.drug_library e.dl condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow) → ∀ (j : ℕ), Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.drug_library e.dl) e.records) e.code) condNow) j) (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) j)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size condNow)))
    (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions
    e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE
    condNow))) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.dc condNow))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.k condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library) condNow →
    Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow)) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record)
    condNow → Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties
    e.Drug_Library_Size condNow) (500 : Set Item)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size condNow)))
    (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions
    e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE
    condNow))))))))))
  | .o_s_7, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))))))))))
  | .o_s_9, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow))
    ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow)) (realOf (Get
    e.max_drug_watcher e.total condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.max_drug_watcher e.num_samples
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller
    e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if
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
    condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Near_Max_Drug_Per_Hour_Factor condNow)) (0.95 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow) (3600 : Set Item)) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i))))))))))
  | .o_s_11, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.patient_bolus_checker e.last_patient_bolus condNow)
    (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get e.patient_bolus_checker
    e.MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR
    condNow))) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLLt.lt (realOf
    (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))))))))))))
  | .o_s_12, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.patient_bolus_checker e.last_patient_bolus condNow)
    (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get e.patient_bolus_checker
    e.MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR
    condNow))) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLLt.lt (realOf
    (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))))))))))))
  | .o_s_17_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show Set
    Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))))))))))))))))))
  | .o_s_18_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show Set
    Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))))))))))))))))))
  | .o_s_19_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show Set
    Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))))))))))))))))))
  | .o_s_34, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authentication_pass} (180.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.pumping_mode e.itm e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")))
    then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem))
  | .o_s_35, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authentication_pass} (180.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.pumping_mode e.itm e.value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "EndPriming")))
    then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.Rate_Controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem))
  | .o_s_36, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem))))))
  | .o_s_37, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem))))))
  | .o_s_38, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LOW_RESERVOIR condNow) trueItem)))))))
  | .o_s_39, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LOW_RESERVOIR condNow) trueItem)))))))
  | .o_s_40, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem)))))))
  | .o_s_41, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem)))))))
  | .o_sa_1_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show ℝ from
    val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.rate_controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.rate_controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.rate_controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow))))))))))))))))))))
  | .o_sa_5, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem
  | .o_sa_7_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow))
  | .p_s_1, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Battery_Voltage condNow)))))))))))
  | .p_s_2, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))))))))))))
  | .p_s_3, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Defective_Battery_Voltage condNow)))))))))))
  | .p_s_4, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Power_Failure_Voltage condNow)))))))))))
  | .p_s_5, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow)))))))))))
  | .p_s_6, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.pwr e.remaining_btty_time condNow) (Get
    e.iPCA_Assertions e.REMAINING_BATTERY_TIME condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (GetIn e.Battery_Voltage e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.Battery_Current e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.Power_Voltage e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow)) (0.5 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage
    condNow)) (1.5 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow)) (4.0 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (6.0 : ℝ)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) (1.0 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)))))))))))))
  | .s_p_1, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem
  | .s_p_3_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow))
  | .s_p_4, _ => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.halt) condNow → Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))))) (Assert.DSLOr.disj (Assert.DSLLe.le (seconds condNow - realOf (Get
    e.iPCA_Assertions e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties
    e.Alert_Sequence_Period_s condNow))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.TM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RAM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.ROM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CPU_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.AIR_IN_LINE condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem))))))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.rate e.itm e.value condNow)) (if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "PatientButton") then if Assert.DSLLe.le (realOf
    (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.iPCA_Assertions
    e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) +
    realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then realOf
    (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.iPCA_Assertions e.BASAL_RATE
    condNow))) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem))
  | .s_p_5, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem
  | .s_p_6, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION condNow) trueItem
  | .s_p_7_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DOOR_OPEN condNow)
  | .s_p_8, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOOR_OPEN condNow) trueItem
  | .sa_c_1_value, val => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.empty_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.upstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.downstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.door_opened) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.DOOR_OPEN condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.priming_failure) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_battery_warning) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) condNow → Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.supply_failure) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.battery_backup) condNow → Assert.DSLLt.lt (0 : ℕ) (realOf
    (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.no_power) condNow → Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties
    e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.long_pause) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.alert_stop_start) condNow → Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions
    e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow)))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_low_battery condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_low_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_voltage_oor condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_voltage_oor condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_supply_failure condNow) trueItem) (Assert.DSLEq.eq
    (Get e.alarm_thr e.issued_supply_failure condNow) falseItem)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_basal_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_bolus_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then
    enumItem "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode"
    "Priming" else enumItem "PumpingMode" "Basal")) (Assert.DSLEq.eq (show Set Item from val) (if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem then enumItem
    "AlarmType" "Pump_Overheated" else if Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow))
    then enumItem "AlarmType" "Defective_Battery" else if Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Low_Battery_Voltage condNow)) then enumItem "AlarmType" "Low_Battery" else if Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.POST_FAIL condNow) trueItem then enumItem "AlarmType" "POST_Failure"
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem then enumItem
    "AlarmType" "Air_In_Line" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION
    condNow) trueItem then enumItem "AlarmType" "upstream_occlusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem then enumItem "AlarmType"
    "downstream_occlusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow)
    trueItem then enumItem "AlarmType" "Empty_Reservoir" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem then enumItem "AlarmType"
    "basal_overinfusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION
    condNow) trueItem then enumItem "AlarmType" "bolus_overinfusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem then enumItem "AlarmType"
    "square_bolus_overinfusion" else if Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow)) then
    enumItem "AlarmType" "Power_Supply_Failure" else if Assert.DSLLe.le (seconds condNow - realOf
    (Get e.iPCA_Assertions e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties
    e.Alert_Sequence_Period_s condNow)) then enumItem "AlarmType" "Alert_Stop_Start" else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOOR_OPEN condNow) trueItem then enumItem "AlarmType"
    "Open_Door" else enumItem "AlarmType" "No_Alarm")))))))))))))))))))))))))))))))))))))))))
  | .sa_c_2_value, val => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.empty_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.upstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.downstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.door_opened) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.DOOR_OPEN condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.priming_failure) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_battery_warning) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) condNow → Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.supply_failure) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.battery_backup) condNow → Assert.DSLLt.lt (0 : ℕ) (realOf
    (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.no_power) condNow → Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties
    e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.long_pause) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.alert_stop_start) condNow → Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions
    e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow)))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_low_battery condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_low_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_voltage_oor condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_voltage_oor condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_supply_failure condNow) trueItem) (Assert.DSLEq.eq
    (Get e.alarm_thr e.issued_supply_failure condNow) falseItem)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_basal_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_bolus_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then
    enumItem "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode"
    "Priming" else enumItem "PumpingMode" "Basal")) (Assert.DSLEq.eq (show Set Item from val) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_WITHHELD condNow) trueItem) then enumItem
    "WarningType" "at_max_drug_per_hour" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.SOFT_LIMIT
    condNow) trueItem then enumItem "WarningType" "Soft_Limit" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem then enumItem "WarningType" "Low_Reservoir"
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem then
    enumItem "WarningType" "basal_underinfusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_UNDER_INFUSION condNow) trueItem then enumItem "WarningType" "bolus_underinfusion" else
    if Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem then
    enumItem "WarningType" "square_bolus_underinfusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.INPUT_NEEDED condNow) trueItem then enumItem "WarningType" "Input_Needed"
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem then enumItem
    "WarningType" "Long_Pause" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY
    condNow) trueItem then enumItem "WarningType" "drug_not_in_library" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem then enumItem "WarningType"
    "hard_limit_violated" else if Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get
    e.iPCA_Assertions e.POWER_VOLTAGE condNow))) then enumItem "WarningType" "voltage_oor" else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem then enumItem
    "WarningType" "Priming_Failure" else if Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.BATTERY_CURRENT condNow)) then enumItem "WarningType" "Battery_Backup" else if Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem then enumItem "WarningType"
    "Security_Fault" else enumItem "WarningType"
    "No_Warning")))))))))))))))))))))))))))))))))))))))))
  | .sec_s, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem
  | .ha_1, _ => fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.empty_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_res) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.upstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.downstream_occlusion) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.door_opened) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.DOOR_OPEN condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.priming_failure) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_battery_warning) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) condNow → Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.supply_failure) condNow → Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Power_Failure_Voltage condNow))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.battery_backup) condNow → Assert.DSLLt.lt (0 : ℕ) (realOf
    (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.no_power) condNow → Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties
    e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_overinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.square_bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) condNow → Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.long_pause) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.alert_stop_start) condNow → Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions
    e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow)))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_max_dose condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_defective_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_low_battery condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_low_battery condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_voltage_oor condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_voltage_oor condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_supply_failure condNow) trueItem) (Assert.DSLEq.eq
    (Get e.alarm_thr e.issued_supply_failure condNow) falseItem)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_battery_backup condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over
    condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) trueItem) (Assert.DSLEq.eq (Get e.alarm_thr
    e.issued_square_bolus_over condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_basal_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_basal_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_bolus_under condNow) trueItem) (Assert.DSLEq.eq (Get
    e.alarm_thr e.issued_bolus_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) trueItem)
    (Assert.DSLEq.eq (Get e.alarm_thr e.issued_square_bolus_under condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "PatientButton") then enumItem
    "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then
    enumItem "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode"
    "Priming" else enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties
    e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)))))
    (Assert.DSLOr.disj (Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions
    e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow)))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION condNow)
    trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION
    condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow)
    trueItem))))))))))))))))))))))))))))))))))))))))))))))))))
  | .ha_2, _ => fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL condNow) trueItem)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL condNow) trueItem)))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .cryp_o_sec_10, _ => fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.cryp_o_sec e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .cryp_o_sec_10_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)
  | .cryp_o_sec_12, _ => fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.cryp_o_sec e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .cryp_o_sec_12_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)
  | .mo_t_c_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)
  | .o_g_9, _ => fun condNow =>
    e.PATIENT_REQUEST_NOT_TOO_SOON condNow
  | .o_g_10, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow)
    trueItem) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.iPCA_Assertions
    e.LAST_PATIENT_BOLUS condNow))) (Assert.DSLLe.le (seconds condNow - realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (seconds (instantOf (Get
    e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)))))
  | .o_g_11, _ => fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow))) (Assert.DSLLe.le (realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow)) (realOf (Get e.iPCA_Properties e.Maximum_Bolus_Duration
    condNow)))))
  | .o_g_21, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem
  | .o_g_23, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem
  | .o_s_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow))
  | .o_s_2_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow))
  | .o_s_3, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem
  | .o_s_5, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem
  | .o_s_7, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem
  | .o_s_9, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem
  | .o_s_11, _ => fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get
    e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))
  | .o_s_12, _ => fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get
    e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))
  | .o_s_17_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then
    enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus"
    else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else
    enumItem "PumpingMode" "Basal")
  | .o_s_18_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then
    enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus"
    else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else
    enumItem "PumpingMode" "Basal")
  | .o_s_19_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then
    enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus"
    else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem
    "PumpingMode" "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else
    enumItem "PumpingMode" "Basal")
  | .o_s_34, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem
  | .o_s_35, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem
  | .o_s_36, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem
  | .o_s_37, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem
  | .o_s_38, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem
  | .o_s_39, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem
  | .o_s_40, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem
  | .o_s_41, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem
  | .o_sa_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow))
  | .o_sa_5, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem
  | .o_sa_7_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.UPSTREAM_FLOW_RATE condNow))
  | .p_s_1, _ => fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Battery_Voltage condNow))
  | .p_s_2, _ => fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow)))
  | .p_s_3, _ => fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Defective_Battery_Voltage condNow))
  | .p_s_4, _ => fun condNow =>
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Power_Failure_Voltage condNow))
  | .p_s_5, _ => fun condNow =>
    Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))
  | .p_s_6, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))))
  | .s_p_1, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem
  | .s_p_3_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow))
  | .s_p_4, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem
  | .s_p_5, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem
  | .s_p_6, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION condNow) trueItem
  | .s_p_7_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DOOR_OPEN condNow)
  | .s_p_8, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOOR_OPEN condNow) trueItem
  | .sa_c_1_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PUMP_OVERHEATED condNow) trueItem then enumItem "AlarmType" "Pump_Overheated" else if
    Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get
    e.iPCA_Properties e.Defective_Battery_Voltage condNow)) then enumItem "AlarmType"
    "Defective_Battery" else if Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Low_Battery_Voltage condNow)) then enumItem
    "AlarmType" "Low_Battery" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL condNow)
    trueItem then enumItem "AlarmType" "POST_Failure" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.AIR_IN_LINE condNow) trueItem then enumItem "AlarmType" "Air_In_Line" else if Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION condNow) trueItem then enumItem "AlarmType"
    "upstream_occlusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION
    condNow) trueItem then enumItem "AlarmType" "downstream_occlusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem then enumItem "AlarmType"
    "Empty_Reservoir" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem then enumItem "AlarmType" "basal_overinfusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem then enumItem "AlarmType"
    "bolus_overinfusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION
    condNow) trueItem then enumItem "AlarmType" "square_bolus_overinfusion" else if Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Power_Failure_Voltage condNow)) then enumItem "AlarmType" "Power_Supply_Failure" else if
    Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions e.FIRST_OF_THREE condNow))
    (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow)) then enumItem "AlarmType"
    "Alert_Stop_Start" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOOR_OPEN condNow) trueItem
    then enumItem "AlarmType" "Open_Door" else enumItem "AlarmType" "No_Alarm")
  | .sa_c_2_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_WITHHELD condNow) trueItem) then enumItem "WarningType" "at_max_drug_per_hour" else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SOFT_LIMIT condNow) trueItem then enumItem
    "WarningType" "Soft_Limit" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR
    condNow) trueItem then enumItem "WarningType" "Low_Reservoir" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem then enumItem "WarningType"
    "basal_underinfusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION
    condNow) trueItem then enumItem "WarningType" "bolus_underinfusion" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem then enumItem "WarningType"
    "square_bolus_underinfusion" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.INPUT_NEEDED
    condNow) trueItem then enumItem "WarningType" "Input_Needed" else if Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem then enumItem "WarningType" "Long_Pause" else
    if Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem then enumItem
    "WarningType" "drug_not_in_library" else if Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem then enumItem "WarningType" "hard_limit_violated" else
    if Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))) then enumItem "WarningType" "voltage_oor" else if Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem then enumItem "WarningType"
    "Priming_Failure" else if Assert.DSLLt.lt (0 : ℕ) (realOf (Get e.iPCA_Assertions
    e.BATTERY_CURRENT condNow)) then enumItem "WarningType" "Battery_Backup" else if Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem then enumItem "WarningType"
    "Security_Fault" else enumItem "WarningType" "No_Warning")
  | .sec_s, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SECURITY_FAULT condNow) trueItem
  | .ha_1, _ => fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage
    condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt
    (realOf (Get e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))))) (Assert.DSLOr.disj (Assert.DSLLe.le (seconds condNow - realOf (Get
    e.iPCA_Assertions e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties
    e.Alert_Sequence_Period_s condNow))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.TM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RAM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.ROM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CPU_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.AIR_IN_LINE condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem))))))))))
  | .ha_2, _ => fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions
    e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage
    condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE
    condNow)) (realOf (Get e.iPCA_Properties e.Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt
    (realOf (Get e.iPCA_Properties e.Maximum_Power_Voltage condNow)) (realOf (Get e.iPCA_Assertions
    e.POWER_VOLTAGE condNow))))) (Assert.DSLOr.disj (Assert.DSLLe.le (seconds condNow - realOf (Get
    e.iPCA_Assertions e.FIRST_OF_THREE condNow)) (realOf (Get e.iPCA_Properties
    e.Alert_Sequence_Period_s condNow))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.TM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RAM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.ROM_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CPU_FAIL condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.AIR_IN_LINE condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.UPSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem))))))))))

/-- `PCA_Function.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `PCA_Function.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | cryp_o_sec_10 =>
      exact SYS_0.PCA_Function.i.cryp_o_sec_10 e.itm e.value e.code e.cryp_o_sec e.DRUG_CODE
        e.iPCA_Assertions t h
    | cryp_o_sec_10_value =>
      exact SYS_0.PCA_Function.i.cryp_o_sec_10_value v e.PATIENT_PRESCRIPTION e.iPCA_Assertions t h
    | cryp_o_sec_12 =>
      exact SYS_0.PCA_Function.i.cryp_o_sec_12 e.itm e.value e.code e.cryp_o_sec e.DRUG_CODE
        e.iPCA_Assertions t h
    | cryp_o_sec_12_value =>
      exact SYS_0.PCA_Function.i.cryp_o_sec_12_value v e.PATIENT_PRESCRIPTION e.iPCA_Assertions t h
    | mo_t_c_1_value =>
      exact SYS_0.PCA_Function.i.mo_t_c_1_value v e.DRUG_LIBRARY e.iPCA_Assertions t h
    | o_g_9 =>
      exact SYS_0.PCA_Function.i.o_g_9 e.PATIENT_REQUEST_NOT_TOO_SOON e.patient_button_request
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.last_patient_bolus
        e.patient_bolus_checker e.LAST_PATIENT_BOLUS e.itm e.value e.minimum_time_between_bolus
        e.bolus_allowed e.vtbi e.PRESCRIBED_VTBI e.max_drug_per_hour e.MAX_DRUG_PER_HOUR
        e.drug_in_last_hour e.DRUG_IN_LAST_HOUR t (e.assume t) h
    | o_g_10 =>
      exact SYS_0.PCA_Function.i.o_g_10 e.PATIENT_REQUEST_NOT_TOO_SOON e.patient_button_request
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.last_patient_bolus
        e.patient_bolus_checker e.LAST_PATIENT_BOLUS e.itm e.value e.minimum_time_between_bolus
        e.bolus_allowed e.vtbi e.PRESCRIBED_VTBI e.max_drug_per_hour e.MAX_DRUG_PER_HOUR
        e.drug_in_last_hour e.DRUG_IN_LAST_HOUR t (e.assume t) h
    | o_g_11 =>
      exact SYS_0.PCA_Function.i.o_g_11 e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate t
        (e.assume t) h
    | o_g_21 =>
      exact SYS_0.PCA_Function.i.o_g_21 e.PATIENT_REQUEST_NOT_TOO_SOON e.bolus_refused
        e.patient_request_not_too_soon e.patient_request_too_soon e.PATIENT_BUTTON_REQUEST
        e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.LAST_PATIENT_BOLUS e.SQUARE_BOLUS_DURATION
        e.Maximum_Bolus_Duration e.iPCA_Properties e.itm e.value e.prescription
        e.PATIENT_PRESCRIPTION e.CLINICIAN_APPROVED_SOFT_LIMIT t (e.assume t) h
    | o_g_23 =>
      exact SYS_0.PCA_Function.i.o_g_23 e.PATIENT_REQUEST_NOT_TOO_SOON e.bolus_refused
        e.patient_request_not_too_soon e.patient_request_too_soon e.PATIENT_BUTTON_REQUEST
        e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.LAST_PATIENT_BOLUS e.SQUARE_BOLUS_DURATION
        e.Maximum_Bolus_Duration e.iPCA_Properties e.itm e.value e.prescription
        e.PATIENT_PRESCRIPTION e.CLINICIAN_APPROVED_SOFT_LIMIT t (e.assume t) h
    | o_s_1_value =>
      exact SYS_0.PCA_Function.i.o_s_1_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_s_2_value =>
      exact SYS_0.PCA_Function.i.o_s_2_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_s_3 =>
      exact SYS_0.PCA_Function.i.o_s_3 e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR t h
    | o_s_5 =>
      exact SYS_0.PCA_Function.i.o_s_5 e.get_drug_record e.load_drug_library e.dl e.drug_library
        e.DRUG_LIBRARY e.iPCA_Assertions e.records e.code e.Drug_Library_Size e.iPCA_Properties
        e.DRUG_CODE e.DRUG_NOT_IN_LIBRARY e.dc e.k e.itm e.value t h
    | o_s_7 =>
      exact SYS_0.PCA_Function.i.o_s_7 e.confirm_soft_limit_exception e.drug_not_in_library
        e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature e.prescription_checker
        e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate e.basal_rate_lower_hard
        e.basal_rate_upper_hard e.patient_bolus_rate_feature e.patient_bolus_rate_upper_hard
        e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code e.drug_name e.name e.concentration
        e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft e.vtbi_upper_soft e.basal_rate_lower_soft
        e.basal_rate_upper_soft e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE
        e.square_bolus_rate_typical e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR
        e.max_drug_per_hour_feature e.BASAL_RATE e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS
        e.minimum_time_between_bolus_feature e.itm e.value e.prescription e.DRUG_CODE
        e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY e.records e.PATIENT_PRESCRIPTION t h
    | o_s_9 =>
      exact SYS_0.PCA_Function.i.o_s_9 e.itm e.value e.infusion_flow_rate e.Period e.INFUSION_RATE
        e.iPCA_Assertions e.MAX_DRUG_PER_HOUR e.DRUG_IN_LAST_HOUR e.total e.max_drug_watcher
        e.Samples_Per_Hour e.iPCA_Properties e.MAX_DOSE_INFUSED e.num_samples e.la e.Rate_Controller
        e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate e.PRESCRIBED_VTBI e.square_duration
        e.Prime_Rate e.max_drug_per_hour e.Near_Max_Drug_Per_Hour_Factor t h
    | o_s_11 =>
      exact SYS_0.PCA_Function.i.o_s_11 e.PATIENT_REQUEST_NOT_TOO_SOON e.patient_button_request
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.last_patient_bolus
        e.patient_bolus_checker e.LAST_PATIENT_BOLUS e.itm e.value e.minimum_time_between_bolus
        e.bolus_allowed e.vtbi e.PRESCRIBED_VTBI e.max_drug_per_hour e.MAX_DRUG_PER_HOUR
        e.drug_in_last_hour e.DRUG_IN_LAST_HOUR t (e.assume t) h
    | o_s_12 =>
      exact SYS_0.PCA_Function.i.o_s_12 e.PATIENT_REQUEST_NOT_TOO_SOON e.patient_button_request
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.last_patient_bolus
        e.patient_bolus_checker e.LAST_PATIENT_BOLUS e.itm e.value e.minimum_time_between_bolus
        e.bolus_allowed e.vtbi e.PRESCRIBED_VTBI e.max_drug_per_hour e.MAX_DRUG_PER_HOUR
        e.drug_in_last_hour e.DRUG_IN_LAST_HOUR t (e.assume t) h
    | o_s_17_value =>
      exact SYS_0.PCA_Function.i.o_s_17_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_s_18_value =>
      exact SYS_0.PCA_Function.i.o_s_18_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_s_19_value =>
      exact SYS_0.PCA_Function.i.o_s_19_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_s_34 =>
      exact SYS_0.PCA_Function.i.o_s_34 e.authentication_pass e.LONG_PAUSE e.iPCA_Assertions e.itm
        e.value e.pumping_mode e.la e.Rate_Controller t h
    | o_s_35 =>
      exact SYS_0.PCA_Function.i.o_s_35 e.authentication_pass e.LONG_PAUSE e.iPCA_Assertions e.itm
        e.value e.pumping_mode e.la e.Rate_Controller t h
    | o_s_36 =>
      exact SYS_0.PCA_Function.i.o_s_36 e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR t h
    | o_s_37 =>
      exact SYS_0.PCA_Function.i.o_s_37 e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR t h
    | o_s_38 =>
      exact SYS_0.PCA_Function.i.o_s_38 e.LOW_RESERVOIR e.iPCA_Assertions e.volume e.reservoir_tracker
        e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR e.Empty_Reservoir_Volume
        e.num_samples e.itm e.value e.upstream_flow_rate e.Period e.UPSTREAM_FLOW_RATE e.PCA_Period
        t h
    | o_s_39 =>
      exact SYS_0.PCA_Function.i.o_s_39 e.LOW_RESERVOIR e.iPCA_Assertions e.volume e.reservoir_tracker
        e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR e.Empty_Reservoir_Volume
        e.num_samples e.itm e.value e.upstream_flow_rate e.Period e.UPSTREAM_FLOW_RATE e.PCA_Period
        t h
    | o_s_40 =>
      exact SYS_0.PCA_Function.i.o_s_40 e.LOW_RESERVOIR e.iPCA_Assertions e.volume e.reservoir_tracker
        e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR e.Empty_Reservoir_Volume
        e.num_samples e.itm e.value e.upstream_flow_rate e.Period e.UPSTREAM_FLOW_RATE e.PCA_Period
        t h
    | o_s_41 =>
      exact SYS_0.PCA_Function.i.o_s_41 e.LOW_RESERVOIR e.iPCA_Assertions e.volume e.reservoir_tracker
        e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR e.Empty_Reservoir_Volume
        e.num_samples e.itm e.value e.upstream_flow_rate e.Period e.UPSTREAM_FLOW_RATE e.PCA_Period
        t h
    | o_sa_1_value =>
      exact SYS_0.PCA_Function.i.o_sa_1_value e.PATIENT_REQUEST_NOT_TOO_SOON e.at_max_drug_per_hour
        e.begin_infusion e.patient_request_not_too_soon e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.la e.rate_controller e.LAST_ACTION_A e.square_duration
        e.SQUARE_BOLUS_DURATION e.RxOKAY e.Samples_Per_Hour e.iPCA_Properties e.Period
        e.INFUSION_RATE e.MAX_DRUG_PER_HOUR e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate
        e.SQUARE_BOLUS_RATE e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | o_sa_5 =>
      exact SYS_0.PCA_Function.i.o_sa_5 e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions t h
    | o_sa_7_value =>
      exact SYS_0.PCA_Function.i.o_sa_7_value v e.UPSTREAM_FLOW_RATE e.iPCA_Assertions t h
    | p_s_1 =>
      exact SYS_0.PCA_Function.i.p_s_1 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | p_s_2 =>
      exact SYS_0.PCA_Function.i.p_s_2 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | p_s_3 =>
      exact SYS_0.PCA_Function.i.p_s_3 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | p_s_4 =>
      exact SYS_0.PCA_Function.i.p_s_4 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | p_s_5 =>
      exact SYS_0.PCA_Function.i.p_s_5 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | p_s_6 =>
      exact SYS_0.PCA_Function.i.p_s_6 e.remaining_btty_time e.pwr e.REMAINING_BATTERY_TIME
        e.iPCA_Assertions e.itm e.value e.Battery_Voltage e.BATTERY_VOLTAGE e.Battery_Current
        e.BATTERY_CURRENT e.Power_Voltage e.POWER_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage t h
    | s_p_1 =>
      exact SYS_0.PCA_Function.i.s_p_1 e.AIR_IN_LINE e.iPCA_Assertions t h
    | s_p_3_value =>
      exact SYS_0.PCA_Function.i.s_p_3_value v e.MEASURED_FLOW_RATE e.iPCA_Assertions t h
    | s_p_4 =>
      exact SYS_0.PCA_Function.i.s_p_4 e.halt e.PUMP_OVERHEATED e.iPCA_Assertions e.BATTERY_VOLTAGE
        e.Defective_Battery_Voltage e.iPCA_Properties e.POWER_VOLTAGE e.Minimum_Power_Voltage
        e.Maximum_Power_Voltage e.FIRST_OF_THREE e.Alert_Sequence_Period_s e.TM_FAIL e.RAM_FAIL
        e.ROM_FAIL e.CPU_FAIL e.AIR_IN_LINE e.UPSTREAM_OCCLUSION e.DOWNSTREAM_OCCLUSION
        e.EMPTY_RESERVOIR e.itm e.value e.rate e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE
        e.BASAL_RATE e.Max_Rate e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate t h
    | s_p_5 =>
      exact SYS_0.PCA_Function.i.s_p_5 e.DOWNSTREAM_OCCLUSION e.iPCA_Assertions t h
    | s_p_6 =>
      exact SYS_0.PCA_Function.i.s_p_6 e.UPSTREAM_OCCLUSION e.iPCA_Assertions t h
    | s_p_7_value =>
      exact SYS_0.PCA_Function.i.s_p_7_value v e.DOOR_OPEN e.iPCA_Assertions t h
    | s_p_8 =>
      exact SYS_0.PCA_Function.i.s_p_8 e.DOOR_OPEN e.iPCA_Assertions t h
    | sa_c_1_value =>
      exact SYS_0.PCA_Function.i.sa_c_1_value e.alert_stop_start e.basal_overinfusion
        e.basal_underinfusion e.battery_backup e.bolus_overinfusion e.bolus_underinfusion
        e.bolus_withheld e.bubble e.defective_btty e.door_opened e.downstream_occlusion
        e.drug_not_in_library e.empty_res e.hard_limit_violation e.long_pause e.low_battery_warning
        e.low_res e.max_dose_warning e.no_power e.priming_failure e.pump_hpt e.security_fault
        e.square_bolus_overinfusion e.square_bolus_underinfusion e.supply_failure
        e.upstream_occlusion e.voltage_oor e.MAX_DOSE_INFUSED e.iPCA_Assertions
        e.HARD_LIMIT_VIOLATED e.EMPTY_RESERVOIR e.LOW_RESERVOIR e.PUMP_OVERHEATED
        e.UPSTREAM_OCCLUSION e.DOWNSTREAM_OCCLUSION e.AIR_IN_LINE e.DOOR_OPEN e.PRIME_FAIL
        e.DRUG_NOT_IN_LIBRARY e.BATTERY_VOLTAGE e.Defective_Battery_Voltage e.iPCA_Properties
        e.Low_Battery_Voltage e.POWER_VOLTAGE e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage e.BATTERY_CURRENT e.BASAL_OVER_INFUSION e.BOLUS_OVER_INFUSION
        e.SQUARE_OVER_INFUSION e.BASAL_UNDER_INFUSION e.BOLUS_UNDER_INFUSION e.SQUARE_UNDER_INFUSION
        e.DRUG_IN_LAST_HOUR e.PRESCRIBED_VTBI e.MAX_DRUG_PER_HOUR e.SECURITY_FAULT e.LONG_PAUSE
        e.FIRST_OF_THREE e.Alert_Sequence_Period_s e.issued_max_dose e.alarm_thr
        e.issued_defective_battery e.issued_low_battery e.issued_voltage_oor e.issued_supply_failure
        e.issued_battery_backup e.issued_basal_over e.issued_bolus_over e.issued_square_bolus_over
        e.issued_basal_under e.issued_bolus_under e.issued_square_bolus_under e.itm e.value
        e.pumping_mode e.LAST_ACTION_A v e.POST_FAIL t h
    | sa_c_2_value =>
      exact SYS_0.PCA_Function.i.sa_c_2_value e.alert_stop_start e.basal_overinfusion
        e.basal_underinfusion e.battery_backup e.bolus_overinfusion e.bolus_underinfusion
        e.bolus_withheld e.bubble e.defective_btty e.door_opened e.downstream_occlusion
        e.drug_not_in_library e.empty_res e.hard_limit_violation e.long_pause e.low_battery_warning
        e.low_res e.max_dose_warning e.no_power e.priming_failure e.pump_hpt e.security_fault
        e.square_bolus_overinfusion e.square_bolus_underinfusion e.supply_failure
        e.upstream_occlusion e.voltage_oor e.MAX_DOSE_INFUSED e.iPCA_Assertions
        e.HARD_LIMIT_VIOLATED e.EMPTY_RESERVOIR e.LOW_RESERVOIR e.PUMP_OVERHEATED
        e.UPSTREAM_OCCLUSION e.DOWNSTREAM_OCCLUSION e.AIR_IN_LINE e.DOOR_OPEN e.PRIME_FAIL
        e.DRUG_NOT_IN_LIBRARY e.BATTERY_VOLTAGE e.Defective_Battery_Voltage e.iPCA_Properties
        e.Low_Battery_Voltage e.POWER_VOLTAGE e.Minimum_Power_Voltage e.Maximum_Power_Voltage
        e.Power_Failure_Voltage e.BATTERY_CURRENT e.BASAL_OVER_INFUSION e.BOLUS_OVER_INFUSION
        e.SQUARE_OVER_INFUSION e.BASAL_UNDER_INFUSION e.BOLUS_UNDER_INFUSION e.SQUARE_UNDER_INFUSION
        e.DRUG_IN_LAST_HOUR e.PRESCRIBED_VTBI e.MAX_DRUG_PER_HOUR e.SECURITY_FAULT e.LONG_PAUSE
        e.FIRST_OF_THREE e.Alert_Sequence_Period_s e.issued_max_dose e.alarm_thr
        e.issued_defective_battery e.issued_low_battery e.issued_voltage_oor e.issued_supply_failure
        e.issued_battery_backup e.issued_basal_over e.issued_bolus_over e.issued_square_bolus_over
        e.issued_basal_under e.issued_bolus_under e.issued_square_bolus_under e.itm e.value
        e.pumping_mode e.LAST_ACTION_A v e.BOLUS_WITHHELD e.SOFT_LIMIT e.INPUT_NEEDED t h
    | sec_s =>
      exact SYS_0.PCA_Function.i.sec_s e.SECURITY_FAULT e.iPCA_Assertions t h
    | ha_1 =>
      exact SYS_0.PCA_Function.i.ha_1 e.alert_stop_start e.basal_overinfusion e.basal_underinfusion
        e.battery_backup e.bolus_overinfusion e.bolus_underinfusion e.bolus_withheld e.bubble
        e.defective_btty e.door_opened e.downstream_occlusion e.drug_not_in_library e.empty_res
        e.hard_limit_violation e.long_pause e.low_battery_warning e.low_res e.max_dose_warning
        e.no_power e.priming_failure e.pump_hpt e.security_fault e.square_bolus_overinfusion
        e.square_bolus_underinfusion e.supply_failure e.upstream_occlusion e.voltage_oor
        e.MAX_DOSE_INFUSED e.iPCA_Assertions e.HARD_LIMIT_VIOLATED e.EMPTY_RESERVOIR e.LOW_RESERVOIR
        e.PUMP_OVERHEATED e.UPSTREAM_OCCLUSION e.DOWNSTREAM_OCCLUSION e.AIR_IN_LINE e.DOOR_OPEN
        e.PRIME_FAIL e.DRUG_NOT_IN_LIBRARY e.BATTERY_VOLTAGE e.Defective_Battery_Voltage
        e.iPCA_Properties e.Low_Battery_Voltage e.POWER_VOLTAGE e.Minimum_Power_Voltage
        e.Maximum_Power_Voltage e.Power_Failure_Voltage e.BATTERY_CURRENT e.BASAL_OVER_INFUSION
        e.BOLUS_OVER_INFUSION e.SQUARE_OVER_INFUSION e.BASAL_UNDER_INFUSION e.BOLUS_UNDER_INFUSION
        e.SQUARE_UNDER_INFUSION e.DRUG_IN_LAST_HOUR e.PRESCRIBED_VTBI e.MAX_DRUG_PER_HOUR
        e.SECURITY_FAULT e.LONG_PAUSE e.FIRST_OF_THREE e.Alert_Sequence_Period_s e.issued_max_dose
        e.alarm_thr e.issued_defective_battery e.issued_low_battery e.issued_voltage_oor
        e.issued_supply_failure e.issued_battery_backup e.issued_basal_over e.issued_bolus_over
        e.issued_square_bolus_over e.issued_basal_under e.issued_bolus_under
        e.issued_square_bolus_under e.itm e.value e.pumping_mode e.LAST_ACTION_A e.TM_FAIL
        e.RAM_FAIL e.ROM_FAIL e.CPU_FAIL t h
    | ha_2 =>
      exact SYS_0.PCA_Function.i.ha_2 e.TM_FAIL e.iPCA_Assertions e.RAM_FAIL e.ROM_FAIL e.CPU_FAIL
        e.PUMP_OVERHEATED e.BATTERY_VOLTAGE e.Defective_Battery_Voltage e.iPCA_Properties
        e.POWER_VOLTAGE e.Minimum_Power_Voltage e.Maximum_Power_Voltage e.FIRST_OF_THREE
        e.Alert_Sequence_Period_s e.AIR_IN_LINE e.UPSTREAM_OCCLUSION e.DOWNSTREAM_OCCLUSION
        e.EMPTY_RESERVOIR t h

/-- **`PCA_Function.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem PCA_Function_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.PCA_Function_i

/-! ## Operation_Process.i -/

namespace SYS.Operation_Process_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Operation_Process.i's features, as its obligations bind them. -/
structure Env where
  confirm_soft_limit_exception : Occurrence
  drug_not_in_library : Occurrence
  reject_soft_limit_exception : Occurrence
  the_drug_record : Occurrence
  myRx : KerML.Root.Element
  vtbi : KerML.Root.Element
  prescription_checker : Occurrence
  myDrugRecord : KerML.Root.Element
  vtbi_lower_hard : KerML.Root.Element
  vtbi_upper_hard : KerML.Root.Element
  basal_flow_rate : KerML.Root.Element
  basal_rate_lower_hard : KerML.Root.Element
  basal_rate_upper_hard : KerML.Root.Element
  patient_bolus_rate : KerML.Root.Element
  patient_bolus_rate_upper_hard : KerML.Root.Element
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RxOKAY : KerML.Root.Element
  code : KerML.Root.Element
  drug_name : KerML.Root.Element
  name : KerML.Root.Element
  concentration : KerML.Root.Element
  CLINICIAN_APPROVED_SOFT_LIMIT : KerML.Root.Element
  vtbi_lower_soft : KerML.Root.Element
  vtbi_upper_soft : KerML.Root.Element
  basal_rate_lower_soft : KerML.Root.Element
  basal_rate_upper_soft : KerML.Root.Element
  patient_bolus_rate_upper_soft : KerML.Root.Element
  SQUARE_BOLUS_RATE : KerML.Root.Element
  square_bolus_rate_typical : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  max_drug_per_hour : KerML.Root.Element
  BASAL_RATE : KerML.Root.Element
  PRESCRIBED_VTBI : KerML.Root.Element
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  minimum_time_between_bolus : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  prescription : Occurrence
  DRUG_CODE : KerML.Root.Element
  Drug_Library_Size : KerML.Root.Element
  iPCA_Properties : Occurrence
  DRUG_LIBRARY : KerML.Root.Element
  records : KerML.Root.Element
  PATIENT_PRESCRIPTION : KerML.Root.Element
  get_drug_record : Occurrence
  load_drug_library : Occurrence
  dl : KerML.Root.Element
  drug_library : Occurrence
  DRUG_NOT_IN_LIBRARY : KerML.Root.Element
  dc : KerML.Root.Element
  k : KerML.Root.Element
  tdr : Occurrence
  begin_priming : Occurrence
  check_prescription : Occurrence
  display_message : Occurrence
  empty_reservoir : Occurrence
  low_reservoir : Occurrence
  prescription_okay : Occurrence
  PRIME_FAIL : KerML.Root.Element
  NEW_EVENT_RECORD : KerML.Root.Element
  log_event : Occurrence
  LONG_PAUSE : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `operation_threads.prescription_checker.get_drug_record to drug_library.get_drug_record` -/
  | gdr_value
  /-- `drug_library.the_drug_record to operation_threads.prescription_checker.the_drug_record` -/
  | tdr
  /-- `drug_library.no_drug_found to operation_threads.prescription_checker.drug_not_in_library` -/
  | ndf_2
  /-- `operation_threads.boss.log_event to event_logger.log_event` -/
  | le_value

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .gdr_value => Set Item
  | .tdr => Unit
  | .ndf_2 => Unit
  | .le_value => Set Item

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .gdr_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.prescription_checker e.myRx e.vtbi condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow))))))) →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.HARD_LIMIT_VIOLATED condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.code condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.drug_name condNow) (GetIn e.prescription_checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.concentration condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.prescription_checker e.myRx e.vtbi condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.prescription_checker e.myRx e.vtbi condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn e.prescription_checker e.myRx e.vtbi condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))) →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn
    e.prescription_checker e.myRx e.patient_bolus_rate condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn
    e.prescription_checker e.myRx e.max_drug_per_hour condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PRESCRIBED_VTBI condNow) (GetIn e.prescription_checker e.myRx e.vtbi condNow))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.prescription_checker e.myRx e.minimum_time_between_bolus condNow))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow →
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.the_drug_record
    e.itm) e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow →
    Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get
    e.iPCA_Properties e.Drug_Library_Size condNow))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.confirm_soft_limit_exception) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get
    e.iPCA_Assertions e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show Set Item from val)
    (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))))))
  | .tdr, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.drug_library e.dl condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow) → ∀ (j : ℕ), Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.drug_library e.dl) e.records) e.code) condNow) j) (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) j)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size condNow)))
    (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions
    e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE
    condNow))) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.dc condNow))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.k condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library) condNow →
    Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow)) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record)
    condNow → Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties
    e.Drug_Library_Size condNow) (500 : Set Item)) (Assert.DSLEq.eq (interpValAt (featureAccess
    (featureAccess (featureAccess e.tdr e.itm) e.value) e.code).valueAt condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow))))))))
  | .ndf_2, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.drug_library e.dl condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow) → ∀ (j : ℕ), Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.drug_library e.dl) e.records) e.code) condNow) j) (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) j)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size condNow)))
    (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions
    e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE
    condNow))) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.DRUG_NOT_IN_LIBRARY condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.dc condNow))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.drug_library e.k condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library) condNow →
    Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow)) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record)
    condNow → Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties
    e.Drug_Library_Size condNow) (500 : Set Item)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size condNow)))
    (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions
    e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE
    condNow))))))))))
  | .le_value, val => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (show Set Item from val)
    (Get e.iPCA_Assertions e.NEW_EVENT_RECORD condNow)))))))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .gdr_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .tdr, _ => fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.tdr e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)
  | .ndf_2, _ => fun condNow =>
    Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get
    e.iPCA_Properties e.Drug_Library_Size condNow))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow)))
  | .le_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (Get e.iPCA_Assertions e.NEW_EVENT_RECORD condNow)

/-- `Operation_Process.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Operation_Process.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | gdr_value =>
      exact SYS_0.Operation_Process.i.gdr_value e.confirm_soft_limit_exception e.drug_not_in_library
        e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi e.prescription_checker
        e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate e.basal_rate_lower_hard
        e.basal_rate_upper_hard e.patient_bolus_rate e.patient_bolus_rate_upper_hard
        e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code e.drug_name e.name e.concentration
        e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft e.vtbi_upper_soft e.basal_rate_lower_soft
        e.basal_rate_upper_soft e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE
        e.square_bolus_rate_typical e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour
        e.BASAL_RATE e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus
        e.itm e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties
        e.DRUG_LIBRARY e.records e.PATIENT_PRESCRIPTION v t h
    | tdr =>
      exact SYS_0.Operation_Process.i.tdr e.get_drug_record e.load_drug_library e.dl e.drug_library
        e.DRUG_LIBRARY e.iPCA_Assertions e.records e.code e.Drug_Library_Size e.iPCA_Properties
        e.DRUG_CODE e.DRUG_NOT_IN_LIBRARY e.dc e.k e.itm e.value e.tdr t h
    | ndf_2 =>
      exact SYS_0.Operation_Process.i.ndf_2 e.get_drug_record e.load_drug_library e.dl e.drug_library
        e.DRUG_LIBRARY e.iPCA_Assertions e.records e.code e.Drug_Library_Size e.iPCA_Properties
        e.DRUG_CODE e.DRUG_NOT_IN_LIBRARY e.dc e.k e.itm e.value t h
    | le_value =>
      exact SYS_0.Operation_Process.i.le_value e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR v t h

/-- **`Operation_Process.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Operation_Process_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Operation_Process_i

/-! ## Operation_Thread_Group.i -/

namespace SYS.Operation_Thread_Group_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Operation_Thread_Group.i's features, as its obligations bind them, and their assumptions (every obligation's `A`), which hold at every instant. -/
structure Env where
  begin_priming : Occurrence
  check_prescription : Occurrence
  display_message : Occurrence
  empty_reservoir : Occurrence
  low_reservoir : Occurrence
  prescription_okay : Occurrence
  PRIME_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  NEW_EVENT_RECORD : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  log_event : Occurrence
  LONG_PAUSE : KerML.Root.Element
  RxOKAY : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element
  PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop
  patient_button_request : Occurrence
  PATIENT_BUTTON_REQUEST : KerML.Root.Element
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  last_patient_bolus : KerML.Root.Element
  patient_bolus_checker : Occurrence
  LAST_PATIENT_BOLUS : KerML.Root.Element
  minimum_time_between_bolus : Occurrence
  bolus_allowed : KerML.Root.Element
  vtbi : Occurrence
  PRESCRIBED_VTBI : KerML.Root.Element
  max_drug_per_hour : Occurrence
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  drug_in_last_hour : Occurrence
  DRUG_IN_LAST_HOUR : KerML.Root.Element
  at_max_drug_per_hour : Occurrence
  begin_infusion : Occurrence
  patient_request_not_too_soon : Occurrence
  la : KerML.Root.Element
  rate_controller : Occurrence
  LAST_ACTION_A : KerML.Root.Element
  square_duration : KerML.Root.Element
  SQUARE_BOLUS_DURATION : KerML.Root.Element
  Samples_Per_Hour : KerML.Root.Element
  iPCA_Properties : Occurrence
  Period : ℝ
  INFUSION_RATE : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  patient_bolus_rate : Occurrence
  SQUARE_BOLUS_RATE : KerML.Root.Element
  square_bolus_rate : Occurrence
  BASAL_RATE : KerML.Root.Element
  basal_rate : Occurrence
  Prime_Rate : KerML.Root.Element
  Max_Rate : KerML.Root.Element
  Maximum_Bolus_Duration : KerML.Root.Element
  KVO_Rate : KerML.Root.Element
  volume : KerML.Root.Element
  reservoir_tracker : Occurrence
  Low_Reservoir_Volume : KerML.Root.Element
  Empty_Reservoir_Volume : KerML.Root.Element
  num_samples : KerML.Root.Element
  upstream_flow_rate : Occurrence
  UPSTREAM_FLOW_RATE : KerML.Root.Element
  PCA_Period : KerML.Root.Element
  infusion_flow_rate : Occurrence
  total : KerML.Root.Element
  max_drug_watcher : Occurrence
  MAX_DOSE_INFUSED : KerML.Root.Element
  Near_Max_Drug_Per_Hour_Factor : KerML.Root.Element
  confirm_soft_limit_exception : Occurrence
  drug_not_in_library : Occurrence
  reject_soft_limit_exception : Occurrence
  the_drug_record : Occurrence
  myRx : KerML.Root.Element
  vtbi_feature : KerML.Root.Element
  prescription_checker : Occurrence
  myDrugRecord : KerML.Root.Element
  vtbi_lower_hard : KerML.Root.Element
  vtbi_upper_hard : KerML.Root.Element
  basal_flow_rate : KerML.Root.Element
  basal_rate_lower_hard : KerML.Root.Element
  basal_rate_upper_hard : KerML.Root.Element
  patient_bolus_rate_feature : KerML.Root.Element
  patient_bolus_rate_upper_hard : KerML.Root.Element
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  code : KerML.Root.Element
  drug_name : KerML.Root.Element
  name : KerML.Root.Element
  concentration : KerML.Root.Element
  CLINICIAN_APPROVED_SOFT_LIMIT : KerML.Root.Element
  vtbi_lower_soft : KerML.Root.Element
  vtbi_upper_soft : KerML.Root.Element
  basal_rate_lower_soft : KerML.Root.Element
  basal_rate_upper_soft : KerML.Root.Element
  patient_bolus_rate_upper_soft : KerML.Root.Element
  square_bolus_rate_typical : KerML.Root.Element
  max_drug_per_hour_feature : KerML.Root.Element
  minimum_time_between_bolus_feature : KerML.Root.Element
  prescription : Occurrence
  DRUG_CODE : KerML.Root.Element
  Drug_Library_Size : KerML.Root.Element
  DRUG_LIBRARY : KerML.Root.Element
  records : KerML.Root.Element
  PATIENT_PRESCRIPTION : KerML.Root.Element
  assume : ∀ condNow : Time,
    (∀ (x : Time), Assert.DSLAnd.conj (PATIENT_REQUEST_NOT_TOO_SOON x → Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem) (Assert.DSLNot.neg (∃
    (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Assertions PATIENT_BUTTON_REQUEST x) trueItem) (Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t)))) → PATIENT_REQUEST_NOT_TOO_SOON x))

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `boss.begin_infusion to rate_controller.begin_infusion` -/
  | bi
  /-- `patient_bolus_checker.patient_request_not_too_soon to rate_controller.patient_request_not_too_soon` -/
  | rcprnts
  /-- `rate_controller.Pumping_Mode to bolus_authorizer.pumping_mode` -/
  | bapm_value
  /-- `boss.long_pause to reauthenticator.long_pause` -/
  | relp
  /-- `reservoir_tracker.low_reservoir to boss.low_reservoir` -/
  | blr
  /-- `reservoir_tracker.empty_reservoir to boss.empty_reservoir` -/
  | ber
  /-- `max_drug_watcher.at_max_drug_per_hour to rate_controller.at_max_drug_per_hour` -/
  | pom
  /-- `rate_controller.infusion_flow_rate to max_drug_watcher.infusion_flow_rate` -/
  | ifl_value
  /-- `prescription_checker.max_drug_per_hour to max_drug_watcher.max_drug_per_hour` -/
  | mdh_value
  /-- `prescription_checker.patient_bolus_rate to rate_controller.patient_bolus_rate` -/
  | pbr_value
  /-- `prescription_checker.square_bolus_rate to rate_controller.square_bolus_rate` -/
  | sbr_value
  /-- `prescription_checker.basal_rate to rate_controller.basal_rate` -/
  | bar_value
  /-- `prescription_checker.vtbi to rate_controller.vtbi` -/
  | vtb_value
  /-- `prescription_checker.minimum_time_between_bolus to rate_controller.minimum_time_between_bolus` -/
  | mtbr_value
  /-- `prescription_checker.minimum_time_between_bolus to patient_bolus_checker.minimum_time_between_bolus` -/
  | mtbb_value
  /-- `prescription_checker.vtbi to patient_bolus_checker.vtbi` -/
  | pvt_value
  /-- `prescription_checker.max_drug_per_hour to patient_bolus_checker.max_drug_per_hour` -/
  | pmd_value
  /-- `max_drug_watcher.drug_in_last_hour to patient_bolus_checker.drug_in_last_hour` -/
  | dlh_value
  /-- `prescription_checker.prescription_okay to boss.prescription_okay` -/
  | rxok

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .bi => Unit
  | .rcprnts => Unit
  | .bapm_value => Set Item
  | .relp => Unit
  | .blr => Unit
  | .ber => Unit
  | .pom => Unit
  | .ifl_value => ℝ
  | .mdh_value => ℝ
  | .pbr_value => ℝ
  | .sbr_value => ℝ
  | .bar_value => ℝ
  | .vtb_value => ℝ
  | .mtbr_value => ℝ
  | .mtbb_value => ℝ
  | .pvt_value => ℝ
  | .pmd_value => ℝ
  | .dlh_value => ℝ
  | .rxok => Unit

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .bi, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem))))))
  | .rcprnts, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.patient_bolus_checker e.last_patient_bolus condNow)
    (Get e.iPCA_Assertions e.LAST_PATIENT_BOLUS condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get e.patient_bolus_checker
    e.MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get e.patient_bolus_checker e.bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value
    condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR
    condNow))) (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLNot.neg
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get
    e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow)))))))))))))
  | .bapm_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show Set
    Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then enumItem
    "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem
    "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")))))))))))))))))))
  | .relp, _ => fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NEW_EVENT_RECORD condNow) (GetIn e.log_event e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {e.display_message} (180.0 : ℝ) condNow)
    (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.prescription_okay) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow →
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem))))))
  | .blr, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LOW_RESERVOIR condNow) trueItem)))))))
  | .ber, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem ↔
    Assert.DSLLt.lt (realOf (Get e.reservoir_tracker e.volume condNow)) (realOf (Get
    e.iPCA_Properties e.Low_Reservoir_Volume condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem ↔ Assert.DSLLt.lt (realOf (Get
    e.reservoir_tracker e.volume condNow)) (realOf (Get e.iPCA_Properties e.Empty_Reservoir_Volume
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.reservoir_tracker
    e.num_samples condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.upstream_flow_rate
    e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.UPSTREAM_FLOW_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.PCA_Period condNow)) (5e-3 : ℝ))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Low_Reservoir_Volume
    condNow)) (1e-6 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Empty_Reservoir_Volume condNow)) (5e-7 : ℝ)) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.EMPTY_RESERVOIR condNow) trueItem)))))))
  | .pom, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow))
    ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow)) (realOf (Get
    e.max_drug_watcher e.total condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.max_drug_watcher e.num_samples
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller
    e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Near_Max_Drug_Per_Hour_Factor condNow)) (0.95 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow) (3600 : Set Item)) (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i))))))))))
  | .ifl_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.rate_controller
    e.square_duration condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.begin_infusion) condNow → Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_request_not_too_soon) condNow → e.PATIENT_REQUEST_NOT_TOO_SOON
    condNow) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow →
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller
    e.PATIENT_BOLUS_RATE condNow) (GetIn e.patient_bolus_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.rate_controller e.BASAL_RATE condNow) (GetIn e.basal_rate e.itm e.value condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.rate_controller e.PRESCRIBED_VTBI condNow) (GetIn
    e.vtbi e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.square_bolus_rate e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm
    e.value condNow)) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus
    e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Prime_Rate condNow)) (1 /
    6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) (1 / 6000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Maximum_Bolus_Duration condNow)) (21600 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf
    (Get e.iPCA_Properties e.KVO_Rate condNow)) (1 / 3600000000 : ℝ)) (Assert.DSLEq.eq (show ℝ from
    val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "KVOcommand"))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if Assert.DSLEq.eq
    (Get e.rate_controller e.la condNow) (enumItem "LastAction" "PatientButton") then if
    Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get
    e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate condNow))
    then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf (Get e.rate_controller
    e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get e.rate_controller
    e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties e.Max_Rate
    condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow))))))))))))))))))))
  | .mdh_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)))))))))))
  | .pbr_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)))))))))))
  | .sbr_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow)))))))))))
  | .bar_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)))))))))))
  | .vtb_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))))))))))
  | .mtbr_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))))))))))
  | .mtbb_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))))))))))
  | .pvt_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))))))))))
  | .pmd_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (show ℝ from val) (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)))))))))))
  | .dlh_value, val => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow))
    ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) ((fun (condNow : Time) => realOf (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow)) (realOf (Get
    e.max_drug_watcher e.total condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ | i ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator (fun (i : ℕ) => (fun
    (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow)) (ago e.Period
    condNow i)) i) → Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get e.max_drug_watcher e.num_samples
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller
    e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) ((fun (condNow : Time) => realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Near_Max_Drug_Per_Hour_Factor condNow)) (0.95 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Properties e.Samples_Per_Hour condNow) (3600 : Set Item)) (Assert.DSLEq.eq (show ℝ from
    val) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow)))))))))))
  | .rxok, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.code condNow) (GetIn
    e.prescription_checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.prescription_checker e.myRx e.drug_name condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.concentration condNow) (GetIn e.prescription_checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx
    e.code condNow) (GetIn e.prescription_checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.prescription_checker e.myRx e.drug_name condNow)
    (GetIn e.prescription_checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.prescription_checker e.myRx e.concentration condNow) (GetIn e.prescription_checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.prescription_checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.prescription_checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.prescription_checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.prescription_checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.prescription_checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.prescription_checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.prescription_checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.prescription_checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.prescription_checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.prescription_checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.prescription_checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.prescription_checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm) e.value)
    e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.the_drug_record) condNow → Assert.DSLEq.eq (interpValAt
    (featureAccess (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ),
    Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j + (1 : ℕ))) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.prescription e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_PRESCRIPTION condNow)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)))))))))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .bi, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem
  | .rcprnts, _ => fun condNow =>
    e.PATIENT_REQUEST_NOT_TOO_SOON condNow
  | .bapm_value, val => fun condNow =>
    Assert.DSLEq.eq (show Set Item from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming")))
    then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "KVOalarm"))
    (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "TooMuchJuice")))
    then enumItem "PumpingMode" "KVO" else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then
    enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal")
  | .relp, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem
  | .blr, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LOW_RESERVOIR condNow) trueItem
  | .ber, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem
  | .pom, _ => fun condNow =>
    Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (∑' (i : ℕ), {i : ℕ
    | i ∈ Set.Icc (1 : ℕ) (valNat (Get e.iPCA_Properties e.Samples_Per_Hour condNow))}.indicator
    (fun (i : ℕ) => (fun (condNow : Time) => realOf (Get e.iPCA_Assertions e.INFUSION_RATE condNow))
    (ago e.Period condNow i)) i)
  | .ifl_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller
    e.la condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "EndPriming"))) then (0 : ℝ) else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow)
    else if Assert.DSLEq.eq (Get e.rate_controller e.la condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.rate_controller e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.rate_controller e.la condNow)
    (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.rate_controller e.la
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le (realOf (Get
    e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get e.rate_controller e.square_duration
    condNow) + realOf (Get e.rate_controller e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.rate_controller e.PRESCRIBED_VTBI condNow) / realOf (Get
    e.rate_controller e.square_duration condNow) + realOf (Get e.rate_controller e.BASAL_RATE
    condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow) else if Assert.DSLEq.eq (Get
    e.rate_controller e.la condNow) (enumItem "LastAction" "StartPriming") then realOf (Get
    e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get e.rate_controller e.BASAL_RATE
    condNow))
  | .mdh_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow))
  | .pbr_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow))
  | .sbr_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow))
  | .bar_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow))
  | .vtb_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))
  | .mtbr_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow))
  | .mtbb_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS
    condNow))
  | .pvt_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))
  | .pmd_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow))
  | .dlh_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow))
  | .rxok, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem

/-- `Operation_Thread_Group.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Operation_Thread_Group.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | bi =>
      exact SYS_0.Operation_Thread_Group.i.bi e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR t h
    | rcprnts =>
      exact SYS_0.Operation_Thread_Group.i.rcprnts e.PATIENT_REQUEST_NOT_TOO_SOON
        e.patient_button_request e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions
        e.MINIMUM_TIME_BETWEEN_BOLUS e.last_patient_bolus e.patient_bolus_checker
        e.LAST_PATIENT_BOLUS e.itm e.value e.minimum_time_between_bolus e.bolus_allowed e.vtbi
        e.PRESCRIBED_VTBI e.max_drug_per_hour e.MAX_DRUG_PER_HOUR e.drug_in_last_hour
        e.DRUG_IN_LAST_HOUR t (e.assume t) h
    | bapm_value =>
      exact SYS_0.Operation_Thread_Group.i.bapm_value e.PATIENT_REQUEST_NOT_TOO_SOON
        e.at_max_drug_per_hour e.begin_infusion e.patient_request_not_too_soon
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.la
        e.rate_controller e.LAST_ACTION_A e.square_duration e.SQUARE_BOLUS_DURATION e.RxOKAY
        e.Samples_Per_Hour e.iPCA_Properties e.Period e.INFUSION_RATE e.MAX_DRUG_PER_HOUR
        e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate e.SQUARE_BOLUS_RATE
        e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | relp =>
      exact SYS_0.Operation_Thread_Group.i.relp e.begin_priming e.check_prescription e.display_message
        e.empty_reservoir e.low_reservoir e.prescription_okay e.PRIME_FAIL e.iPCA_Assertions
        e.NEW_EVENT_RECORD e.itm e.value e.log_event e.LONG_PAUSE e.RxOKAY e.LOW_RESERVOIR
        e.EMPTY_RESERVOIR t h
    | blr =>
      exact SYS_0.Operation_Thread_Group.i.blr e.LOW_RESERVOIR e.iPCA_Assertions e.volume
        e.reservoir_tracker e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR
        e.Empty_Reservoir_Volume e.num_samples e.itm e.value e.upstream_flow_rate e.Period
        e.UPSTREAM_FLOW_RATE e.PCA_Period t h
    | ber =>
      exact SYS_0.Operation_Thread_Group.i.ber e.LOW_RESERVOIR e.iPCA_Assertions e.volume
        e.reservoir_tracker e.Low_Reservoir_Volume e.iPCA_Properties e.EMPTY_RESERVOIR
        e.Empty_Reservoir_Volume e.num_samples e.itm e.value e.upstream_flow_rate e.Period
        e.UPSTREAM_FLOW_RATE e.PCA_Period t h
    | pom =>
      exact SYS_0.Operation_Thread_Group.i.pom e.itm e.value e.infusion_flow_rate e.Period
        e.INFUSION_RATE e.iPCA_Assertions e.MAX_DRUG_PER_HOUR e.DRUG_IN_LAST_HOUR e.total
        e.max_drug_watcher e.Samples_Per_Hour e.iPCA_Properties e.MAX_DOSE_INFUSED e.num_samples
        e.la e.rate_controller e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.square_duration e.Prime_Rate e.max_drug_per_hour
        e.Near_Max_Drug_Per_Hour_Factor t h
    | ifl_value =>
      exact SYS_0.Operation_Thread_Group.i.ifl_value e.PATIENT_REQUEST_NOT_TOO_SOON
        e.at_max_drug_per_hour e.begin_infusion e.patient_request_not_too_soon
        e.PATIENT_BUTTON_REQUEST e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS e.la
        e.rate_controller e.LAST_ACTION_A e.square_duration e.SQUARE_BOLUS_DURATION e.RxOKAY
        e.Samples_Per_Hour e.iPCA_Properties e.Period e.INFUSION_RATE e.MAX_DRUG_PER_HOUR
        e.PATIENT_BOLUS_RATE e.itm e.value e.patient_bolus_rate e.SQUARE_BOLUS_RATE
        e.square_bolus_rate e.BASAL_RATE e.basal_rate e.PRESCRIBED_VTBI e.vtbi
        e.minimum_time_between_bolus e.Prime_Rate e.Max_Rate e.Maximum_Bolus_Duration e.KVO_Rate v t
        (e.assume t) h
    | mdh_value =>
      exact SYS_0.Operation_Thread_Group.i.mdh_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | pbr_value =>
      exact SYS_0.Operation_Thread_Group.i.pbr_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | sbr_value =>
      exact SYS_0.Operation_Thread_Group.i.sbr_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | bar_value =>
      exact SYS_0.Operation_Thread_Group.i.bar_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | vtb_value =>
      exact SYS_0.Operation_Thread_Group.i.vtb_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | mtbr_value =>
      exact SYS_0.Operation_Thread_Group.i.mtbr_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | mtbb_value =>
      exact SYS_0.Operation_Thread_Group.i.mtbb_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | pvt_value =>
      exact SYS_0.Operation_Thread_Group.i.pvt_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | pmd_value =>
      exact SYS_0.Operation_Thread_Group.i.pmd_value e.confirm_soft_limit_exception
        e.drug_not_in_library e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature
        e.prescription_checker e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate
        e.basal_rate_lower_hard e.basal_rate_upper_hard e.patient_bolus_rate_feature
        e.patient_bolus_rate_upper_hard e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code
        e.drug_name e.name e.concentration e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft
        e.vtbi_upper_soft e.basal_rate_lower_soft e.basal_rate_upper_soft
        e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE e.square_bolus_rate_typical
        e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR e.max_drug_per_hour_feature e.BASAL_RATE
        e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS e.minimum_time_between_bolus_feature e.itm
        e.value e.prescription e.DRUG_CODE e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY
        e.records e.PATIENT_PRESCRIPTION v t h
    | dlh_value =>
      exact SYS_0.Operation_Thread_Group.i.dlh_value e.itm e.value e.infusion_flow_rate e.Period
        e.INFUSION_RATE e.iPCA_Assertions e.MAX_DRUG_PER_HOUR e.DRUG_IN_LAST_HOUR e.total
        e.max_drug_watcher e.Samples_Per_Hour e.iPCA_Properties e.MAX_DOSE_INFUSED e.num_samples
        e.la e.rate_controller e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.square_duration e.Prime_Rate e.max_drug_per_hour
        e.Near_Max_Drug_Per_Hour_Factor v t h
    | rxok =>
      exact SYS_0.Operation_Thread_Group.i.rxok e.confirm_soft_limit_exception e.drug_not_in_library
        e.reject_soft_limit_exception e.the_drug_record e.myRx e.vtbi_feature e.prescription_checker
        e.myDrugRecord e.vtbi_lower_hard e.vtbi_upper_hard e.basal_flow_rate e.basal_rate_lower_hard
        e.basal_rate_upper_hard e.patient_bolus_rate_feature e.patient_bolus_rate_upper_hard
        e.HARD_LIMIT_VIOLATED e.iPCA_Assertions e.RxOKAY e.code e.drug_name e.name e.concentration
        e.CLINICIAN_APPROVED_SOFT_LIMIT e.vtbi_lower_soft e.vtbi_upper_soft e.basal_rate_lower_soft
        e.basal_rate_upper_soft e.patient_bolus_rate_upper_soft e.SQUARE_BOLUS_RATE
        e.square_bolus_rate_typical e.PATIENT_BOLUS_RATE e.MAX_DRUG_PER_HOUR
        e.max_drug_per_hour_feature e.BASAL_RATE e.PRESCRIBED_VTBI e.MINIMUM_TIME_BETWEEN_BOLUS
        e.minimum_time_between_bolus_feature e.itm e.value e.prescription e.DRUG_CODE
        e.Drug_Library_Size e.iPCA_Properties e.DRUG_LIBRARY e.records e.PATIENT_PRESCRIPTION t h

/-- **`Operation_Thread_Group.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Operation_Thread_Group_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Operation_Thread_Group_i

/-! ## Power.i -/

namespace SYS.Power_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Power.i's features, as its obligations bind them. -/
structure Env where
  BATTERY_VOLTAGE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  BATTERY_CURRENT : KerML.Root.Element
  POWER_VOLTAGE : KerML.Root.Element

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `btty.Battery_Voltage to pwr.Battery_Voltage` -/
  | bv_value
  /-- `btty.Battery_Current to pwr.Battery_Current` -/
  | bc_value
  /-- `vcc.power_voltage to pwr.Power_Voltage` -/
  | psv_value

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .bv_value => ℝ
  | .bc_value => ℝ
  | .psv_value => ℝ

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .bv_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
  | .bc_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))
  | .psv_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .bv_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
  | .bc_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.BATTERY_CURRENT condNow))
  | .psv_value, val => fun condNow =>
    Assert.DSLEq.eq (show ℝ from val) (realOf (Get e.iPCA_Assertions e.POWER_VOLTAGE condNow))

/-- `Power.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `Power.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | bv_value =>
      exact SYS_0.Power.i.bv_value v e.BATTERY_VOLTAGE e.iPCA_Assertions t h
    | bc_value =>
      exact SYS_0.Power.i.bc_value v e.BATTERY_CURRENT e.iPCA_Assertions t h
    | psv_value =>
      exact SYS_0.Power.i.psv_value v e.POWER_VOLTAGE e.iPCA_Assertions t h

/-- **`Power.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem Power_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.Power_i

/-! ## iPCA_Safety.i -/

namespace SYS.iPCA_Safety_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- iPCA_Safety.i's features, as its obligations bind them. -/
structure Env where
  POST_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  TM_FAIL : KerML.Root.Element

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `error_detect.illuminate to led.illuminate` -/
  | i

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .i => Unit

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .i, _ => fun condNow =>
    (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.TM_FAIL t) trueItem))))))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .i, _ => fun condNow =>
    ∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLe.le t condNow) (Assert.DSLOr.disj (Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.POST_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RAM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.ROM_FAIL t) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CPU_FAIL t) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL t)
    trueItem)))))

/-- `iPCA_Safety.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `iPCA_Safety.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | i =>
      exact SYS_0.iPCA_Safety.i.i e.POST_FAIL e.iPCA_Assertions e.RAM_FAIL e.ROM_FAIL e.CPU_FAIL
        e.TM_FAIL t h

/-- **`iPCA_Safety.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem iPCA_Safety_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.iPCA_Safety_i

/-! ## PCA_Alarm_Process.i -/

namespace SYS.PCA_Alarm_Process_i

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- PCA_Alarm_Process.i's features, as its obligations bind them. -/
structure Env where
  BASAL_OVER_INFUSION : KerML.Root.Element
  iPCA_Assertions : Occurrence
  last_mode : KerML.Root.Element
  flow_rate : Occurrence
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
  one_before : KerML.Root.Element
  sequences : Occurrence
  FIRST_OF_THREE : KerML.Root.Element
  Alert_Sequence_Period_s : KerML.Root.Element

/-- Its connections with a VC (one whose target end asserts nothing is trivially true). -/
inductive Conn
  /-- `flow_rate.basal_overinfusion to alarm_thr.basal_overinfusion` -/
  | baso
  /-- `flow_rate.bolus_overinfusion to alarm_thr.bolus_overinfusion` -/
  | bolo
  /-- `flow_rate.square_bolus_overinfusion to alarm_thr.square_bolus_overinfusion` -/
  | sbo
  /-- `flow_rate.basal_underinfusion to alarm_thr.basal_underinfusion` -/
  | basu
  /-- `flow_rate.bolus_underinfusion to alarm_thr.bolus_underinfusion` -/
  | bolu
  /-- `flow_rate.square_bolus_underinfusion to alarm_thr.square_bolus_underinfusion` -/
  | sbu
  /-- `sequences.alert_stop_start to alarm_thr.alert_stop_start` -/
  | sqs

/-- The type of the value each connection carries (`Unit` for an event or a guaranty). -/
def Val : Conn → Type
  | .baso => Unit
  | .bolo => Unit
  | .sbo => Unit
  | .basu => Unit
  | .bolu => Unit
  | .sbu => Unit
  | .sqs => Unit

/-- Each connection's source end's assertion (its theorem's `P`). -/
def source (e : Env) : (k : Conn) → Val k → Condition
  | .baso, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .bolo, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .sbo, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .basu, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .bolu, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .sbu, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s
    (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get
    e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BASAL_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Basal")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀
    (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) + (2 : ℕ)) →
    Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow) - (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.BOLUS_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Patient_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))))) (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) + (realOf (Get
    e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate
    e.last_setting condNow) * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance
    condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate e.last_setting condNow) * ↑(valNat
    (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))))))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem ↔
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.last_mode condNow) (enumItem
    "PumpingMode" "Patient_Bolus")) (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE
    condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow))
    (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago
    e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ),
    Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) +
    (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED
    condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)
    - (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get
    e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))))) (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt
    s (valNat (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) + (1 : ℕ)) →
    Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow)
    (ago e.Period condNow (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq
    ((fun (condNow : Time) => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s +
    (0 : ℕ)))) (realOf (Get e.flow_rate e.last_setting condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le ((fun (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago
    e.Period condNow (0 : ℕ))) (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow)))
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ))
    (realOf (Get e.flow_rate e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.flow_rate e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus"))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj
    (Assert.DSLEq.eq ((fun (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow
    (s + (0 : ℕ)))) (Get e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time)
    => realOf (Get e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf
    (Get e.flow_rate e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get
    e.iPCA_Properties e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt (realOf
    (Get e.flow_rate e.last_setting condNow) + (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow :
    Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ))))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) + (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance
    condNow) + realOf (Get e.flow_rate e.last_setting condNow) * realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow))) ((fun (condNow : Time) => realOf (Get e.flow_rate
    e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLLt.lt (realOf (Get e.flow_rate
    e.last_setting condNow) * ↑(valNat (Get e.iPCA_Properties e.Free_Flow_Factor condNow))) ((fun
    (condNow : Time) => realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow
    (0 : ℕ)))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_UNDER_INFUSION condNow) trueItem ↔ Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.last_mode condNow) (enumItem "PumpingMode" "Clinician_Bolus")) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun
    (condNow : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Clinician_Bolus_Flow_Periods condNow) + (2 : ℕ)) → Assert.DSLLt.lt ((fun (condNow : Time) =>
    realOf (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get
    e.flow_rate e.last_setting condNow) - (realOf (Get e.iPCA_Properties
    e.Commanded_Drug_Flow_Rate_Tolerance condNow) + realOf (Get e.flow_rate e.last_setting condNow)
    * realOf (Get e.iPCA_Properties e.Measured_Drug_Flow_Rate_Tolerance condNow)))))
    (Assert.DSLAnd.conj (∀ (s : ℕ), Assert.DSLLt.lt s (valNat (Get e.iPCA_Properties
    e.Flow_Settling_Periods condNow) + (1 : ℕ)) → Assert.DSLAnd.conj (Assert.DSLEq.eq ((fun (condNow
    : Time) => Get e.flow_rate e.MODE condNow) (ago e.Period condNow (s + (0 : ℕ)))) (Get
    e.flow_rate e.last_mode condNow)) (Assert.DSLEq.eq ((fun (condNow : Time) => realOf (Get
    e.flow_rate e.SETTING condNow)) (ago e.Period condNow (s + (0 : ℕ)))) (realOf (Get e.flow_rate
    e.last_setting condNow)))) (Assert.DSLAnd.conj (Assert.DSLLe.le ((fun (condNow : Time) => realOf
    (Get e.flow_rate e.MEASURED condNow)) (ago e.Period condNow (0 : ℕ))) (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Properties e.Least_Measured_Flow_Rate condNow) * (2 : ℝ)) (realOf (Get e.flow_rate
    e.last_setting condNow))))))) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : ℕ) (realOf (Get
    e.flow_rate e.SETTING condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) (GetIn e.downstream_flow_rate e.itm e.value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow) (GetIn e.infusion_flow_rate e.itm e.value
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) (GetIn
    e.pumping_mode e.itm e.value condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_settled condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_over condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0 : Set Item) (Get
    e.flow_rate e.num_under condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate
    e.MEASURED condNow) ((fun (condNow : Time) => Get e.flow_rate e.MEASURED condNow) (ago e.Period
    condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.SETTING condNow)
    ((fun (condNow : Time) => Get e.flow_rate e.SETTING condNow) (ago e.Period condNow (0 : ℕ))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.flow_rate e.MODE condNow) ((fun (condNow : Time) =>
    Get e.flow_rate e.MODE condNow) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.infusion_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming"))) then (0 : ℝ) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "KVOcommand")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "TooMuchJuice"))) then realOf (Get e.iPCA_Properties e.KVO_Rate condNow) else if
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then if Assert.DSLLe.le (realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE
    condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf (Get e.iPCA_Properties
    e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) + realOf
    (Get e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate
    condNow) else if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "ResumeSquareBolus")) then if Assert.DSLLe.le
    (realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow) / realOf (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_DURATION condNow) + realOf (Get e.iPCA_Assertions e.BASAL_RATE condNow)) (realOf
    (Get e.iPCA_Properties e.Max_Rate condNow)) then realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow) / realOf (Get e.iPCA_Assertions e.SQUARE_BOLUS_DURATION condNow) + realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) else realOf (Get e.iPCA_Properties e.Max_Rate condNow)
    else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then realOf (Get e.iPCA_Properties e.Prime_Rate condNow) else realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)) (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn e.downstream_flow_rate e.itm e.value condNow)) ((fun (condNow :
    Time) => realOf (Get e.iPCA_Assertions e.MEASURED_FLOW_RATE condNow)) (ago e.Period condNow
    (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow)
    ((fun (condNow : Time) => if Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LAST_ACTION_A condNow) (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode"
    "KVO" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow) (enumItem
    "LastAction" "StartSquareBolus")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A
    condNow) (enumItem "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode"
    "Clinician_Bolus" else if Assert.DSLEq.eq (Get e.iPCA_Assertions e.LAST_ACTION_A condNow)
    (enumItem "LastAction" "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem
    "PumpingMode" "Basal") (ago e.Period condNow (0 : ℕ)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (realOf (Get e.iPCA_Properties e.Commanded_Drug_Flow_Rate_Tolerance condNow)) (1 /
    7200000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Measured_Drug_Flow_Rate_Tolerance condNow)) (1e-2 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Basal_Flow_Periods condNow) (60000 : Set Item)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Properties e.Flow_Settling_Periods condNow) (200 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Free_Flow_Factor condNow) (2 : Set
    Item)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.iPCA_Properties
    e.Least_Measured_Flow_Rate condNow)) (1 / 36000000000 : ℝ)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.iPCA_Properties e.Patient_Bolus_Flow_Periods condNow) (2000 : Set Item))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Properties e.Clinician_Bolus_Flow_Periods
    condNow) (12000 : Set Item)) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION
    condNow) trueItem)))))))))))))))))))))))))))
  | .sqs, _ => fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get e.sequences e.one_before condNow)) (realOf (Get
    e.iPCA_Assertions e.FIRST_OF_THREE condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get
    e.iPCA_Properties e.Alert_Sequence_Period_s condNow)) (600.0 : ℝ)) (Assert.DSLLe.le (seconds
    condNow - realOf (Get e.iPCA_Assertions e.FIRST_OF_THREE condNow)) (realOf (Get
    e.iPCA_Properties e.Alert_Sequence_Period_s condNow))))

/-- Each connection's target end's assertion (its theorem's `Q`). -/
def target (e : Env) : (k : Conn) → Val k → Condition
  | .baso, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow) trueItem
  | .bolo, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION condNow) trueItem
  | .sbo, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_OVER_INFUSION condNow) trueItem
  | .basu, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_UNDER_INFUSION condNow) trueItem
  | .bolu, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_UNDER_INFUSION condNow) trueItem
  | .sbu, _ => fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_UNDER_INFUSION condNow) trueItem
  | .sqs, _ => fun condNow =>
    Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions e.FIRST_OF_THREE condNow))
    (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow))

/-- `PCA_Alarm_Process.i` as `PO.Composite` sees it. -/
def composite (e : Env) : Composite where
  Conn := Conn
  Val := Val
  source := source e
  target := target e

/-- `PCA_Alarm_Process.i`'s VCs hold (`SYS_0.lean`). -/
theorem vcs (e : Env) :
    (composite e).VCs where
  connection k v t h := by
    cases k with
    | baso =>
      exact SYS_0.PCA_Alarm_Process.i.baso e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | bolo =>
      exact SYS_0.PCA_Alarm_Process.i.bolo e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | sbo =>
      exact SYS_0.PCA_Alarm_Process.i.sbo e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | basu =>
      exact SYS_0.PCA_Alarm_Process.i.basu e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | bolu =>
      exact SYS_0.PCA_Alarm_Process.i.bolu e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | sbu =>
      exact SYS_0.PCA_Alarm_Process.i.sbu e.BASAL_OVER_INFUSION e.iPCA_Assertions e.last_mode
        e.flow_rate e.Basal_Flow_Periods e.iPCA_Properties e.Period e.MODE e.SETTING e.last_setting
        e.MEASURED e.Commanded_Drug_Flow_Rate_Tolerance e.Measured_Drug_Flow_Rate_Tolerance
        e.Flow_Settling_Periods e.Free_Flow_Factor e.BASAL_UNDER_INFUSION e.Least_Measured_Flow_Rate
        e.BOLUS_OVER_INFUSION e.Patient_Bolus_Flow_Periods e.BOLUS_UNDER_INFUSION
        e.SQUARE_OVER_INFUSION e.Clinician_Bolus_Flow_Periods e.SQUARE_UNDER_INFUSION e.itm e.value
        e.downstream_flow_rate e.infusion_flow_rate e.pumping_mode e.num_settled e.num_over
        e.num_under e.LAST_ACTION_A e.KVO_Rate e.PATIENT_BOLUS_RATE e.BASAL_RATE e.Max_Rate
        e.PRESCRIBED_VTBI e.SQUARE_BOLUS_DURATION e.Prime_Rate e.MEASURED_FLOW_RATE t h
    | sqs =>
      exact SYS_0.PCA_Alarm_Process.i.sqs e.one_before e.sequences e.FIRST_OF_THREE e.iPCA_Assertions
        e.Alert_Sequence_Period_s e.iPCA_Properties t h

/-- **`PCA_Alarm_Process.i` is correct.**  At every instant, what each connection's source end
asserts, its target end may rely on. -/
theorem PCA_Alarm_Process_i_correct (e : Env) :
    (composite e).Correct :=
  composite_correct _ (vcs e)

end SYS.PCA_Alarm_Process_i
