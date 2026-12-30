import PO
import AT_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# AT:  Alarm_Thread.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `AT_0.po` .. `AT_2.po`, its obligations
proved in `AT_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Alarm_Thread.i's state machine as `PO.Machine` sees it:  4 states, 1 of them complete,
  and 32 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `AT_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace AT

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Alarm_Thread.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  max_dose_warning : Occurrence
  hard_limit_violation : Occurrence
  empty_res : Occurrence
  low_res : Occurrence
  pump_hpt : Occurrence
  upstream_occlusion : Occurrence
  downstream_occlusion : Occurrence
  bubble : Occurrence
  door_opened : Occurrence
  priming_failure : Occurrence
  cp_reset_alarm : Occurrence
  drug_not_in_library : Occurrence
  defective_btty : Occurrence
  low_battery_warning : Occurrence
  voltage_oor : Occurrence
  supply_failure : Occurrence
  battery_backup : Occurrence
  no_power : Occurrence
  basal_overinfusion : Occurrence
  bolus_overinfusion : Occurrence
  square_bolus_overinfusion : Occurrence
  basal_underinfusion : Occurrence
  bolus_underinfusion : Occurrence
  square_bolus_underinfusion : Occurrence
  bolus_withheld : Occurrence
  security_fault : Occurrence
  long_pause : Occurrence
  alert_stop_start : Occurrence
  MAX_DOSE_INFUSED : KerML.Root.Element
  iPCA_Assertions : Occurrence
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  PUMP_OVERHEATED : KerML.Root.Element
  UPSTREAM_OCCLUSION : KerML.Root.Element
  DOWNSTREAM_OCCLUSION : KerML.Root.Element
  AIR_IN_LINE : KerML.Root.Element
  DOOR_OPEN : KerML.Root.Element
  PRIME_FAIL : KerML.Root.Element
  NO_ALARM : KerML.Root.Element
  NO_WARNING : KerML.Root.Element
  DRUG_NOT_IN_LIBRARY : KerML.Root.Element
  BATTERY_VOLTAGE : KerML.Root.Element
  Defective_Battery_Voltage : KerML.Root.Element
  iPCA_Properties : Occurrence
  Low_Battery_Voltage : KerML.Root.Element
  POWER_VOLTAGE : KerML.Root.Element
  Minimum_Power_Voltage : KerML.Root.Element
  Maximum_Power_Voltage : KerML.Root.Element
  Power_Failure_Voltage : KerML.Root.Element
  BATTERY_CURRENT : KerML.Root.Element
  BASAL_OVER_INFUSION : KerML.Root.Element
  BOLUS_OVER_INFUSION : KerML.Root.Element
  SQUARE_OVER_INFUSION : KerML.Root.Element
  BASAL_UNDER_INFUSION : KerML.Root.Element
  BOLUS_UNDER_INFUSION : KerML.Root.Element
  SQUARE_UNDER_INFUSION : KerML.Root.Element
  DRUG_IN_LAST_HOUR : KerML.Root.Element
  PRESCRIBED_VTBI : KerML.Root.Element
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  SECURITY_FAULT : KerML.Root.Element
  LONG_PAUSE : KerML.Root.Element
  FIRST_OF_THREE : KerML.Root.Element
  Alert_Sequence_Period_s : KerML.Root.Element
  issued_max_dose : KerML.Root.Element
  Alarm_Thread : Occurrence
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
  itm : KerML.Root.Element
  value : KerML.Root.Element
  pumping_mode : Occurrence
  LAST_ACTION_A : KerML.Root.Element
  currentAlarm : KerML.Root.Element
  currentWarning : KerML.Root.Element
  stop_button_pressed : Occurrence
  quit : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  alarm : Occurrence
  warning : Occurrence
  warning_feature : KerML.Root.Element
  log_fault : Occurrence
  alarm_feature : KerML.Root.Element
  pump_at_KVO_rate : Occurrence
  TM_FAIL : KerML.Root.Element
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  stop_pumping_completely : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond max_dose_warning) condNow → Assert.DSLEq.eq
    (Get iPCA_Assertions MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond hard_limit_violation) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    empty_res) condNow → Assert.DSLEq.eq (Get iPCA_Assertions EMPTY_RESERVOIR condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond low_res) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions LOW_RESERVOIR condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond pump_hpt) condNow → Assert.DSLEq.eq (Get iPCA_Assertions PUMP_OVERHEATED
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond upstream_occlusion)
    condNow → Assert.DSLEq.eq (Get iPCA_Assertions UPSTREAM_OCCLUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond downstream_occlusion) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions DOWNSTREAM_OCCLUSION condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond bubble) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    AIR_IN_LINE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond door_opened)
    condNow → Assert.DSLEq.eq (Get iPCA_Assertions DOOR_OPEN condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond priming_failure) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    cp_reset_alarm) condNow → Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions NO_ALARM
    condNow) trueItem) (Assert.DSLEq.eq (Get iPCA_Assertions NO_WARNING condNow) trueItem))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond drug_not_in_library) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions DRUG_NOT_IN_LIBRARY condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond defective_btty) condNow → Assert.DSLLt.lt (realOf (Get
    iPCA_Assertions BATTERY_VOLTAGE condNow)) (realOf (Get iPCA_Properties Defective_Battery_Voltage
    condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond low_battery_warning) condNow →
    Assert.DSLLt.lt (realOf (Get iPCA_Assertions BATTERY_VOLTAGE condNow)) (realOf (Get
    iPCA_Properties Low_Battery_Voltage condNow))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond voltage_oor) condNow → Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get
    iPCA_Assertions POWER_VOLTAGE condNow)) (realOf (Get iPCA_Properties Minimum_Power_Voltage
    condNow))) (Assert.DSLLt.lt (realOf (Get iPCA_Properties Maximum_Power_Voltage condNow)) (realOf
    (Get iPCA_Assertions POWER_VOLTAGE condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond supply_failure) condNow → Assert.DSLLt.lt (realOf (Get iPCA_Assertions
    POWER_VOLTAGE condNow)) (realOf (Get iPCA_Properties Power_Failure_Voltage condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond battery_backup) condNow → Assert.DSLLt.lt
    (0 : ℕ) (realOf (Get iPCA_Assertions BATTERY_CURRENT condNow))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond no_power) condNow → Assert.DSLAnd.conj (Assert.DSLLt.lt (realOf (Get
    iPCA_Assertions BATTERY_VOLTAGE condNow)) (realOf (Get iPCA_Properties Defective_Battery_Voltage
    condNow))) (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get iPCA_Assertions POWER_VOLTAGE
    condNow)) (realOf (Get iPCA_Properties Minimum_Power_Voltage condNow))) (Assert.DSLLt.lt (realOf
    (Get iPCA_Properties Maximum_Power_Voltage condNow)) (realOf (Get iPCA_Assertions POWER_VOLTAGE
    condNow))))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond basal_overinfusion) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions BASAL_OVER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond bolus_overinfusion) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions BOLUS_OVER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond square_bolus_overinfusion) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    SQUARE_OVER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    basal_underinfusion) condNow → Assert.DSLEq.eq (Get iPCA_Assertions BASAL_UNDER_INFUSION
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond bolus_underinfusion)
    condNow → Assert.DSLEq.eq (Get iPCA_Assertions BOLUS_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond square_bolus_underinfusion) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions SQUARE_UNDER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond bolus_withheld) condNow → Assert.DSLLt.lt
    (realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow)) (realOf (Get iPCA_Assertions
    DRUG_IN_LAST_HOUR condNow) + realOf (Get iPCA_Assertions PRESCRIBED_VTBI condNow)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond security_fault) condNow → Assert.DSLEq.eq
    (Get iPCA_Assertions SECURITY_FAULT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond long_pause) condNow → Assert.DSLEq.eq (Get iPCA_Assertions LONG_PAUSE
    condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond alert_stop_start)
    condNow → Assert.DSLLe.le (seconds condNow - realOf (Get iPCA_Assertions FIRST_OF_THREE
    condNow)) (realOf (Get iPCA_Properties Alert_Sequence_Period_s condNow))) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_max_dose condNow) trueItem)
    (Assert.DSLEq.eq (Get Alarm_Thread issued_max_dose condNow) falseItem)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_defective_battery condNow)
    trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_defective_battery condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_low_battery
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_low_battery condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_voltage_oor
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_voltage_oor condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_supply_failure
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_supply_failure condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_battery_backup
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_battery_backup condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_basal_over
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_basal_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread issued_bolus_over
    condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread issued_bolus_over condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Thread
    issued_square_bolus_over condNow) trueItem) (Assert.DSLEq.eq (Get Alarm_Thread
    issued_square_bolus_over condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get Alarm_Thread issued_basal_under condNow) trueItem) (Assert.DSLEq.eq (Get
    Alarm_Thread issued_basal_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get Alarm_Thread issued_bolus_under condNow) trueItem) (Assert.DSLEq.eq (Get
    Alarm_Thread issued_bolus_under condNow) falseItem)) (Assert.DSLAnd.conj (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get Alarm_Thread issued_square_bolus_under condNow) trueItem) (Assert.DSLEq.eq
    (Get Alarm_Thread issued_square_bolus_under condNow) falseItem)) (Assert.DSLEq.eq (GetIn
    pumping_mode itm value condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions
    LAST_ACTION_A condNow) (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StopButton")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "EndPriming"))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem "PumpingMode"
    "Basal")))))))))))))))))))))))))))))))))))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true and I[[iPCA_Assertions::NO_WARNING,now]] = true >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.NO_ALARM condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NO_WARNING condNow) trueItem)))

/-- `md`'s condition (its source's occurrence `o`). -/
def X_md (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `bw`'s condition (its source's occurrence `o`). -/
def X_bw (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `hlv`'s condition (its source's occurrence `o`). -/
def X_hlv (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `dnl`'s condition (its source's occurrence `o`). -/
def X_dnl (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `sec`'s condition (its source's occurrence `o`). -/
def X_sec (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `er`'s condition (its source's occurrence `o`). -/
def X_er (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `lr`'s condition (its source's occurrence `o`). -/
def X_lr (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `pf`'s condition (its source's occurrence `o`). -/
def X_pf (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `ph`'s condition (its source's occurrence `o`). -/
def X_ph (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `d`'s condition (its source's occurrence `o`). -/
def X_d (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `btlo`'s condition (its source's occurrence `o`). -/
def X_btlo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `voo`'s condition (its source's occurrence `o`). -/
def X_voo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `psf`'s condition (its source's occurrence `o`). -/
def X_psf (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `bbu`'s condition (its source's occurrence `o`). -/
def X_bbu (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `np`'s condition (its source's occurrence `o`). -/
def X_np (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `uso`'s condition (its source's occurrence `o`). -/
def X_uso (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `dso`'s condition (its source's occurrence `o`). -/
def X_dso (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `bub`'s condition (its source's occurrence `o`). -/
def X_bub (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) condNow) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `door`'s condition (its source's occurrence `o`). -/
def X_door (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `ass`'s condition (its source's occurrence `o`). -/
def X_ass (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `lp`'s condition (its source's occurrence `o`). -/
def X_lp (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements condNow))) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `baso`'s condition (its source's occurrence `o`). -/
def X_baso (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `bolo`'s condition (its source's occurrence `o`). -/
def X_bolo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `sbo`'s condition (its source's occurrence `o`). -/
def X_sbo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `basu`'s condition (its source's occurrence `o`). -/
def X_basu (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `bolu`'s condition (its source's occurrence `o`). -/
def X_bolu (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `sbu`'s condition (its source's occurrence `o`). -/
def X_sbu (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `reset`'s condition (its source's occurrence `o`). -/
def X_reset (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `stop`'s condition (its source's occurrence `o`). -/
def X_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_withheld e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.security_fault) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.security_fault e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_res
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.low_battery_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `quit_normal`'s condition (its source's occurrence `o`). -/
def X_quit_normal (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.bolus_withheld) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.bolus_withheld e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.security_fault) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.security_fault e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.voltage_oor) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.voltage_oor e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.supply_failure) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.supply_failure e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.battery_backup) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.battery_backup e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.no_power) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.no_power e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.upstream_occlusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.upstream_occlusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.downstream_occlusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.downstream_occlusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bubble) u) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.bubble e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_opened) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_opened e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alert_stop_start) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alert_stop_start e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.basal_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_overinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_overinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_overinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.basal_underinfusion) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.basal_underinfusion e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.bolus_underinfusion)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.bolus_underinfusion e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.square_bolus_underinfusion) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.square_bolus_underinfusion e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))))))))))))))))))))))))))))

/-- `go.1.1/Q`:  << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >> -/
def «go.1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "No_Alarm")

/-- `go.1.1/W`:  << (AlarmType::No_Alarm) = AlarmType::No_Alarm >> -/
def «go.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "No_Alarm") (enumItem "AlarmType" "No_Alarm")

/-- `go.2.1/Q`:  << I[[warning::itm::value,now]] = WarningType::No_Warning >> -/
def «go.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType" "No_Warning")

/-- `go.2.1/W`:  << (WarningType::No_Warning) = WarningType::No_Warning >> -/
def «go.2.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "No_Warning") (enumItem "WarningType" "No_Warning")

/-- `md.1/Q`:  << max_dose_warning@now >> -/
def «md.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.max_dose_warning) condNow

/-- `pump_at_KVO_rate/M`:  << PUMP_KVO() >> -/
def «pump_at_KVO_rate/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION
    condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_OVER_INFUSION condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Low_Battery_Voltage condNow))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LOW_RESERVOIR condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow)
    trueItem))))))

/-- `bw.1/Q`:  << bolus_withheld@now >> -/
def «bw.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.bolus_withheld) condNow

/-- `bw.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >> -/
def «bw.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "at_max_drug_per_hour")

/-- `bw.2/W`:  << (WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour >> -/
def «bw.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "at_max_drug_per_hour") (enumItem "WarningType"
    "at_max_drug_per_hour")

/-- `bw.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >> -/
def «bw.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "at_max_drug_per_hour")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "at_max_drug_per_hour"))

/-- `bw.3/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and (WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour >> -/
def «bw.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "at_max_drug_per_hour")) (Assert.DSLEq.eq (enumItem "WarningType"
    "at_max_drug_per_hour") (enumItem "WarningType" "at_max_drug_per_hour"))

/-- `bw.5/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >> -/
def «bw.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "at_max_drug_per_hour")

/-- `hlv.1/Q`:  << hard_limit_violation@now >> -/
def «hlv.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.hard_limit_violation) condNow

/-- `hlv.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >> -/
def «hlv.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "hard_limit_violated")

/-- `hlv.2/W`:  << (WarningType::hard_limit_violated) = WarningType::hard_limit_violated >> -/
def «hlv.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "hard_limit_violated") (enumItem "WarningType"
    "hard_limit_violated")

/-- `hlv.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and I[[warning::itm::value,now]] = WarningType::hard_limit_violated >> -/
def «hlv.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "hard_limit_violated")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "hard_limit_violated"))

/-- `hlv.3/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and (WarningType::hard_limit_violated) = WarningType::hard_limit_violated >> -/
def «hlv.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "hard_limit_violated")) (Assert.DSLEq.eq (enumItem "WarningType"
    "hard_limit_violated") (enumItem "WarningType" "hard_limit_violated"))

/-- `hlv.5/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >> -/
def «hlv.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "hard_limit_violated")

/-- `dnl.1/Q`:  << drug_not_in_library@now >> -/
def «dnl.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow

/-- `dnl.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >> -/
def «dnl.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "drug_not_in_library")

/-- `dnl.2/W`:  << (WarningType::drug_not_in_library) = WarningType::drug_not_in_library >> -/
def «dnl.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "drug_not_in_library") (enumItem "WarningType"
    "drug_not_in_library")

/-- `dnl.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library and I[[warning::itm::value,now]] = WarningType::drug_not_in_library >> -/
def «dnl.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "drug_not_in_library")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "drug_not_in_library"))

/-- `dnl.3/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library and (WarningType::drug_not_in_library) = WarningType::drug_not_in_library >> -/
def «dnl.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "drug_not_in_library")) (Assert.DSLEq.eq (enumItem "WarningType"
    "drug_not_in_library") (enumItem "WarningType" "drug_not_in_library"))

/-- `dnl.5/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >> -/
def «dnl.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "drug_not_in_library")

/-- `sec.1/Q`:  << security_fault@now >> -/
def «sec.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.security_fault) condNow

/-- `sec.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >> -/
def «sec.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Security_Fault")

/-- `sec.2/W`:  << (WarningType::Security_Fault) = WarningType::Security_Fault >> -/
def «sec.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Security_Fault") (enumItem "WarningType"
    "Security_Fault")

/-- `sec.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault and I[[warning::itm::value,now]] = WarningType::Security_Fault >> -/
def «sec.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Security_Fault")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "Security_Fault"))

/-- `sec.3/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault and (WarningType::Security_Fault) = WarningType::Security_Fault >> -/
def «sec.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Security_Fault")) (Assert.DSLEq.eq (enumItem "WarningType" "Security_Fault")
    (enumItem "WarningType" "Security_Fault"))

/-- `sec.5/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >> -/
def «sec.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "Security_Fault")

/-- `er.1/Q`:  << empty_res@now >> -/
def «er.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.empty_res) condNow

/-- `er.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >> -/
def «er.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Empty_Reservoir")

/-- `er.3/W`:  << (AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir >> -/
def «er.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Empty_Reservoir") (enumItem "AlarmType"
    "Empty_Reservoir")

/-- `er.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >> -/
def «er.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Empty_Reservoir")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem
    "AlarmType" "Empty_Reservoir"))

/-- `er.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and (AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir >> -/
def «er.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Empty_Reservoir")) (Assert.DSLEq.eq (enumItem "AlarmType" "Empty_Reservoir")
    (enumItem "AlarmType" "Empty_Reservoir"))

/-- `er.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >> -/
def «er.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "Empty_Reservoir")

/-- `stop_pumping_completely/M`:  << STOP_PUMP() >> -/
def «stop_pumping_completely/M» (e : Env) : Condition := fun condNow =>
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

/-- `lr.1/Q`:  << low_res@now >> -/
def «lr.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.low_res) condNow

/-- `lr.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >> -/
def «lr.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Low_Reservoir")

/-- `lr.3/W`:  << (WarningType::Low_Reservoir) = WarningType::Low_Reservoir >> -/
def «lr.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Low_Reservoir") (enumItem "WarningType"
    "Low_Reservoir")

/-- `lr.4/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and I[[warning::itm::value,now]] = WarningType::Low_Reservoir >> -/
def «lr.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Low_Reservoir")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "Low_Reservoir"))

/-- `lr.4/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and (WarningType::Low_Reservoir) = WarningType::Low_Reservoir >> -/
def «lr.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Low_Reservoir")) (Assert.DSLEq.eq (enumItem "WarningType" "Low_Reservoir")
    (enumItem "WarningType" "Low_Reservoir"))

/-- `lr.6/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >> -/
def «lr.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "Low_Reservoir")

/-- `pf.1/Q`:  << priming_failure@now >> -/
def «pf.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.priming_failure) condNow

/-- `pf.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >> -/
def «pf.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Priming_Failure")

/-- `pf.2/W`:  << (WarningType::Priming_Failure) = WarningType::Priming_Failure >> -/
def «pf.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Priming_Failure") (enumItem "WarningType"
    "Priming_Failure")

/-- `pf.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and I[[warning::itm::value,now]] = WarningType::Priming_Failure >> -/
def «pf.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Priming_Failure")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "Priming_Failure"))

/-- `pf.3/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and (WarningType::Priming_Failure) = WarningType::Priming_Failure >> -/
def «pf.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Priming_Failure")) (Assert.DSLEq.eq (enumItem "WarningType" "Priming_Failure")
    (enumItem "WarningType" "Priming_Failure"))

/-- `pf.5/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >> -/
def «pf.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "Priming_Failure")

/-- `ph.1/Q`:  << pump_hpt@now >> -/
def «ph.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow

/-- `ph.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >> -/
def «ph.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Pump_Overheated")

/-- `ph.3/W`:  << (AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated >> -/
def «ph.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Pump_Overheated") (enumItem "AlarmType"
    "Pump_Overheated")

/-- `ph.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >> -/
def «ph.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Pump_Overheated")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem
    "AlarmType" "Pump_Overheated"))

/-- `ph.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and (AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated >> -/
def «ph.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Pump_Overheated")) (Assert.DSLEq.eq (enumItem "AlarmType" "Pump_Overheated")
    (enumItem "AlarmType" "Pump_Overheated"))

/-- `ph.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >> -/
def «ph.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "Pump_Overheated")

/-- `btlo.1/Q`:  << low_battery_warning@now >> -/
def «btlo.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.low_battery_warning) condNow

/-- `np.1/Q`:  << no_power@now >> -/
def «np.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.no_power) condNow

/-- `uso.1/Q`:  << upstream_occlusion@now >> -/
def «uso.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.upstream_occlusion) condNow

/-- `uso.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >> -/
def «uso.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "upstream_occlusion")

/-- `uso.3/W`:  << (AlarmType::upstream_occlusion) = AlarmType::upstream_occlusion >> -/
def «uso.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "upstream_occlusion") (enumItem "AlarmType"
    "upstream_occlusion")

/-- `uso.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion and I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >> -/
def «uso.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "upstream_occlusion")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow)
    (enumItem "AlarmType" "upstream_occlusion"))

/-- `uso.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion and (AlarmType::upstream_occlusion) = AlarmType::upstream_occlusion >> -/
def «uso.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "upstream_occlusion")) (Assert.DSLEq.eq (enumItem "AlarmType" "upstream_occlusion")
    (enumItem "AlarmType" "upstream_occlusion"))

/-- `uso.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >> -/
def «uso.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "upstream_occlusion")

/-- `dso.1/Q`:  << downstream_occlusion@now >> -/
def «dso.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.downstream_occlusion) condNow

/-- `dso.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >> -/
def «dso.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "downstream_occlusion")

/-- `dso.3/W`:  << (AlarmType::downstream_occlusion) = AlarmType::downstream_occlusion >> -/
def «dso.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "downstream_occlusion") (enumItem "AlarmType"
    "downstream_occlusion")

/-- `dso.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion and I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >> -/
def «dso.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "downstream_occlusion")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow)
    (enumItem "AlarmType" "downstream_occlusion"))

/-- `dso.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion and (AlarmType::downstream_occlusion) = AlarmType::downstream_occlusion >> -/
def «dso.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "downstream_occlusion")) (Assert.DSLEq.eq (enumItem "AlarmType"
    "downstream_occlusion") (enumItem "AlarmType" "downstream_occlusion"))

/-- `dso.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >> -/
def «dso.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "downstream_occlusion")

/-- `bub.1/Q`:  << bubble@now >> -/
def «bub.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.bubble) condNow

/-- `bub.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >> -/
def «bub.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType" "Air_In_Line")

/-- `bub.3/W`:  << (AlarmType::Air_In_Line) = AlarmType::Air_In_Line >> -/
def «bub.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Air_In_Line") (enumItem "AlarmType" "Air_In_Line")

/-- `bub.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line and I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >> -/
def «bub.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Air_In_Line")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem
    "AlarmType" "Air_In_Line"))

/-- `bub.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line and (AlarmType::Air_In_Line) = AlarmType::Air_In_Line >> -/
def «bub.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Air_In_Line")) (Assert.DSLEq.eq (enumItem "AlarmType" "Air_In_Line") (enumItem
    "AlarmType" "Air_In_Line"))

/-- `bub.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >> -/
def «bub.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "Air_In_Line")

/-- `ass.1/Q`:  << alert_stop_start@now >> -/
def «ass.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.alert_stop_start) condNow

/-- `ass.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >> -/
def «ass.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Alert_Stop_Start")

/-- `ass.3/W`:  << (AlarmType::Alert_Stop_Start) = AlarmType::Alert_Stop_Start >> -/
def «ass.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Alert_Stop_Start") (enumItem "AlarmType"
    "Alert_Stop_Start")

/-- `ass.4/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start and I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >> -/
def «ass.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Alert_Stop_Start")) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow)
    (enumItem "AlarmType" "Alert_Stop_Start"))

/-- `ass.4/W`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start and (AlarmType::Alert_Stop_Start) = AlarmType::Alert_Stop_Start >> -/
def «ass.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Alert_Stop_Start")) (Assert.DSLEq.eq (enumItem "AlarmType" "Alert_Stop_Start")
    (enumItem "AlarmType" "Alert_Stop_Start"))

/-- `ass.6/Q`:  << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >> -/
def «ass.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.alarm_feature).valueAt condNow) (enumItem "AlarmType" "Alert_Stop_Start")

/-- `lp.1/Q`:  << long_pause@now >> -/
def «lp.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.long_pause) condNow

/-- `lp.3/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause >> -/
def «lp.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Long_Pause")

/-- `lp.3/W`:  << (WarningType::Long_Pause) = WarningType::Long_Pause >> -/
def «lp.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Long_Pause") (enumItem "WarningType" "Long_Pause")

/-- `lp.4/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause and I[[warning::itm::value,now]] = WarningType::Long_Pause >> -/
def «lp.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Long_Pause")) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem
    "WarningType" "Long_Pause"))

/-- `lp.4/W`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause and (WarningType::Long_Pause) = WarningType::Long_Pause >> -/
def «lp.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Long_Pause")) (Assert.DSLEq.eq (enumItem "WarningType" "Long_Pause") (enumItem
    "WarningType" "Long_Pause"))

/-- `lp.6/Q`:  << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause >> -/
def «lp.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_fault e.itm)
    e.value) e.warning_feature).valueAt condNow) (enumItem "WarningType" "Long_Pause")

/-- `baso.1/Q`:  << basal_overinfusion@now >> -/
def «baso.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.basal_overinfusion) condNow

/-- `bolo.1/Q`:  << bolus_overinfusion@now >> -/
def «bolo.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.bolus_overinfusion) condNow

/-- `sbo.1/Q`:  << square_bolus_overinfusion@now >> -/
def «sbo.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.square_bolus_overinfusion) condNow

/-- `clear.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >> -/
def «clear.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType" "No_Alarm")

/-- `clear.2/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >> -/
def «clear.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "No_Warning")

/-- `clear.7/Q`:  << I[[Alarm_Thread::issued_max_dose,now]] = false >> -/
def «clear.7/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_max_dose condNow) falseItem

/-- `clear.7/W`:  << false = false >> -/
def «clear.7/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq falseItem falseItem

/-- `clear.8/Q`:  << I[[Alarm_Thread::issued_defective_battery,now]] = false >> -/
def «clear.8/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_defective_battery condNow) falseItem

/-- `clear.9/Q`:  << I[[Alarm_Thread::issued_low_battery,now]] = false >> -/
def «clear.9/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_low_battery condNow) falseItem

/-- `clear.10/Q`:  << I[[Alarm_Thread::issued_voltage_oor,now]] = false >> -/
def «clear.10/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_voltage_oor condNow) falseItem

/-- `clear.11/Q`:  << I[[Alarm_Thread::issued_supply_failure,now]] = false >> -/
def «clear.11/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_supply_failure condNow) falseItem

/-- `clear.12/Q`:  << I[[Alarm_Thread::issued_battery_backup,now]] = false >> -/
def «clear.12/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_battery_backup condNow) falseItem

/-- `clear.13/Q`:  << I[[Alarm_Thread::issued_basal_over,now]] = false >> -/
def «clear.13/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_basal_over condNow) falseItem

/-- `clear.14/Q`:  << I[[Alarm_Thread::issued_bolus_over,now]] = false >> -/
def «clear.14/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_bolus_over condNow) falseItem

/-- `clear.15/Q`:  << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >> -/
def «clear.15/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_square_bolus_over condNow) falseItem

/-- `clear.16/Q`:  << I[[Alarm_Thread::issued_basal_under,now]] = false >> -/
def «clear.16/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_basal_under condNow) falseItem

/-- `clear.17/Q`:  << I[[Alarm_Thread::issued_bolus_under,now]] = false >> -/
def «clear.17/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.issued_bolus_under condNow) falseItem

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `go.1.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:go.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.1.2`:  `send alarm.itm via alarm` does. -/
def «sem:go.1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `go.1`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:go.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_powerOn e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:go.1.1» e a1 ∧ «sem:go.1.2» e a2

/-- What a performance `a` of `go.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:go.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.2.2`:  `send warning.itm via warning` does. -/
def «sem:go.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `go.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:go.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_powerOn e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:go.2.1» e a1 ∧ «sem:go.2.2» e a2

/-- What a performance `a` of `go`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:go» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 : Occurrence,
    CarryBranch (M_powerOn e) a b1 ∧ CarryFrame (fun _ => True) b1 a ∧ CarryBranch (M_powerOn e) a b2 ∧ CarryFrame (fun _ => True) b2 a
    ∧ «sem:go.1» e b1 ∧ «sem:go.2» e b2

/-- What a performance `a` of `md.1`:  `accept AadlEvent via max_dose_warning` does. -/
def «sem:md.1» (e : Env) (a : Occurrence) : Prop :=
  ((«md.1/Q» e) (birth a) → («md.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `md.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:md.2» (e : Env) (a : Occurrence) : Prop :=
  ((«md.1/Q» e) (birth a) → («md.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `md.3`:  `if not issued_max_dose { assign currentWarning := iPCA_Types::WarningType::at_ma` does. -/
def «sem:md.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `md`:  `first start; then accept AadlEvent via max_dose_warning { @Assert{k=AssertKind::` does. -/
def «sem:md» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («md.1/Q» e) a a1 ∧ Carry («md.1/Q» e) a1 a2 ∧ Carry («md.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:md.1» e a1 ∧ «sem:md.2» e a2 ∧ «sem:md.3» e a3

/-- What a performance `a` of `bw.1`:  `accept AadlEvent via bolus_withheld` does. -/
def «sem:bw.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.1/Q» e) (birth a) → («bw.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bw.2`:  `assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour` does. -/
def «sem:bw.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.2/W» e) (birth a) → («bw.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bw.3`:  `assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour` does. -/
def «sem:bw.3» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.3/W» e) (birth a) → («bw.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bw.4`:  `send warning.itm via warning` does. -/
def «sem:bw.4» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.3/Q» e) (birth a) → («bw.3/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `bw.5`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:bw.5» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.2/Q» e) (birth a) → («bw.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bw.6`:  `send log_fault.itm via log_fault` does. -/
def «sem:bw.6» (e : Env) (a : Occurrence) : Prop :=
  ((«bw.5/Q» e) (birth a) → («bw.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `bw`:  `first start; then accept AadlEvent via bolus_withheld { @Assert{k=AssertKind::po` does. -/
def «sem:bw» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («bw.1/Q» e) a a1 ∧ Carry («bw.1/Q» e) a1 a2 ∧ Carry («bw.2/Q» e) a2 a3 ∧ Carry («bw.3/Q» e) a3 a4 ∧ Carry («bw.2/Q» e) a4 a5 ∧ Carry («bw.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:bw.1» e a1 ∧ «sem:bw.2» e a2 ∧ «sem:bw.3» e a3 ∧ «sem:bw.4» e a4 ∧ «sem:bw.5» e a5 ∧ «sem:bw.6» e a6

/-- What a performance `a` of `hlv.1`:  `accept AadlEvent via hard_limit_violation` does. -/
def «sem:hlv.1» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.1/Q» e) (birth a) → («hlv.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.2`:  `assign currentWarning := iPCA_Types::WarningType::hard_limit_violated` does. -/
def «sem:hlv.2» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.2/W» e) (birth a) → («hlv.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.3`:  `assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated` does. -/
def «sem:hlv.3» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.3/W» e) (birth a) → («hlv.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.4`:  `send warning.itm via warning` does. -/
def «sem:hlv.4» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.3/Q» e) (birth a) → («hlv.3/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `hlv.5`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:hlv.5» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.2/Q» e) (birth a) → («hlv.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.6`:  `send log_fault.itm via log_fault` does. -/
def «sem:hlv.6» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.5/Q» e) (birth a) → («hlv.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `hlv`:  `first start; then accept AadlEvent via hard_limit_violation { @Assert{k=AssertKi` does. -/
def «sem:hlv» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («hlv.1/Q» e) a a1 ∧ Carry («hlv.1/Q» e) a1 a2 ∧ Carry («hlv.2/Q» e) a2 a3 ∧ Carry («hlv.3/Q» e) a3 a4 ∧ Carry («hlv.2/Q» e) a4 a5 ∧ Carry («hlv.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:hlv.1» e a1 ∧ «sem:hlv.2» e a2 ∧ «sem:hlv.3» e a3 ∧ «sem:hlv.4» e a4 ∧ «sem:hlv.5» e a5 ∧ «sem:hlv.6» e a6

/-- What a performance `a` of `dnl.1`:  `accept AadlEvent via drug_not_in_library` does. -/
def «sem:dnl.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.1/Q» e) (birth a) → («dnl.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dnl.2`:  `assign currentWarning := iPCA_Types::WarningType::drug_not_in_library` does. -/
def «sem:dnl.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.2/W» e) (birth a) → («dnl.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dnl.3`:  `assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library` does. -/
def «sem:dnl.3» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.3/W» e) (birth a) → («dnl.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dnl.4`:  `send warning.itm via warning` does. -/
def «sem:dnl.4» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.3/Q» e) (birth a) → («dnl.3/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `dnl.5`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:dnl.5» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.2/Q» e) (birth a) → («dnl.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dnl.6`:  `send log_fault.itm via log_fault` does. -/
def «sem:dnl.6» (e : Env) (a : Occurrence) : Prop :=
  ((«dnl.5/Q» e) (birth a) → («dnl.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `dnl`:  `first start; then accept AadlEvent via drug_not_in_library { @Assert{k=AssertKin` does. -/
def «sem:dnl» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («dnl.1/Q» e) a a1 ∧ Carry («dnl.1/Q» e) a1 a2 ∧ Carry («dnl.2/Q» e) a2 a3 ∧ Carry («dnl.3/Q» e) a3 a4 ∧ Carry («dnl.2/Q» e) a4 a5 ∧ Carry («dnl.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:dnl.1» e a1 ∧ «sem:dnl.2» e a2 ∧ «sem:dnl.3» e a3 ∧ «sem:dnl.4» e a4 ∧ «sem:dnl.5» e a5 ∧ «sem:dnl.6» e a6

/-- What a performance `a` of `sec.1`:  `accept AadlEvent via security_fault` does. -/
def «sem:sec.1» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.1/Q» e) (birth a) → («sec.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sec.2`:  `assign currentWarning := iPCA_Types::WarningType::Security_Fault` does. -/
def «sem:sec.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.2/W» e) (birth a) → («sec.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sec.3`:  `assign warning.itm.value := iPCA_Types::WarningType::Security_Fault` does. -/
def «sem:sec.3» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.3/W» e) (birth a) → («sec.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sec.4`:  `send warning.itm via warning` does. -/
def «sem:sec.4» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.3/Q» e) (birth a) → («sec.3/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `sec.5`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:sec.5» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.2/Q» e) (birth a) → («sec.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sec.6`:  `send log_fault.itm via log_fault` does. -/
def «sem:sec.6» (e : Env) (a : Occurrence) : Prop :=
  ((«sec.5/Q» e) (birth a) → («sec.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `sec`:  `first start; then accept AadlEvent via security_fault { @Assert{k=AssertKind::po` does. -/
def «sem:sec» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («sec.1/Q» e) a a1 ∧ Carry («sec.1/Q» e) a1 a2 ∧ Carry («sec.2/Q» e) a2 a3 ∧ Carry («sec.3/Q» e) a3 a4 ∧ Carry («sec.2/Q» e) a4 a5 ∧ Carry («sec.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:sec.1» e a1 ∧ «sem:sec.2» e a2 ∧ «sem:sec.3» e a3 ∧ «sem:sec.4» e a4 ∧ «sem:sec.5» e a5 ∧ «sem:sec.6» e a6

/-- What a performance `a` of `er.1`:  `accept AadlEvent via empty_res` does. -/
def «sem:er.1» (e : Env) (a : Occurrence) : Prop :=
  ((«er.1/Q» e) (birth a) → («er.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:er.2» (e : Env) (a : Occurrence) : Prop :=
  ((«er.1/Q» e) (birth a) → («er.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `er.3`:  `assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir` does. -/
def «sem:er.3» (e : Env) (a : Occurrence) : Prop :=
  ((«er.3/W» e) (birth a) → («er.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir` does. -/
def «sem:er.4» (e : Env) (a : Occurrence) : Prop :=
  ((«er.4/W» e) (birth a) → («er.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.5`:  `send alarm.itm via alarm` does. -/
def «sem:er.5» (e : Env) (a : Occurrence) : Prop :=
  ((«er.4/Q» e) (birth a) → («er.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `er.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:er.6» (e : Env) (a : Occurrence) : Prop :=
  ((«er.3/Q» e) (birth a) → («er.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:er.7» (e : Env) (a : Occurrence) : Prop :=
  ((«er.6/Q» e) (birth a) → («er.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `er`:  `first start; then accept AadlEvent via empty_res { @Assert{k=AssertKind::post; f` does. -/
def «sem:er» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («er.1/Q» e) a a1 ∧ Carry («er.1/Q» e) a1 a2 ∧ Carry («er.1/Q» e) a2 a3 ∧ Carry («er.3/Q» e) a3 a4 ∧ Carry («er.4/Q» e) a4 a5 ∧ Carry («er.3/Q» e) a5 a6 ∧ Carry («er.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:er.1» e a1 ∧ «sem:er.2» e a2 ∧ «sem:er.3» e a3 ∧ «sem:er.4» e a4 ∧ «sem:er.5» e a5 ∧ «sem:er.6» e a6 ∧ «sem:er.7» e a7

/-- What a performance `a` of `lr.1`:  `accept AadlEvent via low_res` does. -/
def «sem:lr.1» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.1/Q» e) (birth a) → («lr.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:lr.2» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.1/Q» e) (birth a) → («lr.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `lr.3`:  `assign currentWarning := iPCA_Types::WarningType::Low_Reservoir` does. -/
def «sem:lr.3» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.3/W» e) (birth a) → («lr.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.4`:  `assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir` does. -/
def «sem:lr.4» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.4/W» e) (birth a) → («lr.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.5`:  `send warning.itm via warning` does. -/
def «sem:lr.5» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.4/Q» e) (birth a) → («lr.4/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `lr.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:lr.6» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.3/Q» e) (birth a) → («lr.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:lr.7» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.6/Q» e) (birth a) → («lr.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `lr`:  `first start; then accept AadlEvent via low_res { @Assert{k=AssertKind::post; f="` does. -/
def «sem:lr» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («lr.1/Q» e) a a1 ∧ Carry («lr.1/Q» e) a1 a2 ∧ Carry («lr.1/Q» e) a2 a3 ∧ Carry («lr.3/Q» e) a3 a4 ∧ Carry («lr.4/Q» e) a4 a5 ∧ Carry («lr.3/Q» e) a5 a6 ∧ Carry («lr.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:lr.1» e a1 ∧ «sem:lr.2» e a2 ∧ «sem:lr.3» e a3 ∧ «sem:lr.4» e a4 ∧ «sem:lr.5» e a5 ∧ «sem:lr.6» e a6 ∧ «sem:lr.7» e a7

/-- What a performance `a` of `pf.1`:  `accept AadlEvent via priming_failure` does. -/
def «sem:pf.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.1/Q» e) (birth a) → («pf.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.2`:  `assign currentWarning := iPCA_Types::WarningType::Priming_Failure` does. -/
def «sem:pf.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.2/W» e) (birth a) → («pf.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.3`:  `assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure` does. -/
def «sem:pf.3» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.3/W» e) (birth a) → («pf.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.4`:  `send warning.itm via warning` does. -/
def «sem:pf.4» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.3/Q» e) (birth a) → («pf.3/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `pf.5`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:pf.5» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.2/Q» e) (birth a) → («pf.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.6`:  `send log_fault.itm via log_fault` does. -/
def «sem:pf.6» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.5/Q» e) (birth a) → («pf.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `pf`:  `first start; then accept AadlEvent via priming_failure { @Assert{k=AssertKind::p` does. -/
def «sem:pf» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («pf.1/Q» e) a a1 ∧ Carry («pf.1/Q» e) a1 a2 ∧ Carry («pf.2/Q» e) a2 a3 ∧ Carry («pf.3/Q» e) a3 a4 ∧ Carry («pf.2/Q» e) a4 a5 ∧ Carry («pf.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:pf.1» e a1 ∧ «sem:pf.2» e a2 ∧ «sem:pf.3» e a3 ∧ «sem:pf.4» e a4 ∧ «sem:pf.5» e a5 ∧ «sem:pf.6» e a6

/-- What a performance `a` of `ph.1`:  `accept AadlEvent via pump_hpt` does. -/
def «sem:ph.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.1/Q» e) (birth a) → («ph.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:ph.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.1/Q» e) (birth a) → («ph.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `ph.3`:  `assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated` does. -/
def «sem:ph.3» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.3/W» e) (birth a) → («ph.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated` does. -/
def «sem:ph.4» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.4/W» e) (birth a) → («ph.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.5`:  `send alarm.itm via alarm` does. -/
def «sem:ph.5» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.4/Q» e) (birth a) → («ph.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `ph.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:ph.6» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.3/Q» e) (birth a) → («ph.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:ph.7» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.6/Q» e) (birth a) → («ph.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `ph`:  `first start; then accept AadlEvent via pump_hpt { @Assert{k=AssertKind::post; f=` does. -/
def «sem:ph» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («ph.1/Q» e) a a1 ∧ Carry («ph.1/Q» e) a1 a2 ∧ Carry («ph.1/Q» e) a2 a3 ∧ Carry («ph.3/Q» e) a3 a4 ∧ Carry («ph.4/Q» e) a4 a5 ∧ Carry («ph.3/Q» e) a5 a6 ∧ Carry («ph.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:ph.1» e a1 ∧ «sem:ph.2» e a2 ∧ «sem:ph.3» e a3 ∧ «sem:ph.4» e a4 ∧ «sem:ph.5» e a5 ∧ «sem:ph.6» e a6 ∧ «sem:ph.7» e a7

/-- What a performance `a` of `d`:  `first start; then accept AadlEvent via defective_btty { @Assert{k=AssertKind::po` does. -/
def «sem:d» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `btlo.1`:  `accept AadlEvent via low_battery_warning` does. -/
def «sem:btlo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.1/Q» e) (birth a) → («btlo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `btlo.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:btlo.2» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.1/Q» e) (birth a) → («btlo.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `btlo.3`:  `if not issued_low_battery { assign currentAlarm := iPCA_Types::AlarmType::Low_Ba` does. -/
def «sem:btlo.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `btlo`:  `first start; then accept AadlEvent via low_battery_warning { @Assert{k=AssertKin` does. -/
def «sem:btlo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («btlo.1/Q» e) a a1 ∧ Carry («btlo.1/Q» e) a1 a2 ∧ Carry («btlo.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:btlo.1» e a1 ∧ «sem:btlo.2» e a2 ∧ «sem:btlo.3» e a3

/-- What a performance `a` of `voo`:  `first start; then accept AadlEvent via voltage_oor { @Assert{k=AssertKind::post;` does. -/
def «sem:voo» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `psf`:  `first start; then accept AadlEvent via supply_failure { @Assert{k=AssertKind::po` does. -/
def «sem:psf» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bbu`:  `first start; then accept AadlEvent via battery_backup { @Assert{k=AssertKind::po` does. -/
def «sem:bbu» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `np.1`:  `accept AadlEvent via no_power` does. -/
def «sem:np.1» (e : Env) (a : Occurrence) : Prop :=
  ((«np.1/Q» e) (birth a) → («np.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `np.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:np.2» (e : Env) (a : Occurrence) : Prop :=
  ((«np.1/Q» e) (birth a) → («np.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `np`:  `first start; then accept AadlEvent via no_power { @Assert{k=AssertKind::post; f=` does. -/
def «sem:np» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («np.1/Q» e) a a1 ∧ Carry («np.1/Q» e) a1 a2 ∧ CarryDone («np.1/Q» e) a2 a ∧
    «sem:np.1» e a1 ∧ «sem:np.2» e a2

/-- What a performance `a` of `uso.1`:  `accept AadlEvent via upstream_occlusion` does. -/
def «sem:uso.1» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.1/Q» e) (birth a) → («uso.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `uso.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:uso.2» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.1/Q» e) (birth a) → («uso.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `uso.3`:  `assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion` does. -/
def «sem:uso.3» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.3/W» e) (birth a) → («uso.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `uso.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion` does. -/
def «sem:uso.4» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.4/W» e) (birth a) → («uso.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `uso.5`:  `send alarm.itm via alarm` does. -/
def «sem:uso.5» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.4/Q» e) (birth a) → («uso.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `uso.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:uso.6» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.3/Q» e) (birth a) → («uso.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `uso.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:uso.7» (e : Env) (a : Occurrence) : Prop :=
  ((«uso.6/Q» e) (birth a) → («uso.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `uso`:  `first start; then accept AadlEvent via upstream_occlusion { @Assert{k=AssertKind` does. -/
def «sem:uso» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («uso.1/Q» e) a a1 ∧ Carry («uso.1/Q» e) a1 a2 ∧ Carry («uso.1/Q» e) a2 a3 ∧ Carry («uso.3/Q» e) a3 a4 ∧ Carry («uso.4/Q» e) a4 a5 ∧ Carry («uso.3/Q» e) a5 a6 ∧ Carry («uso.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:uso.1» e a1 ∧ «sem:uso.2» e a2 ∧ «sem:uso.3» e a3 ∧ «sem:uso.4» e a4 ∧ «sem:uso.5» e a5 ∧ «sem:uso.6» e a6 ∧ «sem:uso.7» e a7

/-- What a performance `a` of `dso.1`:  `accept AadlEvent via downstream_occlusion` does. -/
def «sem:dso.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.1/Q» e) (birth a) → («dso.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dso.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:dso.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.1/Q» e) (birth a) → («dso.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `dso.3`:  `assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion` does. -/
def «sem:dso.3» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.3/W» e) (birth a) → («dso.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dso.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion` does. -/
def «sem:dso.4» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.4/W» e) (birth a) → («dso.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dso.5`:  `send alarm.itm via alarm` does. -/
def «sem:dso.5» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.4/Q» e) (birth a) → («dso.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `dso.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:dso.6» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.3/Q» e) (birth a) → («dso.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dso.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:dso.7» (e : Env) (a : Occurrence) : Prop :=
  ((«dso.6/Q» e) (birth a) → («dso.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `dso`:  `first start; then accept AadlEvent via downstream_occlusion { @Assert{k=AssertKi` does. -/
def «sem:dso» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («dso.1/Q» e) a a1 ∧ Carry («dso.1/Q» e) a1 a2 ∧ Carry («dso.1/Q» e) a2 a3 ∧ Carry («dso.3/Q» e) a3 a4 ∧ Carry («dso.4/Q» e) a4 a5 ∧ Carry («dso.3/Q» e) a5 a6 ∧ Carry («dso.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:dso.1» e a1 ∧ «sem:dso.2» e a2 ∧ «sem:dso.3» e a3 ∧ «sem:dso.4» e a4 ∧ «sem:dso.5» e a5 ∧ «sem:dso.6» e a6 ∧ «sem:dso.7» e a7

/-- What a performance `a` of `bub.1`:  `accept AadlEvent via bubble` does. -/
def «sem:bub.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.1/Q» e) (birth a) → («bub.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bub.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:bub.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.1/Q» e) (birth a) → («bub.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `bub.3`:  `assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line` does. -/
def «sem:bub.3» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.3/W» e) (birth a) → («bub.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bub.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line` does. -/
def «sem:bub.4» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.4/W» e) (birth a) → («bub.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bub.5`:  `send alarm.itm via alarm` does. -/
def «sem:bub.5» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.4/Q» e) (birth a) → («bub.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `bub.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:bub.6» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.3/Q» e) (birth a) → («bub.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bub.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:bub.7» (e : Env) (a : Occurrence) : Prop :=
  ((«bub.6/Q» e) (birth a) → («bub.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `bub`:  `first start; then accept AadlEvent via bubble { @Assert{k=AssertKind::post; f="<` does. -/
def «sem:bub» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («bub.1/Q» e) a a1 ∧ Carry («bub.1/Q» e) a1 a2 ∧ Carry («bub.1/Q» e) a2 a3 ∧ Carry («bub.3/Q» e) a3 a4 ∧ Carry («bub.4/Q» e) a4 a5 ∧ Carry («bub.3/Q» e) a5 a6 ∧ Carry («bub.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:bub.1» e a1 ∧ «sem:bub.2» e a2 ∧ «sem:bub.3» e a3 ∧ «sem:bub.4» e a4 ∧ «sem:bub.5» e a5 ∧ «sem:bub.6» e a6 ∧ «sem:bub.7» e a7

/-- What a performance `a` of `door`:  `first start; then accept AadlEvent via door_opened { @Assert{k=AssertKind::post;` does. -/
def «sem:door» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `ass.1`:  `accept AadlEvent via alert_stop_start` does. -/
def «sem:ass.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.1/Q» e) (birth a) → («ass.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ass.2`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:ass.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.1/Q» e) (birth a) → («ass.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `ass.3`:  `assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start` does. -/
def «sem:ass.3» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.3/W» e) (birth a) → («ass.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ass.4`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start` does. -/
def «sem:ass.4» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.4/W» e) (birth a) → («ass.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ass.5`:  `send alarm.itm via alarm` does. -/
def «sem:ass.5» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.4/Q» e) (birth a) → («ass.4/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `ass.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:ass.6» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.3/Q» e) (birth a) → («ass.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ass.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:ass.7» (e : Env) (a : Occurrence) : Prop :=
  ((«ass.6/Q» e) (birth a) → («ass.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `ass`:  `first start; then accept AadlEvent via alert_stop_start { @Assert{k=AssertKind::` does. -/
def «sem:ass» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («ass.1/Q» e) a a1 ∧ Carry («ass.1/Q» e) a1 a2 ∧ Carry («ass.1/Q» e) a2 a3 ∧ Carry («ass.3/Q» e) a3 a4 ∧ Carry («ass.4/Q» e) a4 a5 ∧ Carry («ass.3/Q» e) a5 a6 ∧ Carry («ass.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:ass.1» e a1 ∧ «sem:ass.2» e a2 ∧ «sem:ass.3» e a3 ∧ «sem:ass.4» e a4 ∧ «sem:ass.5» e a5 ∧ «sem:ass.6» e a6 ∧ «sem:ass.7» e a7

/-- What a performance `a` of `lp.1`:  `accept AadlEvent via long_pause` does. -/
def «sem:lp.1» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.1/Q» e) (birth a) → («lp.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lp.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:lp.2» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.1/Q» e) (birth a) → («lp.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `lp.3`:  `assign currentWarning := iPCA_Types::WarningType::Long_Pause` does. -/
def «sem:lp.3» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.3/W» e) (birth a) → («lp.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lp.4`:  `assign warning.itm.value := iPCA_Types::WarningType::Long_Pause` does. -/
def «sem:lp.4» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.4/W» e) (birth a) → («lp.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lp.5`:  `send warning.itm via warning` does. -/
def «sem:lp.5» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.4/Q» e) (birth a) → («lp.4/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `lp.6`:  `assign log_fault.itm.value := new iPCA_Types::FaultRecord( currentAlarm, current` does. -/
def «sem:lp.6» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.3/Q» e) (birth a) → («lp.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lp.7`:  `send log_fault.itm via log_fault` does. -/
def «sem:lp.7» (e : Env) (a : Occurrence) : Prop :=
  ((«lp.6/Q» e) (birth a) → («lp.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_fault (effectiveEnd a)

/-- What a performance `a` of `lp`:  `first start; then accept AadlEvent via long_pause { @Assert{k=AssertKind::post; ` does. -/
def «sem:lp» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («lp.1/Q» e) a a1 ∧ Carry («lp.1/Q» e) a1 a2 ∧ Carry («lp.1/Q» e) a2 a3 ∧ Carry («lp.3/Q» e) a3 a4 ∧ Carry («lp.4/Q» e) a4 a5 ∧ Carry («lp.3/Q» e) a5 a6 ∧ Carry («lp.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:lp.1» e a1 ∧ «sem:lp.2» e a2 ∧ «sem:lp.3» e a3 ∧ «sem:lp.4» e a4 ∧ «sem:lp.5» e a5 ∧ «sem:lp.6» e a6 ∧ «sem:lp.7» e a7

/-- What a performance `a` of `baso.1`:  `accept AadlEvent via basal_overinfusion` does. -/
def «sem:baso.1» (e : Env) (a : Occurrence) : Prop :=
  ((«baso.1/Q» e) (birth a) → («baso.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `baso.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:baso.2» (e : Env) (a : Occurrence) : Prop :=
  ((«baso.1/Q» e) (birth a) → («baso.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `baso.3`:  `if not issued_basal_over { assign currentAlarm := iPCA_Types::AlarmType::basal_o` does. -/
def «sem:baso.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `baso`:  `first start; then accept AadlEvent via basal_overinfusion { @Assert{k=AssertKind` does. -/
def «sem:baso» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («baso.1/Q» e) a a1 ∧ Carry («baso.1/Q» e) a1 a2 ∧ Carry («baso.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:baso.1» e a1 ∧ «sem:baso.2» e a2 ∧ «sem:baso.3» e a3

/-- What a performance `a` of `bolo.1`:  `accept AadlEvent via bolus_overinfusion` does. -/
def «sem:bolo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«bolo.1/Q» e) (birth a) → («bolo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `bolo.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:bolo.2» (e : Env) (a : Occurrence) : Prop :=
  ((«bolo.1/Q» e) (birth a) → («bolo.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `bolo.3`:  `if not issued_bolus_over { assign currentAlarm := iPCA_Types::AlarmType::bolus_o` does. -/
def «sem:bolo.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bolo`:  `first start; then accept AadlEvent via bolus_overinfusion { @Assert{k=AssertKind` does. -/
def «sem:bolo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («bolo.1/Q» e) a a1 ∧ Carry («bolo.1/Q» e) a1 a2 ∧ Carry («bolo.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:bolo.1» e a1 ∧ «sem:bolo.2» e a2 ∧ «sem:bolo.3» e a3

/-- What a performance `a` of `sbo.1`:  `accept AadlEvent via square_bolus_overinfusion` does. -/
def «sem:sbo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«sbo.1/Q» e) (birth a) → («sbo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `sbo.2`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:sbo.2» (e : Env) (a : Occurrence) : Prop :=
  ((«sbo.1/Q» e) (birth a) → («sbo.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `sbo.3`:  `if not issued_square_bolus_over { assign currentAlarm := iPCA_Types::AlarmType::` does. -/
def «sem:sbo.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `sbo`:  `first start; then accept AadlEvent via square_bolus_overinfusion { @Assert{k=Ass` does. -/
def «sem:sbo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («sbo.1/Q» e) a a1 ∧ Carry («sbo.1/Q» e) a1 a2 ∧ Carry («sbo.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:sbo.1» e a1 ∧ «sem:sbo.2» e a2 ∧ «sem:sbo.3» e a3

/-- What a performance `a` of `basu`:  `first start; then accept AadlEvent via basal_underinfusion { @Assert{k=AssertKin` does. -/
def «sem:basu» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `bolu`:  `first start; then accept AadlEvent via bolus_underinfusion { @Assert{k=AssertKin` does. -/
def «sem:bolu» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `sbu`:  `first start; then accept AadlEvent via square_bolus_underinfusion { @Assert{k=As` does. -/
def «sem:sbu» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `reset`:  `first start; then accept AadlEvent via cp_reset_alarm; then done;` does. -/
def «sem:reset» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `stop`:  `first start; then accept AadlEvent via stop_button_pressed; then done;` does. -/
def «sem:stop» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `clear.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:clear.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («clear.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.2`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:clear.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («clear.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.3`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:clear.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.4`:  `send alarm.itm via alarm` does. -/
def «sem:clear.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `clear.5`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:clear.5» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.6`:  `send warning.itm via warning` does. -/
def «sem:clear.6» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `clear.7`:  `assign issued_max_dose := false` does. -/
def «sem:clear.7» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.8`:  `assign issued_defective_battery := false` does. -/
def «sem:clear.8» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.8/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.9`:  `assign issued_low_battery := false` does. -/
def «sem:clear.9» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.9/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.10`:  `assign issued_voltage_oor := false` does. -/
def «sem:clear.10» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.10/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.11`:  `assign issued_supply_failure := false` does. -/
def «sem:clear.11» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.11/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.12`:  `assign issued_battery_backup := false` does. -/
def «sem:clear.12» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.12/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.13`:  `assign issued_basal_over := false` does. -/
def «sem:clear.13» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.13/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.14`:  `assign issued_bolus_over := false` does. -/
def «sem:clear.14» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.14/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.15`:  `assign issued_square_bolus_over := false` does. -/
def «sem:clear.15» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.15/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.16`:  `assign issued_basal_under := false` does. -/
def «sem:clear.16» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.16/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.17`:  `assign issued_bolus_under := false` does. -/
def «sem:clear.17» (e : Env) (a : Occurrence) : Prop :=
  ((«clear.7/W» e) (birth a) → («clear.17/Q» e) (effectiveEnd a))

/-- What a performance `a` of `clear.18`:  `assign issued_square_bolus_under := false` does. -/
def «sem:clear.18» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `clear`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm { @Asse` does. -/
def «sem:clear» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Occurrence,
    CarryStart (fun _ => True) a a1 ∧ Carry («clear.1/Q» e) a1 a2 ∧ Carry («clear.2/Q» e) a2 a3 ∧ Carry («go.1.1/Q» e) a3 a4 ∧ Carry («go.1.1/Q» e) a4 a5 ∧ Carry («go.2.1/Q» e) a5 a6 ∧ Carry («go.2.1/Q» e) a6 a7 ∧ Carry («clear.7/Q» e) a7 a8 ∧ Carry («clear.8/Q» e) a8 a9 ∧ Carry («clear.9/Q» e) a9 a10 ∧ Carry («clear.10/Q» e) a10 a11 ∧ Carry («clear.11/Q» e) a11 a12 ∧ Carry («clear.12/Q» e) a12 a13 ∧ Carry («clear.13/Q» e) a13 a14 ∧ Carry («clear.14/Q» e) a14 a15 ∧ Carry («clear.15/Q» e) a15 a16 ∧ Carry («clear.16/Q» e) a16 a17 ∧ Carry («clear.17/Q» e) a17 a18 ∧ CarryDone (fun _ => True) a18 a ∧
    «sem:clear.1» e a1 ∧ «sem:clear.2» e a2 ∧ «sem:clear.3» e a3 ∧ «sem:clear.4» e a4 ∧ «sem:clear.5» e a5 ∧ «sem:clear.6» e a6 ∧ «sem:clear.7» e a7 ∧ «sem:clear.8» e a8 ∧ «sem:clear.9» e a9 ∧ «sem:clear.10» e a10 ∧ «sem:clear.11» e a11 ∧ «sem:clear.12» e a12 ∧ «sem:clear.13» e a13 ∧ «sem:clear.14» e a14 ∧ «sem:clear.15» e a15 ∧ «sem:clear.16» e a16 ∧ «sem:clear.17» e a17 ∧ «sem:clear.18» e a18

/-- What a performance `a` of `quit_normal`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_normal» (e : Env) (a : Occurrence) : Prop :=
  True

open AT_2.Alarm_Thread.i in
section
theorem «tri:go.1.1» (e : Env) (a : Occurrence) (h : «sem:go.1.1» e a) :
    Triple (M_powerOn e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («go.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.1.2» (e : Env) (a : Occurrence) (h : «sem:go.1.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) :
    Triple (M_powerOn e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.2.1» (e : Env) (a : Occurrence) (h : «sem:go.2.1» e a) :
    Triple (M_powerOn e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («go.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.2.2» (e : Env) (a : Occurrence) (h : «sem:go.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) :
    Triple (M_powerOn e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go» (e : Env) (a : Occurrence) (h : «sem:go» e a) :
    Triple (M_powerOn e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md.1» (e : Env) (a : Occurrence) (h : «sem:md.1» e a) :
    Triple («md.1/Q» e) a («md.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:md.2» (e : Env) (a : Occurrence) (h : «sem:md.2» e a) :
    Triple («md.1/Q» e) a («md.1/Q» e) :=
  (reduce_send_event_port (M := («md.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («md.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:md.3» (e : Env) (a : Occurrence) (h : «sem:md.3» e a) :
    Triple («md.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md» (e : Env) (a : Occurrence) (h : «sem:md» e a) :
    Triple («md.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bw.1» (e : Env) (a : Occurrence) (h : «sem:bw.1» e a) :
    Triple («bw.1/Q» e) a («bw.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:bw.2» (e : Env) (a : Occurrence) (h : «sem:bw.2» e a) :
    Triple («bw.1/Q» e) a («bw.2/Q» e) :=
  reduce_assignment h (fun t h => («bw.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bw.3» (e : Env) (a : Occurrence) (h : «sem:bw.3» e a) :
    Triple («bw.2/Q» e) a («bw.3/Q» e) :=
  reduce_assignment h (fun t h => («bw.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bw.4» (e : Env) (a : Occurrence) (h : «sem:bw.4» e a) :
    Triple («bw.3/Q» e) a («bw.2/Q» e) :=
  (reduce_send_event_port (M := («bw.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bw.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bw.5» (e : Env) (a : Occurrence) (h : «sem:bw.5» e a) :
    Triple («bw.2/Q» e) a («bw.5/Q» e) :=
  reduce_assignment h (fun t h => («bw.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bw.6» (e : Env) (a : Occurrence) (h : «sem:bw.6» e a) :
    Triple («bw.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bw» (e : Env) (a : Occurrence) (h : «sem:bw» e a) :
    Triple («bw.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hlv.1» (e : Env) (a : Occurrence) (h : «sem:hlv.1» e a) :
    Triple («hlv.1/Q» e) a («hlv.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:hlv.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2» e a) :
    Triple («hlv.1/Q» e) a («hlv.2/Q» e) :=
  reduce_assignment h (fun t h => («hlv.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:hlv.3» (e : Env) (a : Occurrence) (h : «sem:hlv.3» e a) :
    Triple («hlv.2/Q» e) a («hlv.3/Q» e) :=
  reduce_assignment h (fun t h => («hlv.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:hlv.4» (e : Env) (a : Occurrence) (h : «sem:hlv.4» e a) :
    Triple («hlv.3/Q» e) a («hlv.2/Q» e) :=
  (reduce_send_event_port (M := («hlv.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («hlv.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:hlv.5» (e : Env) (a : Occurrence) (h : «sem:hlv.5» e a) :
    Triple («hlv.2/Q» e) a («hlv.5/Q» e) :=
  reduce_assignment h (fun t h => («hlv.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:hlv.6» (e : Env) (a : Occurrence) (h : «sem:hlv.6» e a) :
    Triple («hlv.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hlv» (e : Env) (a : Occurrence) (h : «sem:hlv» e a) :
    Triple («hlv.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:dnl.1» (e : Env) (a : Occurrence) (h : «sem:dnl.1» e a) :
    Triple («dnl.1/Q» e) a («dnl.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:dnl.2» (e : Env) (a : Occurrence) (h : «sem:dnl.2» e a) :
    Triple («dnl.1/Q» e) a («dnl.2/Q» e) :=
  reduce_assignment h (fun t h => («dnl.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dnl.3» (e : Env) (a : Occurrence) (h : «sem:dnl.3» e a) :
    Triple («dnl.2/Q» e) a («dnl.3/Q» e) :=
  reduce_assignment h (fun t h => («dnl.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dnl.4» (e : Env) (a : Occurrence) (h : «sem:dnl.4» e a) :
    Triple («dnl.3/Q» e) a («dnl.2/Q» e) :=
  (reduce_send_event_port (M := («dnl.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («dnl.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:dnl.5» (e : Env) (a : Occurrence) (h : «sem:dnl.5» e a) :
    Triple («dnl.2/Q» e) a («dnl.5/Q» e) :=
  reduce_assignment h (fun t h => («dnl.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dnl.6» (e : Env) (a : Occurrence) (h : «sem:dnl.6» e a) :
    Triple («dnl.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:dnl» (e : Env) (a : Occurrence) (h : «sem:dnl» e a) :
    Triple («dnl.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:sec.1» (e : Env) (a : Occurrence) (h : «sem:sec.1» e a) :
    Triple («sec.1/Q» e) a («sec.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:sec.2» (e : Env) (a : Occurrence) (h : «sem:sec.2» e a) :
    Triple («sec.1/Q» e) a («sec.2/Q» e) :=
  reduce_assignment h (fun t h => («sec.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sec.3» (e : Env) (a : Occurrence) (h : «sem:sec.3» e a) :
    Triple («sec.2/Q» e) a («sec.3/Q» e) :=
  reduce_assignment h (fun t h => («sec.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sec.4» (e : Env) (a : Occurrence) (h : «sem:sec.4» e a) :
    Triple («sec.3/Q» e) a («sec.2/Q» e) :=
  (reduce_send_event_port (M := («sec.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («sec.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:sec.5» (e : Env) (a : Occurrence) (h : «sem:sec.5» e a) :
    Triple («sec.2/Q» e) a («sec.5/Q» e) :=
  reduce_assignment h (fun t h => («sec.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:sec.6» (e : Env) (a : Occurrence) (h : «sem:sec.6» e a) :
    Triple («sec.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:sec» (e : Env) (a : Occurrence) (h : «sem:sec» e a) :
    Triple («sec.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er.1» (e : Env) (a : Occurrence) (h : «sem:er.1» e a) :
    Triple («er.1/Q» e) a («er.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:er.2» (e : Env) (a : Occurrence) (h : «sem:er.2» e a) :
    Triple («er.1/Q» e) a («er.1/Q» e) :=
  (reduce_send_event_port (M := («er.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («er.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:er.3» (e : Env) (a : Occurrence) (h : «sem:er.3» e a) :
    Triple («er.1/Q» e) a («er.3/Q» e) :=
  reduce_assignment h (fun t h => («er.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:er.4» (e : Env) (a : Occurrence) (h : «sem:er.4» e a) :
    Triple («er.3/Q» e) a («er.4/Q» e) :=
  reduce_assignment h (fun t h => («er.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:er.5» (e : Env) (a : Occurrence) (h : «sem:er.5» e a) :
    Triple («er.4/Q» e) a («er.3/Q» e) :=
  (reduce_send_event_port (M := («er.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («er.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:er.6» (e : Env) (a : Occurrence) (h : «sem:er.6» e a) :
    Triple («er.3/Q» e) a («er.6/Q» e) :=
  reduce_assignment h (fun t h => («er.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:er.7» (e : Env) (a : Occurrence) (h : «sem:er.7» e a) :
    Triple («er.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er» (e : Env) (a : Occurrence) (h : «sem:er» e a) :
    Triple («er.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lr.1» (e : Env) (a : Occurrence) (h : «sem:lr.1» e a) :
    Triple («lr.1/Q» e) a («lr.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:lr.2» (e : Env) (a : Occurrence) (h : «sem:lr.2» e a) :
    Triple («lr.1/Q» e) a («lr.1/Q» e) :=
  (reduce_send_event_port (M := («lr.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («lr.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:lr.3» (e : Env) (a : Occurrence) (h : «sem:lr.3» e a) :
    Triple («lr.1/Q» e) a («lr.3/Q» e) :=
  reduce_assignment h (fun t h => («lr.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lr.4» (e : Env) (a : Occurrence) (h : «sem:lr.4» e a) :
    Triple («lr.3/Q» e) a («lr.4/Q» e) :=
  reduce_assignment h (fun t h => («lr.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lr.5» (e : Env) (a : Occurrence) (h : «sem:lr.5» e a) :
    Triple («lr.4/Q» e) a («lr.3/Q» e) :=
  (reduce_send_event_port (M := («lr.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («lr.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:lr.6» (e : Env) (a : Occurrence) (h : «sem:lr.6» e a) :
    Triple («lr.3/Q» e) a («lr.6/Q» e) :=
  reduce_assignment h (fun t h => («lr.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lr.7» (e : Env) (a : Occurrence) (h : «sem:lr.7» e a) :
    Triple («lr.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) :
    Triple («lr.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pf.1» (e : Env) (a : Occurrence) (h : «sem:pf.1» e a) :
    Triple («pf.1/Q» e) a («pf.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pf.2» (e : Env) (a : Occurrence) (h : «sem:pf.2» e a) :
    Triple («pf.1/Q» e) a («pf.2/Q» e) :=
  reduce_assignment h (fun t h => («pf.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pf.3» (e : Env) (a : Occurrence) (h : «sem:pf.3» e a) :
    Triple («pf.2/Q» e) a («pf.3/Q» e) :=
  reduce_assignment h (fun t h => («pf.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pf.4» (e : Env) (a : Occurrence) (h : «sem:pf.4» e a) :
    Triple («pf.3/Q» e) a («pf.2/Q» e) :=
  (reduce_send_event_port (M := («pf.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («pf.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pf.5» (e : Env) (a : Occurrence) (h : «sem:pf.5» e a) :
    Triple («pf.2/Q» e) a («pf.5/Q» e) :=
  reduce_assignment h (fun t h => («pf.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pf.6» (e : Env) (a : Occurrence) (h : «sem:pf.6» e a) :
    Triple («pf.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pf» (e : Env) (a : Occurrence) (h : «sem:pf» e a) :
    Triple («pf.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph.1» (e : Env) (a : Occurrence) (h : «sem:ph.1» e a) :
    Triple («ph.1/Q» e) a («ph.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:ph.2» (e : Env) (a : Occurrence) (h : «sem:ph.2» e a) :
    Triple («ph.1/Q» e) a («ph.1/Q» e) :=
  (reduce_send_event_port (M := («ph.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ph.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ph.3» (e : Env) (a : Occurrence) (h : «sem:ph.3» e a) :
    Triple («ph.1/Q» e) a («ph.3/Q» e) :=
  reduce_assignment h (fun t h => («ph.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ph.4» (e : Env) (a : Occurrence) (h : «sem:ph.4» e a) :
    Triple («ph.3/Q» e) a («ph.4/Q» e) :=
  reduce_assignment h (fun t h => («ph.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ph.5» (e : Env) (a : Occurrence) (h : «sem:ph.5» e a) :
    Triple («ph.4/Q» e) a («ph.3/Q» e) :=
  (reduce_send_event_port (M := («ph.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ph.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ph.6» (e : Env) (a : Occurrence) (h : «sem:ph.6» e a) :
    Triple («ph.3/Q» e) a («ph.6/Q» e) :=
  reduce_assignment h (fun t h => («ph.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ph.7» (e : Env) (a : Occurrence) (h : «sem:ph.7» e a) :
    Triple («ph.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) :
    Triple («ph.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:d» (e : Env) (a : Occurrence) (h : «sem:d» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo.1» (e : Env) (a : Occurrence) (h : «sem:btlo.1» e a) :
    Triple («btlo.1/Q» e) a («btlo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:btlo.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2» e a) :
    Triple («btlo.1/Q» e) a («btlo.1/Q» e) :=
  (reduce_send_event_port (M := («btlo.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («btlo.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:btlo.3» (e : Env) (a : Occurrence) (h : «sem:btlo.3» e a) :
    Triple («btlo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo» (e : Env) (a : Occurrence) (h : «sem:btlo» e a) :
    Triple («btlo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:voo» (e : Env) (a : Occurrence) (h : «sem:voo» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:psf» (e : Env) (a : Occurrence) (h : «sem:psf» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bbu» (e : Env) (a : Occurrence) (h : «sem:bbu» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:np.1» (e : Env) (a : Occurrence) (h : «sem:np.1» e a) :
    Triple («np.1/Q» e) a («np.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:np.2» (e : Env) (a : Occurrence) (h : «sem:np.2» e a) :
    Triple («np.1/Q» e) a («np.1/Q» e) :=
  (reduce_send_event_port (M := («np.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («np.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:np» (e : Env) (a : Occurrence) (h : «sem:np» e a) :
    Triple («np.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:uso.1» (e : Env) (a : Occurrence) (h : «sem:uso.1» e a) :
    Triple («uso.1/Q» e) a («uso.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:uso.2» (e : Env) (a : Occurrence) (h : «sem:uso.2» e a) :
    Triple («uso.1/Q» e) a («uso.1/Q» e) :=
  (reduce_send_event_port (M := («uso.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («uso.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:uso.3» (e : Env) (a : Occurrence) (h : «sem:uso.3» e a) :
    Triple («uso.1/Q» e) a («uso.3/Q» e) :=
  reduce_assignment h (fun t h => («uso.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:uso.4» (e : Env) (a : Occurrence) (h : «sem:uso.4» e a) :
    Triple («uso.3/Q» e) a («uso.4/Q» e) :=
  reduce_assignment h (fun t h => («uso.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:uso.5» (e : Env) (a : Occurrence) (h : «sem:uso.5» e a) :
    Triple («uso.4/Q» e) a («uso.3/Q» e) :=
  (reduce_send_event_port (M := («uso.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («uso.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:uso.6» (e : Env) (a : Occurrence) (h : «sem:uso.6» e a) :
    Triple («uso.3/Q» e) a («uso.6/Q» e) :=
  reduce_assignment h (fun t h => («uso.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:uso.7» (e : Env) (a : Occurrence) (h : «sem:uso.7» e a) :
    Triple («uso.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:uso» (e : Env) (a : Occurrence) (h : «sem:uso» e a) :
    Triple («uso.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:dso.1» (e : Env) (a : Occurrence) (h : «sem:dso.1» e a) :
    Triple («dso.1/Q» e) a («dso.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:dso.2» (e : Env) (a : Occurrence) (h : «sem:dso.2» e a) :
    Triple («dso.1/Q» e) a («dso.1/Q» e) :=
  (reduce_send_event_port (M := («dso.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («dso.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:dso.3» (e : Env) (a : Occurrence) (h : «sem:dso.3» e a) :
    Triple («dso.1/Q» e) a («dso.3/Q» e) :=
  reduce_assignment h (fun t h => («dso.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dso.4» (e : Env) (a : Occurrence) (h : «sem:dso.4» e a) :
    Triple («dso.3/Q» e) a («dso.4/Q» e) :=
  reduce_assignment h (fun t h => («dso.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dso.5» (e : Env) (a : Occurrence) (h : «sem:dso.5» e a) :
    Triple («dso.4/Q» e) a («dso.3/Q» e) :=
  (reduce_send_event_port (M := («dso.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («dso.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:dso.6» (e : Env) (a : Occurrence) (h : «sem:dso.6» e a) :
    Triple («dso.3/Q» e) a («dso.6/Q» e) :=
  reduce_assignment h (fun t h => («dso.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dso.7» (e : Env) (a : Occurrence) (h : «sem:dso.7» e a) :
    Triple («dso.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:dso» (e : Env) (a : Occurrence) (h : «sem:dso» e a) :
    Triple («dso.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bub.1» (e : Env) (a : Occurrence) (h : «sem:bub.1» e a) :
    Triple («bub.1/Q» e) a («bub.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:bub.2» (e : Env) (a : Occurrence) (h : «sem:bub.2» e a) :
    Triple («bub.1/Q» e) a («bub.1/Q» e) :=
  (reduce_send_event_port (M := («bub.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bub.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bub.3» (e : Env) (a : Occurrence) (h : «sem:bub.3» e a) :
    Triple («bub.1/Q» e) a («bub.3/Q» e) :=
  reduce_assignment h (fun t h => («bub.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bub.4» (e : Env) (a : Occurrence) (h : «sem:bub.4» e a) :
    Triple («bub.3/Q» e) a («bub.4/Q» e) :=
  reduce_assignment h (fun t h => («bub.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bub.5» (e : Env) (a : Occurrence) (h : «sem:bub.5» e a) :
    Triple («bub.4/Q» e) a («bub.3/Q» e) :=
  (reduce_send_event_port (M := («bub.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bub.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bub.6» (e : Env) (a : Occurrence) (h : «sem:bub.6» e a) :
    Triple («bub.3/Q» e) a («bub.6/Q» e) :=
  reduce_assignment h (fun t h => («bub.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:bub.7» (e : Env) (a : Occurrence) (h : «sem:bub.7» e a) :
    Triple («bub.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bub» (e : Env) (a : Occurrence) (h : «sem:bub» e a) :
    Triple («bub.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:door» (e : Env) (a : Occurrence) (h : «sem:door» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ass.1» (e : Env) (a : Occurrence) (h : «sem:ass.1» e a) :
    Triple («ass.1/Q» e) a («ass.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:ass.2» (e : Env) (a : Occurrence) (h : «sem:ass.2» e a) :
    Triple («ass.1/Q» e) a («ass.1/Q» e) :=
  (reduce_send_event_port (M := («ass.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ass.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ass.3» (e : Env) (a : Occurrence) (h : «sem:ass.3» e a) :
    Triple («ass.1/Q» e) a («ass.3/Q» e) :=
  reduce_assignment h (fun t h => («ass.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ass.4» (e : Env) (a : Occurrence) (h : «sem:ass.4» e a) :
    Triple («ass.3/Q» e) a («ass.4/Q» e) :=
  reduce_assignment h (fun t h => («ass.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ass.5» (e : Env) (a : Occurrence) (h : «sem:ass.5» e a) :
    Triple («ass.4/Q» e) a («ass.3/Q» e) :=
  (reduce_send_event_port (M := («ass.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ass.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ass.6» (e : Env) (a : Occurrence) (h : «sem:ass.6» e a) :
    Triple («ass.3/Q» e) a («ass.6/Q» e) :=
  reduce_assignment h (fun t h => («ass.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ass.7» (e : Env) (a : Occurrence) (h : «sem:ass.7» e a) :
    Triple («ass.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ass» (e : Env) (a : Occurrence) (h : «sem:ass» e a) :
    Triple («ass.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lp.1» (e : Env) (a : Occurrence) (h : «sem:lp.1» e a) :
    Triple («lp.1/Q» e) a («lp.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:lp.2» (e : Env) (a : Occurrence) (h : «sem:lp.2» e a) :
    Triple («lp.1/Q» e) a («lp.1/Q» e) :=
  (reduce_send_event_port (M := («lp.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («lp.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:lp.3» (e : Env) (a : Occurrence) (h : «sem:lp.3» e a) :
    Triple («lp.1/Q» e) a («lp.3/Q» e) :=
  reduce_assignment h (fun t h => («lp.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lp.4» (e : Env) (a : Occurrence) (h : «sem:lp.4» e a) :
    Triple («lp.3/Q» e) a («lp.4/Q» e) :=
  reduce_assignment h (fun t h => («lp.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lp.5» (e : Env) (a : Occurrence) (h : «sem:lp.5» e a) :
    Triple («lp.4/Q» e) a («lp.3/Q» e) :=
  (reduce_send_event_port (M := («lp.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («lp.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:lp.6» (e : Env) (a : Occurrence) (h : «sem:lp.6» e a) :
    Triple («lp.3/Q» e) a («lp.6/Q» e) :=
  reduce_assignment h (fun t h => («lp.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lp.7» (e : Env) (a : Occurrence) (h : «sem:lp.7» e a) :
    Triple («lp.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lp» (e : Env) (a : Occurrence) (h : «sem:lp» e a) :
    Triple («lp.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:baso.1» (e : Env) (a : Occurrence) (h : «sem:baso.1» e a) :
    Triple («baso.1/Q» e) a («baso.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:baso.2» (e : Env) (a : Occurrence) (h : «sem:baso.2» e a) :
    Triple («baso.1/Q» e) a («baso.1/Q» e) :=
  (reduce_send_event_port (M := («baso.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («baso.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:baso.3» (e : Env) (a : Occurrence) (h : «sem:baso.3» e a) :
    Triple («baso.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:baso» (e : Env) (a : Occurrence) (h : «sem:baso» e a) :
    Triple («baso.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bolo.1» (e : Env) (a : Occurrence) (h : «sem:bolo.1» e a) :
    Triple («bolo.1/Q» e) a («bolo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:bolo.2» (e : Env) (a : Occurrence) (h : «sem:bolo.2» e a) :
    Triple («bolo.1/Q» e) a («bolo.1/Q» e) :=
  (reduce_send_event_port (M := («bolo.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («bolo.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:bolo.3» (e : Env) (a : Occurrence) (h : «sem:bolo.3» e a) :
    Triple («bolo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bolo» (e : Env) (a : Occurrence) (h : «sem:bolo» e a) :
    Triple («bolo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:sbo.1» (e : Env) (a : Occurrence) (h : «sem:sbo.1» e a) :
    Triple («sbo.1/Q» e) a («sbo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:sbo.2» (e : Env) (a : Occurrence) (h : «sem:sbo.2» e a) :
    Triple («sbo.1/Q» e) a («sbo.1/Q» e) :=
  (reduce_send_event_port (M := («sbo.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («sbo.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:sbo.3» (e : Env) (a : Occurrence) (h : «sem:sbo.3» e a) :
    Triple («sbo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:sbo» (e : Env) (a : Occurrence) (h : «sem:sbo» e a) :
    Triple («sbo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:basu» (e : Env) (a : Occurrence) (h : «sem:basu» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:bolu» (e : Env) (a : Occurrence) (h : «sem:bolu» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:sbu» (e : Env) (a : Occurrence) (h : «sem:sbu» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset» (e : Env) (a : Occurrence) (h : «sem:reset» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stop» (e : Env) (a : Occurrence) (h : «sem:stop» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:clear.1» (e : Env) (a : Occurrence) (h : «sem:clear.1» e a) :
    Triple (fun _ => True) a («clear.1/Q» e) :=
  reduce_assignment h (fun t h => («clear.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t)))

theorem «tri:clear.2» (e : Env) (a : Occurrence) (h : «sem:clear.2» e a) :
    Triple («clear.1/Q» e) a («clear.2/Q» e) :=
  reduce_assignment h (fun t h => («clear.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.3» (e : Env) (a : Occurrence) (h : «sem:clear.3» e a) :
    Triple («clear.2/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («clear.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.4» (e : Env) (a : Occurrence) (h : «sem:clear.4» e a) :
    Triple («go.1.1/Q» e) a («go.1.1/Q» e) :=
  (reduce_send_event_port (M := («go.1.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («clear.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:clear.5» (e : Env) (a : Occurrence) (h : «sem:clear.5» e a) :
    Triple («go.1.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («clear.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.6» (e : Env) (a : Occurrence) (h : «sem:clear.6» e a) :
    Triple («go.2.1/Q» e) a («go.2.1/Q» e) :=
  (reduce_send_event_port (M := («go.2.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («clear.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:clear.7» (e : Env) (a : Occurrence) (h : «sem:clear.7» e a) :
    Triple («go.2.1/Q» e) a («clear.7/Q» e) :=
  reduce_assignment h (fun t h => («clear.7.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.8» (e : Env) (a : Occurrence) (h : «sem:clear.8» e a) :
    Triple («clear.7/Q» e) a («clear.8/Q» e) :=
  reduce_assignment h (fun t h => («clear.8.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.9» (e : Env) (a : Occurrence) (h : «sem:clear.9» e a) :
    Triple («clear.8/Q» e) a («clear.9/Q» e) :=
  reduce_assignment h (fun t h => («clear.9.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.10» (e : Env) (a : Occurrence) (h : «sem:clear.10» e a) :
    Triple («clear.9/Q» e) a («clear.10/Q» e) :=
  reduce_assignment h (fun t h => («clear.10.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.11» (e : Env) (a : Occurrence) (h : «sem:clear.11» e a) :
    Triple («clear.10/Q» e) a («clear.11/Q» e) :=
  reduce_assignment h (fun t h => («clear.11.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.12» (e : Env) (a : Occurrence) (h : «sem:clear.12» e a) :
    Triple («clear.11/Q» e) a («clear.12/Q» e) :=
  reduce_assignment h (fun t h => («clear.12.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.13» (e : Env) (a : Occurrence) (h : «sem:clear.13» e a) :
    Triple («clear.12/Q» e) a («clear.13/Q» e) :=
  reduce_assignment h (fun t h => («clear.13.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.14» (e : Env) (a : Occurrence) (h : «sem:clear.14» e a) :
    Triple («clear.13/Q» e) a («clear.14/Q» e) :=
  reduce_assignment h (fun t h => («clear.14.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.15» (e : Env) (a : Occurrence) (h : «sem:clear.15» e a) :
    Triple («clear.14/Q» e) a («clear.15/Q» e) :=
  reduce_assignment h (fun t h => («clear.15.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.16» (e : Env) (a : Occurrence) (h : «sem:clear.16» e a) :
    Triple («clear.15/Q» e) a («clear.16/Q» e) :=
  reduce_assignment h (fun t h => («clear.16.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.17» (e : Env) (a : Occurrence) (h : «sem:clear.17» e a) :
    Triple («clear.16/Q» e) a («clear.17/Q» e) :=
  reduce_assignment h (fun t h => («clear.17.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:clear.18» (e : Env) (a : Occurrence) (h : «sem:clear.18» e a) :
    Triple («clear.17/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:clear» (e : Env) (a : Occurrence) (h : «sem:clear» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_normal» (e : Env) (a : Occurrence) (h : «sem:quit_normal» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:go.1.2@go.1.2» (e : Env) (a : Occurrence) (h : «sem:go.1.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:go.1.2@go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:go.1.1» e a1 hs1 p1)
     exact «out:go.1.2@go.1.2» e a2 hs2 p2

theorem «out:go.1.2@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hs1, hs2⟩ := h
     exact «out:go.1.2@go.1» e b1 hs1 (hcb1 hP)

theorem «out:go.2.2@go.2.2» (e : Env) (a : Occurrence) (h : «sem:go.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:go.2.2@go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:go.2.1» e a1 hs1 p1)
     exact «out:go.2.2@go.2.2» e a2 hs2 p2

theorem «out:go.2.2@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hs1, hs2⟩ := h
     exact «out:go.2.2@go.2» e b2 hs2 (hcb2 hP)

theorem «out:md.2@md.2» (e : Env) (a : Occurrence) (h : «sem:md.2» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («md.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:md.2@md» (e : Env) (a : Occurrence) (h : «sem:md» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:md.1» e a1 hs1 p1)
     exact «out:md.2@md.2» e a2 hs2 p2

theorem «out:bw.4@bw.4» (e : Env) (a : Occurrence) (h : «sem:bw.4» e a) (hP : («bw.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:bw.4@bw» (e : Env) (a : Occurrence) (h : «sem:bw» e a) (hP : («bw.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bw.1» e a1 hs1 p1)
     have p3 := hc2 («tri:bw.2» e a2 hs2 p2)
     have p4 := hc3 («tri:bw.3» e a3 hs3 p3)
     exact «out:bw.4@bw.4» e a4 hs4 p4

theorem «out:bw.6@bw.6» (e : Env) (a : Occurrence) (h : «sem:bw.6» e a) (hP : («bw.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:bw.6@bw» (e : Env) (a : Occurrence) (h : «sem:bw» e a) (hP : («bw.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bw.1» e a1 hs1 p1)
     have p3 := hc2 («tri:bw.2» e a2 hs2 p2)
     have p4 := hc3 («tri:bw.3» e a3 hs3 p3)
     have p5 := hc4 («tri:bw.4» e a4 hs4 p4)
     have p6 := hc5 («tri:bw.5» e a5 hs5 p5)
     exact «out:bw.6@bw.6» e a6 hs6 p6

theorem «out:hlv.4@hlv.4» (e : Env) (a : Occurrence) (h : «sem:hlv.4» e a) (hP : («hlv.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:hlv.4@hlv» (e : Env) (a : Occurrence) (h : «sem:hlv» e a) (hP : («hlv.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:hlv.1» e a1 hs1 p1)
     have p3 := hc2 («tri:hlv.2» e a2 hs2 p2)
     have p4 := hc3 («tri:hlv.3» e a3 hs3 p3)
     exact «out:hlv.4@hlv.4» e a4 hs4 p4

theorem «out:hlv.6@hlv.6» (e : Env) (a : Occurrence) (h : «sem:hlv.6» e a) (hP : («hlv.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:hlv.6@hlv» (e : Env) (a : Occurrence) (h : «sem:hlv» e a) (hP : («hlv.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:hlv.1» e a1 hs1 p1)
     have p3 := hc2 («tri:hlv.2» e a2 hs2 p2)
     have p4 := hc3 («tri:hlv.3» e a3 hs3 p3)
     have p5 := hc4 («tri:hlv.4» e a4 hs4 p4)
     have p6 := hc5 («tri:hlv.5» e a5 hs5 p5)
     exact «out:hlv.6@hlv.6» e a6 hs6 p6

theorem «out:dnl.4@dnl.4» (e : Env) (a : Occurrence) (h : «sem:dnl.4» e a) (hP : («dnl.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:dnl.4@dnl» (e : Env) (a : Occurrence) (h : «sem:dnl» e a) (hP : («dnl.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:dnl.1» e a1 hs1 p1)
     have p3 := hc2 («tri:dnl.2» e a2 hs2 p2)
     have p4 := hc3 («tri:dnl.3» e a3 hs3 p3)
     exact «out:dnl.4@dnl.4» e a4 hs4 p4

theorem «out:dnl.6@dnl.6» (e : Env) (a : Occurrence) (h : «sem:dnl.6» e a) (hP : («dnl.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:dnl.6@dnl» (e : Env) (a : Occurrence) (h : «sem:dnl» e a) (hP : («dnl.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:dnl.1» e a1 hs1 p1)
     have p3 := hc2 («tri:dnl.2» e a2 hs2 p2)
     have p4 := hc3 («tri:dnl.3» e a3 hs3 p3)
     have p5 := hc4 («tri:dnl.4» e a4 hs4 p4)
     have p6 := hc5 («tri:dnl.5» e a5 hs5 p5)
     exact «out:dnl.6@dnl.6» e a6 hs6 p6

theorem «out:sec.4@sec.4» (e : Env) (a : Occurrence) (h : «sem:sec.4» e a) (hP : («sec.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:sec.4@sec» (e : Env) (a : Occurrence) (h : «sem:sec» e a) (hP : («sec.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:sec.1» e a1 hs1 p1)
     have p3 := hc2 («tri:sec.2» e a2 hs2 p2)
     have p4 := hc3 («tri:sec.3» e a3 hs3 p3)
     exact «out:sec.4@sec.4» e a4 hs4 p4

theorem «out:sec.6@sec.6» (e : Env) (a : Occurrence) (h : «sem:sec.6» e a) (hP : («sec.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:sec.6@sec» (e : Env) (a : Occurrence) (h : «sem:sec» e a) (hP : («sec.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:sec.1» e a1 hs1 p1)
     have p3 := hc2 («tri:sec.2» e a2 hs2 p2)
     have p4 := hc3 («tri:sec.3» e a3 hs3 p3)
     have p5 := hc4 («tri:sec.4» e a4 hs4 p4)
     have p6 := hc5 («tri:sec.5» e a5 hs5 p5)
     exact «out:sec.6@sec.6» e a6 hs6 p6

theorem «out:er.2@er.2» (e : Env) (a : Occurrence) (h : «sem:er.2» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («er.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:er.2@er» (e : Env) (a : Occurrence) (h : «sem:er» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:er.1» e a1 hs1 p1)
     exact «out:er.2@er.2» e a2 hs2 p2

theorem «out:er.5@er.5» (e : Env) (a : Occurrence) (h : «sem:er.5» e a) (hP : («er.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:er.5@er» (e : Env) (a : Occurrence) (h : «sem:er» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:er.1» e a1 hs1 p1)
     have p3 := hc2 («tri:er.2» e a2 hs2 p2)
     have p4 := hc3 («tri:er.3» e a3 hs3 p3)
     have p5 := hc4 («tri:er.4» e a4 hs4 p4)
     exact «out:er.5@er.5» e a5 hs5 p5

theorem «out:er.7@er.7» (e : Env) (a : Occurrence) (h : «sem:er.7» e a) (hP : («er.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:er.7@er» (e : Env) (a : Occurrence) (h : «sem:er» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:er.1» e a1 hs1 p1)
     have p3 := hc2 («tri:er.2» e a2 hs2 p2)
     have p4 := hc3 («tri:er.3» e a3 hs3 p3)
     have p5 := hc4 («tri:er.4» e a4 hs4 p4)
     have p6 := hc5 («tri:er.5» e a5 hs5 p5)
     have p7 := hc6 («tri:er.6» e a6 hs6 p6)
     exact «out:er.7@er.7» e a7 hs7 p7

theorem «out:lr.2@lr.2» (e : Env) (a : Occurrence) (h : «sem:lr.2» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («lr.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:lr.2@lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lr.1» e a1 hs1 p1)
     exact «out:lr.2@lr.2» e a2 hs2 p2

theorem «out:lr.5@lr.5» (e : Env) (a : Occurrence) (h : «sem:lr.5» e a) (hP : («lr.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:lr.5@lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lr.1» e a1 hs1 p1)
     have p3 := hc2 («tri:lr.2» e a2 hs2 p2)
     have p4 := hc3 («tri:lr.3» e a3 hs3 p3)
     have p5 := hc4 («tri:lr.4» e a4 hs4 p4)
     exact «out:lr.5@lr.5» e a5 hs5 p5

theorem «out:lr.7@lr.7» (e : Env) (a : Occurrence) (h : «sem:lr.7» e a) (hP : («lr.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:lr.7@lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lr.1» e a1 hs1 p1)
     have p3 := hc2 («tri:lr.2» e a2 hs2 p2)
     have p4 := hc3 («tri:lr.3» e a3 hs3 p3)
     have p5 := hc4 («tri:lr.4» e a4 hs4 p4)
     have p6 := hc5 («tri:lr.5» e a5 hs5 p5)
     have p7 := hc6 («tri:lr.6» e a6 hs6 p6)
     exact «out:lr.7@lr.7» e a7 hs7 p7

theorem «out:pf.4@pf.4» (e : Env) (a : Occurrence) (h : «sem:pf.4» e a) (hP : («pf.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pf.4@pf» (e : Env) (a : Occurrence) (h : «sem:pf» e a) (hP : («pf.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pf.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pf.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pf.3» e a3 hs3 p3)
     exact «out:pf.4@pf.4» e a4 hs4 p4

theorem «out:pf.6@pf.6» (e : Env) (a : Occurrence) (h : «sem:pf.6» e a) (hP : («pf.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pf.6@pf» (e : Env) (a : Occurrence) (h : «sem:pf» e a) (hP : («pf.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pf.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pf.2» e a2 hs2 p2)
     have p4 := hc3 («tri:pf.3» e a3 hs3 p3)
     have p5 := hc4 («tri:pf.4» e a4 hs4 p4)
     have p6 := hc5 («tri:pf.5» e a5 hs5 p5)
     exact «out:pf.6@pf.6» e a6 hs6 p6

theorem «out:ph.2@ph.2» (e : Env) (a : Occurrence) (h : «sem:ph.2» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («ph.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:ph.2@ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ph.1» e a1 hs1 p1)
     exact «out:ph.2@ph.2» e a2 hs2 p2

theorem «out:ph.5@ph.5» (e : Env) (a : Occurrence) (h : «sem:ph.5» e a) (hP : («ph.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ph.5@ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ph.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ph.2» e a2 hs2 p2)
     have p4 := hc3 («tri:ph.3» e a3 hs3 p3)
     have p5 := hc4 («tri:ph.4» e a4 hs4 p4)
     exact «out:ph.5@ph.5» e a5 hs5 p5

theorem «out:ph.7@ph.7» (e : Env) (a : Occurrence) (h : «sem:ph.7» e a) (hP : («ph.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ph.7@ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ph.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ph.2» e a2 hs2 p2)
     have p4 := hc3 («tri:ph.3» e a3 hs3 p3)
     have p5 := hc4 («tri:ph.4» e a4 hs4 p4)
     have p6 := hc5 («tri:ph.5» e a5 hs5 p5)
     have p7 := hc6 («tri:ph.6» e a6 hs6 p6)
     exact «out:ph.7@ph.7» e a7 hs7 p7

theorem «out:btlo.2@btlo.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («btlo.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:btlo.2@btlo» (e : Env) (a : Occurrence) (h : «sem:btlo» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:btlo.1» e a1 hs1 p1)
     exact «out:btlo.2@btlo.2» e a2 hs2 p2

theorem «out:np.2@np.2» (e : Env) (a : Occurrence) (h : «sem:np.2» e a) (hP : («np.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («np.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:np.2@np» (e : Env) (a : Occurrence) (h : «sem:np» e a) (hP : («np.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:np.1» e a1 hs1 p1)
     exact «out:np.2@np.2» e a2 hs2 p2

theorem «out:uso.2@uso.2» (e : Env) (a : Occurrence) (h : «sem:uso.2» e a) (hP : («uso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («uso.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:uso.2@uso» (e : Env) (a : Occurrence) (h : «sem:uso» e a) (hP : («uso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:uso.1» e a1 hs1 p1)
     exact «out:uso.2@uso.2» e a2 hs2 p2

theorem «out:uso.5@uso.5» (e : Env) (a : Occurrence) (h : «sem:uso.5» e a) (hP : («uso.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:uso.5@uso» (e : Env) (a : Occurrence) (h : «sem:uso» e a) (hP : («uso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:uso.1» e a1 hs1 p1)
     have p3 := hc2 («tri:uso.2» e a2 hs2 p2)
     have p4 := hc3 («tri:uso.3» e a3 hs3 p3)
     have p5 := hc4 («tri:uso.4» e a4 hs4 p4)
     exact «out:uso.5@uso.5» e a5 hs5 p5

theorem «out:uso.7@uso.7» (e : Env) (a : Occurrence) (h : «sem:uso.7» e a) (hP : («uso.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:uso.7@uso» (e : Env) (a : Occurrence) (h : «sem:uso» e a) (hP : («uso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:uso.1» e a1 hs1 p1)
     have p3 := hc2 («tri:uso.2» e a2 hs2 p2)
     have p4 := hc3 («tri:uso.3» e a3 hs3 p3)
     have p5 := hc4 («tri:uso.4» e a4 hs4 p4)
     have p6 := hc5 («tri:uso.5» e a5 hs5 p5)
     have p7 := hc6 («tri:uso.6» e a6 hs6 p6)
     exact «out:uso.7@uso.7» e a7 hs7 p7

theorem «out:dso.2@dso.2» (e : Env) (a : Occurrence) (h : «sem:dso.2» e a) (hP : («dso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («dso.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:dso.2@dso» (e : Env) (a : Occurrence) (h : «sem:dso» e a) (hP : («dso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:dso.1» e a1 hs1 p1)
     exact «out:dso.2@dso.2» e a2 hs2 p2

theorem «out:dso.5@dso.5» (e : Env) (a : Occurrence) (h : «sem:dso.5» e a) (hP : («dso.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:dso.5@dso» (e : Env) (a : Occurrence) (h : «sem:dso» e a) (hP : («dso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:dso.1» e a1 hs1 p1)
     have p3 := hc2 («tri:dso.2» e a2 hs2 p2)
     have p4 := hc3 («tri:dso.3» e a3 hs3 p3)
     have p5 := hc4 («tri:dso.4» e a4 hs4 p4)
     exact «out:dso.5@dso.5» e a5 hs5 p5

theorem «out:dso.7@dso.7» (e : Env) (a : Occurrence) (h : «sem:dso.7» e a) (hP : («dso.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:dso.7@dso» (e : Env) (a : Occurrence) (h : «sem:dso» e a) (hP : («dso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:dso.1» e a1 hs1 p1)
     have p3 := hc2 («tri:dso.2» e a2 hs2 p2)
     have p4 := hc3 («tri:dso.3» e a3 hs3 p3)
     have p5 := hc4 («tri:dso.4» e a4 hs4 p4)
     have p6 := hc5 («tri:dso.5» e a5 hs5 p5)
     have p7 := hc6 («tri:dso.6» e a6 hs6 p6)
     exact «out:dso.7@dso.7» e a7 hs7 p7

theorem «out:bub.2@bub.2» (e : Env) (a : Occurrence) (h : «sem:bub.2» e a) (hP : («bub.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («bub.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:bub.2@bub» (e : Env) (a : Occurrence) (h : «sem:bub» e a) (hP : («bub.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bub.1» e a1 hs1 p1)
     exact «out:bub.2@bub.2» e a2 hs2 p2

theorem «out:bub.5@bub.5» (e : Env) (a : Occurrence) (h : «sem:bub.5» e a) (hP : («bub.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:bub.5@bub» (e : Env) (a : Occurrence) (h : «sem:bub» e a) (hP : («bub.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bub.1» e a1 hs1 p1)
     have p3 := hc2 («tri:bub.2» e a2 hs2 p2)
     have p4 := hc3 («tri:bub.3» e a3 hs3 p3)
     have p5 := hc4 («tri:bub.4» e a4 hs4 p4)
     exact «out:bub.5@bub.5» e a5 hs5 p5

theorem «out:bub.7@bub.7» (e : Env) (a : Occurrence) (h : «sem:bub.7» e a) (hP : («bub.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:bub.7@bub» (e : Env) (a : Occurrence) (h : «sem:bub» e a) (hP : («bub.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bub.1» e a1 hs1 p1)
     have p3 := hc2 («tri:bub.2» e a2 hs2 p2)
     have p4 := hc3 («tri:bub.3» e a3 hs3 p3)
     have p5 := hc4 («tri:bub.4» e a4 hs4 p4)
     have p6 := hc5 («tri:bub.5» e a5 hs5 p5)
     have p7 := hc6 («tri:bub.6» e a6 hs6 p6)
     exact «out:bub.7@bub.7» e a7 hs7 p7

theorem «out:ass.2@ass.2» (e : Env) (a : Occurrence) (h : «sem:ass.2» e a) (hP : («ass.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («ass.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:ass.2@ass» (e : Env) (a : Occurrence) (h : «sem:ass» e a) (hP : («ass.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ass.1» e a1 hs1 p1)
     exact «out:ass.2@ass.2» e a2 hs2 p2

theorem «out:ass.5@ass.5» (e : Env) (a : Occurrence) (h : «sem:ass.5» e a) (hP : («ass.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ass.5@ass» (e : Env) (a : Occurrence) (h : «sem:ass» e a) (hP : («ass.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ass.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ass.2» e a2 hs2 p2)
     have p4 := hc3 («tri:ass.3» e a3 hs3 p3)
     have p5 := hc4 («tri:ass.4» e a4 hs4 p4)
     exact «out:ass.5@ass.5» e a5 hs5 p5

theorem «out:ass.7@ass.7» (e : Env) (a : Occurrence) (h : «sem:ass.7» e a) (hP : («ass.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ass.7@ass» (e : Env) (a : Occurrence) (h : «sem:ass» e a) (hP : («ass.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ass.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ass.2» e a2 hs2 p2)
     have p4 := hc3 («tri:ass.3» e a3 hs3 p3)
     have p5 := hc4 («tri:ass.4» e a4 hs4 p4)
     have p6 := hc5 («tri:ass.5» e a5 hs5 p5)
     have p7 := hc6 («tri:ass.6» e a6 hs6 p6)
     exact «out:ass.7@ass.7» e a7 hs7 p7

theorem «out:lp.2@lp.2» (e : Env) (a : Occurrence) (h : «sem:lp.2» e a) (hP : («lp.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («lp.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:lp.2@lp» (e : Env) (a : Occurrence) (h : «sem:lp» e a) (hP : («lp.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lp.1» e a1 hs1 p1)
     exact «out:lp.2@lp.2» e a2 hs2 p2

theorem «out:lp.5@lp.5» (e : Env) (a : Occurrence) (h : «sem:lp.5» e a) (hP : («lp.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:lp.5@lp» (e : Env) (a : Occurrence) (h : «sem:lp» e a) (hP : («lp.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lp.1» e a1 hs1 p1)
     have p3 := hc2 («tri:lp.2» e a2 hs2 p2)
     have p4 := hc3 («tri:lp.3» e a3 hs3 p3)
     have p5 := hc4 («tri:lp.4» e a4 hs4 p4)
     exact «out:lp.5@lp.5» e a5 hs5 p5

theorem «out:lp.7@lp.7» (e : Env) (a : Occurrence) (h : «sem:lp.7» e a) (hP : («lp.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:lp.7@lp» (e : Env) (a : Occurrence) (h : «sem:lp» e a) (hP : («lp.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:lp.1» e a1 hs1 p1)
     have p3 := hc2 («tri:lp.2» e a2 hs2 p2)
     have p4 := hc3 («tri:lp.3» e a3 hs3 p3)
     have p5 := hc4 («tri:lp.4» e a4 hs4 p4)
     have p6 := hc5 («tri:lp.5» e a5 hs5 p5)
     have p7 := hc6 («tri:lp.6» e a6 hs6 p6)
     exact «out:lp.7@lp.7» e a7 hs7 p7

theorem «out:baso.2@baso.2» (e : Env) (a : Occurrence) (h : «sem:baso.2» e a) (hP : («baso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («baso.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:baso.2@baso» (e : Env) (a : Occurrence) (h : «sem:baso» e a) (hP : («baso.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:baso.1» e a1 hs1 p1)
     exact «out:baso.2@baso.2» e a2 hs2 p2

theorem «out:bolo.2@bolo.2» (e : Env) (a : Occurrence) (h : «sem:bolo.2» e a) (hP : («bolo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («bolo.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:bolo.2@bolo» (e : Env) (a : Occurrence) (h : «sem:bolo» e a) (hP : («bolo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:bolo.1» e a1 hs1 p1)
     exact «out:bolo.2@bolo.2» e a2 hs2 p2

theorem «out:sbo.2@sbo.2» (e : Env) (a : Occurrence) (h : «sem:sbo.2» e a) (hP : («sbo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («sbo.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:sbo.2@sbo» (e : Env) (a : Occurrence) (h : «sem:sbo» e a) (hP : («sbo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:sbo.1» e a1 hs1 p1)
     exact «out:sbo.2@sbo.2» e a2 hs2 p2

theorem «out:clear.4@clear.4» (e : Env) (a : Occurrence) (h : «sem:clear.4» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:clear.4@clear» (e : Env) (a : Occurrence) (h : «sem:clear» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, hst, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:clear.1» e a1 hs1 p1)
     have p3 := hc2 («tri:clear.2» e a2 hs2 p2)
     have p4 := hc3 («tri:clear.3» e a3 hs3 p3)
     exact «out:clear.4@clear.4» e a4 hs4 p4

theorem «out:clear.6@clear.6» (e : Env) (a : Occurrence) (h : «sem:clear.6» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:clear.6@clear» (e : Env) (a : Occurrence) (h : «sem:clear» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, hst, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:clear.1» e a1 hs1 p1)
     have p3 := hc2 («tri:clear.2» e a2 hs2 p2)
     have p4 := hc3 («tri:clear.3» e a3 hs3 p3)
     have p5 := hc4 («tri:clear.4» e a4 hs4 p4)
     have p6 := hc5 («tri:clear.5» e a5 hs5 p5)
     exact «out:clear.6@clear.6» e a6 hs6 p6

end

/-! ## Its state machine -/

inductive State | powerOn | normal | clearing | done_

inductive Trans
  | go
  | md
  | bw
  | hlv
  | dnl
  | sec
  | er
  | lr
  | pf
  | ph
  | d
  | btlo
  | voo
  | psf
  | bbu
  | np
  | uso
  | dso
  | bub
  | door
  | ass
  | lp
  | baso
  | bolo
  | sbo
  | basu
  | bolu
  | sbu
  | reset
  | stop
  | clear
  | quit_normal

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .normal => (fun _ => True)
  | .clearing => (fun _ => True)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .go => .powerOn
  | .md => .normal
  | .bw => .normal
  | .hlv => .normal
  | .dnl => .normal
  | .sec => .normal
  | .er => .normal
  | .lr => .normal
  | .pf => .normal
  | .ph => .normal
  | .d => .normal
  | .btlo => .normal
  | .voo => .normal
  | .psf => .normal
  | .bbu => .normal
  | .np => .normal
  | .uso => .normal
  | .dso => .normal
  | .bub => .normal
  | .door => .normal
  | .ass => .normal
  | .lp => .normal
  | .baso => .normal
  | .bolo => .normal
  | .sbo => .normal
  | .basu => .normal
  | .bolu => .normal
  | .sbu => .normal
  | .reset => .normal
  | .stop => .normal
  | .clear => .clearing
  | .quit_normal => .normal

def target : Trans → State
  | .go => .normal
  | .md => .normal
  | .bw => .normal
  | .hlv => .normal
  | .dnl => .normal
  | .sec => .normal
  | .er => .normal
  | .lr => .normal
  | .pf => .normal
  | .ph => .normal
  | .d => .normal
  | .btlo => .normal
  | .voo => .normal
  | .psf => .normal
  | .bbu => .normal
  | .np => .normal
  | .uso => .normal
  | .dso => .normal
  | .bub => .normal
  | .door => .normal
  | .ass => .normal
  | .lp => .normal
  | .baso => .normal
  | .bolo => .normal
  | .sbo => .normal
  | .basu => .normal
  | .bolu => .normal
  | .sbu => .normal
  | .reset => .clearing
  | .stop => .clearing
  | .clear => .normal
  | .quit_normal => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .md, o => (X_md e o)
  | .bw, o => (X_bw e o)
  | .hlv, o => (X_hlv e o)
  | .dnl, o => (X_dnl e o)
  | .sec, o => (X_sec e o)
  | .er, o => (X_er e o)
  | .lr, o => (X_lr e o)
  | .pf, o => (X_pf e o)
  | .ph, o => (X_ph e o)
  | .d, o => (X_d e o)
  | .btlo, o => (X_btlo e o)
  | .voo, o => (X_voo e o)
  | .psf, o => (X_psf e o)
  | .bbu, o => (X_bbu e o)
  | .np, o => (X_np e o)
  | .uso, o => (X_uso e o)
  | .dso, o => (X_dso e o)
  | .bub, o => (X_bub e o)
  | .door, o => (X_door e o)
  | .ass, o => (X_ass e o)
  | .lp, o => (X_lp e o)
  | .baso, o => (X_baso e o)
  | .bolo, o => (X_bolo e o)
  | .sbo, o => (X_sbo e o)
  | .basu, o => (X_basu e o)
  | .bolu, o => (X_bolu e o)
  | .sbu, o => (X_sbu e o)
  | .reset, o => (X_reset e o)
  | .stop, o => (X_stop e o)
  | .clear, _ => (fun _ => True)
  | .quit_normal, o => (X_quit_normal e o)

def complete : State → Prop
  | .powerOn => False
  | .normal => True
  | .clearing => False
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .normal => False
  | .clearing => True
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, a => ∃ eff : Occurrence, CarryTest (M_powerOn e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:go» e eff
  | .md, _, a => ∃ eff : Occurrence, CarryTest («md.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:md» e eff
  | .bw, _, a => ∃ eff : Occurrence, CarryTest («bw.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bw» e eff
  | .hlv, _, a => ∃ eff : Occurrence, CarryTest («hlv.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hlv» e eff
  | .dnl, _, a => ∃ eff : Occurrence, CarryTest («dnl.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dnl» e eff
  | .sec, _, a => ∃ eff : Occurrence, CarryTest («sec.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:sec» e eff
  | .er, _, a => ∃ eff : Occurrence, CarryTest («er.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:er» e eff
  | .lr, _, a => ∃ eff : Occurrence, CarryTest («lr.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:lr» e eff
  | .pf, _, a => ∃ eff : Occurrence, CarryTest («pf.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pf» e eff
  | .ph, _, a => ∃ eff : Occurrence, CarryTest («ph.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:ph» e eff
  | .d, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:d» e eff
  | .btlo, _, a => ∃ eff : Occurrence, CarryTest («btlo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:btlo» e eff
  | .voo, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:voo» e eff
  | .psf, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:psf» e eff
  | .bbu, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bbu» e eff
  | .np, _, a => ∃ eff : Occurrence, CarryTest («np.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:np» e eff
  | .uso, _, a => ∃ eff : Occurrence, CarryTest («uso.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:uso» e eff
  | .dso, _, a => ∃ eff : Occurrence, CarryTest («dso.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dso» e eff
  | .bub, _, a => ∃ eff : Occurrence, CarryTest («bub.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bub» e eff
  | .door, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:door» e eff
  | .ass, _, a => ∃ eff : Occurrence, CarryTest («ass.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:ass» e eff
  | .lp, _, a => ∃ eff : Occurrence, CarryTest («lp.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:lp» e eff
  | .baso, _, a => ∃ eff : Occurrence, CarryTest («baso.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:baso» e eff
  | .bolo, _, a => ∃ eff : Occurrence, CarryTest («bolo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bolo» e eff
  | .sbo, _, a => ∃ eff : Occurrence, CarryTest («sbo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:sbo» e eff
  | .basu, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:basu» e eff
  | .bolu, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:bolu» e eff
  | .sbu, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:sbu» e eff
  | .reset, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset» e eff
  | .stop, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop» e eff
  | .clear, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:clear» e eff
  | .quit_normal, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_normal» e eff

/-- Alarm_Thread.i's state machine as `PO.Machine` sees it. -/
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

open AT_2.Alarm_Thread.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- go:  powerOn -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.go o t → (M_powerOn e) t := fun t h => h.1
    exact fun hP => he ▸ «tri:go» e eff hs (hc (hpre _ hP))
  · -- md:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.md o t → («md.1/Q» e) t := fun t h => («md.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:md» e eff hs (hc (hpre _ hP))
  · -- bw:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bw o t → («bw.1/Q» e) t := fun t h => («bw.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:bw» e eff hs (hc (hpre _ hP))
  · -- hlv:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hlv o t → («hlv.1/Q» e) t := fun t h => («hlv.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:hlv» e eff hs (hc (hpre _ hP))
  · -- dnl:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dnl o t → («dnl.1/Q» e) t := fun t h => («dnl.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:dnl» e eff hs (hc (hpre _ hP))
  · -- sec:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.sec o t → («sec.1/Q» e) t := fun t h => («sec.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:sec» e eff hs (hc (hpre _ hP))
  · -- er:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.er o t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:er» e eff hs (hc (hpre _ hP))
  · -- lr:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.lr o t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:lr» e eff hs (hc (hpre _ hP))
  · -- pf:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pf o t → («pf.1/Q» e) t := fun t h => («pf.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:pf» e eff hs (hc (hpre _ hP))
  · -- ph:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.ph o t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:ph» e eff hs (hc (hpre _ hP))
  · -- d:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.d o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:d» e eff hs (hc (hpre _ hP))
  · -- btlo:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.btlo o t → («btlo.1/Q» e) t := fun t h => («btlo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:btlo» e eff hs (hc (hpre _ hP))
  · -- voo:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.voo o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:voo» e eff hs (hc (hpre _ hP))
  · -- psf:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.psf o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:psf» e eff hs (hc (hpre _ hP))
  · -- bbu:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bbu o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:bbu» e eff hs (hc (hpre _ hP))
  · -- np:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.np o t → («np.1/Q» e) t := fun t h => («np.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:np» e eff hs (hc (hpre _ hP))
  · -- uso:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.uso o t → («uso.1/Q» e) t := fun t h => («uso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:uso» e eff hs (hc (hpre _ hP))
  · -- dso:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dso o t → («dso.1/Q» e) t := fun t h => («dso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:dso» e eff hs (hc (hpre _ hP))
  · -- bub:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bub o t → («bub.1/Q» e) t := fun t h => («bub.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:bub» e eff hs (hc (hpre _ hP))
  · -- door:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.door o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:door» e eff hs (hc (hpre _ hP))
  · -- ass:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.ass o t → («ass.1/Q» e) t := fun t h => («ass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:ass» e eff hs (hc (hpre _ hP))
  · -- lp:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.lp o t → («lp.1/Q» e) t := fun t h => («lp.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:lp» e eff hs (hc (hpre _ hP))
  · -- baso:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.baso o t → («baso.1/Q» e) t := fun t h => («baso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:baso» e eff hs (hc (hpre _ hP))
  · -- bolo:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bolo o t → («bolo.1/Q» e) t := fun t h => («bolo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:bolo» e eff hs (hc (hpre _ hP))
  · -- sbo:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.sbo o t → («sbo.1/Q» e) t := fun t h => («sbo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:sbo» e eff hs (hc (hpre _ hP))
  · -- basu:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.basu o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:basu» e eff hs (hc (hpre _ hP))
  · -- bolu:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.bolu o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:bolu» e eff hs (hc (hpre _ hP))
  · -- sbu:  normal -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.sbu o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:sbu» e eff hs (hc (hpre _ hP))
  · -- reset:  normal -> clearing
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:reset» e eff hs (hc (hpre _ hP))
  · -- stop:  normal -> clearing
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stop» e eff hs (hc (hpre _ hP))
  · -- clear:  clearing -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.clear o t → (fun _ => True) t := fun t h => h.2
    exact fun hP => he ▸ «tri:clear» e eff hs (hc (hpre _ hP))
  · -- quit_normal:  normal -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_normal o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_normal» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Alarm_Thread.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact ⟨.clear, rfl, fun _ => trivial⟩
    · exact hs.elim

/-- **Alarm_Thread.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem AT_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open AT_2.Alarm_Thread.i in
/-- Whenever `go` is taken, its send `go.1.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:go.1.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.go) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.go (r.stateOcc i) t → (M_powerOn e) t := fun t h => h.1
  exact «out:go.1.2@go» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `go` is taken, its send `go.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:go.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.go) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.go (r.stateOcc i) t → (M_powerOn e) t := fun t h => h.1
  exact «out:go.2.2@go» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `md` is taken, its send `md.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:md.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.md) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.md (r.stateOcc i) t → («md.1/Q» e) t := fun t h => («md.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:md.2@md» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bw` is taken, its send `bw.4` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:bw.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bw) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bw (r.stateOcc i) t → («bw.1/Q» e) t := fun t h => («bw.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bw.4@bw» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bw` is taken, its send `bw.6` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:bw.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bw) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bw (r.stateOcc i) t → («bw.1/Q» e) t := fun t h => («bw.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bw.6@bw» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `hlv` is taken, its send `hlv.4` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:hlv.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.hlv) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.hlv (r.stateOcc i) t → («hlv.1/Q» e) t := fun t h => («hlv.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:hlv.4@hlv» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `hlv` is taken, its send `hlv.6` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:hlv.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.hlv) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.hlv (r.stateOcc i) t → («hlv.1/Q» e) t := fun t h => («hlv.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:hlv.6@hlv» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `dnl` is taken, its send `dnl.4` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:dnl.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.dnl) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.dnl (r.stateOcc i) t → («dnl.1/Q» e) t := fun t h => («dnl.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:dnl.4@dnl» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `dnl` is taken, its send `dnl.6` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:dnl.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.dnl) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.dnl (r.stateOcc i) t → («dnl.1/Q» e) t := fun t h => («dnl.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:dnl.6@dnl» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `sec` is taken, its send `sec.4` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:sec.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sec) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.sec (r.stateOcc i) t → («sec.1/Q» e) t := fun t h => («sec.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:sec.4@sec» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `sec` is taken, its send `sec.6` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:sec.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sec) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.sec (r.stateOcc i) t → («sec.1/Q» e) t := fun t h => («sec.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:sec.6@sec» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `er` is taken, its send `er.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:er.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.er) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.er (r.stateOcc i) t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:er.2@er» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `er` is taken, its send `er.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:er.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.er) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.er (r.stateOcc i) t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:er.5@er» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `er` is taken, its send `er.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:er.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.er) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.er (r.stateOcc i) t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:er.7@er» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lr` is taken, its send `lr.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:lr.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lr) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lr (r.stateOcc i) t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lr.2@lr» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lr` is taken, its send `lr.5` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:lr.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lr) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lr (r.stateOcc i) t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lr.5@lr» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lr` is taken, its send `lr.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:lr.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lr) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lr (r.stateOcc i) t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lr.7@lr» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `pf` is taken, its send `pf.4` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:pf.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pf) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pf (r.stateOcc i) t → («pf.1/Q» e) t := fun t h => («pf.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:pf.4@pf» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `pf` is taken, its send `pf.6` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:pf.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pf) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pf (r.stateOcc i) t → («pf.1/Q» e) t := fun t h => («pf.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:pf.6@pf» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ph` is taken, its send `ph.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:ph.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ph) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ph (r.stateOcc i) t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ph.2@ph» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ph` is taken, its send `ph.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:ph.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ph) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ph (r.stateOcc i) t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ph.5@ph» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ph` is taken, its send `ph.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:ph.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ph) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ph (r.stateOcc i) t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ph.7@ph» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `btlo` is taken, its send `btlo.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:btlo.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.btlo) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.btlo (r.stateOcc i) t → («btlo.1/Q» e) t := fun t h => («btlo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:btlo.2@btlo» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `np` is taken, its send `np.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:np.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.np) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.np (r.stateOcc i) t → («np.1/Q» e) t := fun t h => («np.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:np.2@np» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `uso` is taken, its send `uso.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:uso.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.uso) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.uso (r.stateOcc i) t → («uso.1/Q» e) t := fun t h => («uso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:uso.2@uso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `uso` is taken, its send `uso.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:uso.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.uso) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.uso (r.stateOcc i) t → («uso.1/Q» e) t := fun t h => («uso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:uso.5@uso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `uso` is taken, its send `uso.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:uso.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.uso) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.uso (r.stateOcc i) t → («uso.1/Q» e) t := fun t h => («uso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:uso.7@uso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `dso` is taken, its send `dso.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:dso.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.dso) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.dso (r.stateOcc i) t → («dso.1/Q» e) t := fun t h => («dso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:dso.2@dso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `dso` is taken, its send `dso.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:dso.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.dso) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.dso (r.stateOcc i) t → («dso.1/Q» e) t := fun t h => («dso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:dso.5@dso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `dso` is taken, its send `dso.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:dso.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.dso) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.dso (r.stateOcc i) t → («dso.1/Q» e) t := fun t h => («dso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:dso.7@dso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bub` is taken, its send `bub.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:bub.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bub) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bub (r.stateOcc i) t → («bub.1/Q» e) t := fun t h => («bub.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bub.2@bub» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bub` is taken, its send `bub.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:bub.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bub) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bub (r.stateOcc i) t → («bub.1/Q» e) t := fun t h => («bub.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bub.5@bub» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bub` is taken, its send `bub.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:bub.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bub) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bub (r.stateOcc i) t → («bub.1/Q» e) t := fun t h => («bub.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bub.7@bub» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ass` is taken, its send `ass.2` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:ass.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ass) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ass (r.stateOcc i) t → («ass.1/Q» e) t := fun t h => («ass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ass.2@ass» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ass` is taken, its send `ass.5` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:ass.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ass) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ass (r.stateOcc i) t → («ass.1/Q» e) t := fun t h => («ass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ass.5@ass» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ass` is taken, its send `ass.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:ass.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ass) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ass (r.stateOcc i) t → («ass.1/Q» e) t := fun t h => («ass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ass.7@ass» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lp` is taken, its send `lp.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:lp.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lp) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lp (r.stateOcc i) t → («lp.1/Q» e) t := fun t h => («lp.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lp.2@lp» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lp` is taken, its send `lp.5` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:lp.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lp) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lp (r.stateOcc i) t → («lp.1/Q» e) t := fun t h => («lp.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lp.5@lp» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lp` is taken, its send `lp.7` via `log_fault` is performed, (`log_fault` has no guaranty). -/
theorem «sends:lp.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lp) :
    ∃ snd : Occurrence, Occurs e.log_fault (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lp (r.stateOcc i) t → («lp.1/Q» e) t := fun t h => («lp.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:lp.7@lp» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `baso` is taken, its send `baso.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:baso.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.baso) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.baso (r.stateOcc i) t → («baso.1/Q» e) t := fun t h => («baso.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:baso.2@baso» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `bolo` is taken, its send `bolo.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:bolo.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.bolo) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.bolo (r.stateOcc i) t → («bolo.1/Q» e) t := fun t h => («bolo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:bolo.2@bolo» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `sbo` is taken, its send `sbo.2` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:sbo.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sbo) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.sbo (r.stateOcc i) t → («sbo.1/Q» e) t := fun t h => («sbo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:sbo.2@sbo» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `clear` is taken, its send `clear.4` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:clear.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.clear) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.clear (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:clear.4@clear» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `clear` is taken, its send `clear.6` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:clear.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.clear) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.clear (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:clear.6@clear» e eff hs (hc (hpre _ hP))

end AT
