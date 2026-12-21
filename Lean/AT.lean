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

- `machine`:  Alarm_Thread.i's state machine as `PO.Machine` sees it:  10 states, 8 of them complete,
  and 17 transitions;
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
  priming_failure : Occurrence
  cp_reset_alarm : Occurrence
  drug_not_in_library : Occurrence
  defective_btty : Occurrence
  low_battery_warning : Occurrence
  voltage_oor : Occurrence
  basal_overinfusion : Occurrence
  bolus_overinfusion : Occurrence
  square_bolus_overinfusion : Occurrence
  basal_underinfusion : Occurrence
  bolus_underinfusion : Occurrence
  square_bolus_underinfusion : Occurrence
  MAX_DOSE_INFUSED : KerML.Root.Element
  iPCA_Assertions : Occurrence
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  PUMP_OVERHEATED : KerML.Root.Element
  UPSTREAM_OCCLUSION : KerML.Root.Element
  DOWNSTREAM_OCCLUSION : KerML.Root.Element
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
  BASAL_OVER_INFUSION : KerML.Root.Element
  BOLUS_OVER_INFUSION : KerML.Root.Element
  SQUARE_OVER_INFUSION : KerML.Root.Element
  BASAL_UNDER_INFUSION : KerML.Root.Element
  BOLUS_UNDER_INFUSION : KerML.Root.Element
  SQUARE_UNDER_INFUSION : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  door_open : Occurrence
  DOOR_OPEN : KerML.Root.Element
  currentAlarm : KerML.Root.Element
  Alarm_Thread : Occurrence
  currentWarning : KerML.Root.Element
  quit : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  alarm : Occurrence
  warning : Occurrence
  pump_at_KVO_rate : Occurrence
  TM_FAIL : KerML.Root.Element
  RAM_FAIL : KerML.Root.Element
  ROM_FAIL : KerML.Root.Element
  CPU_FAIL : KerML.Root.Element
  AIR_IN_LINE : KerML.Root.Element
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
    (Assert.DSLCond.toCond basal_overinfusion) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    BASAL_OVER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    bolus_overinfusion) condNow → Assert.DSLEq.eq (Get iPCA_Assertions BOLUS_OVER_INFUSION condNow)
    trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond square_bolus_overinfusion)
    condNow → Assert.DSLEq.eq (Get iPCA_Assertions SQUARE_OVER_INFUSION condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond basal_underinfusion) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions BASAL_UNDER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond bolus_underinfusion) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions BOLUS_UNDER_INFUSION condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond square_bolus_underinfusion) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions SQUARE_UNDER_INFUSION condNow) trueItem) (Assert.DSLEq.eq (GetIn door_open itm
    value condNow) (Get iPCA_Assertions DOOR_OPEN condNow))))))))))))))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `go`'s frame:  the conjuncts of its P no branch writes. -/
def «go/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.NO_ALARM condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NO_WARNING condNow) trueItem)))

/-- `md.2`'s frame:  the conjuncts of its P no branch writes. -/
def «md.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (interpAt (Assert.DSLCond.toCond e.max_dose_warning) condNow)

/-- `hlv.2`'s frame:  the conjuncts of its P no branch writes. -/
def «hlv.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) condNow)

/-- `er.2`'s frame:  the conjuncts of its P no branch writes. -/
def «er.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (interpAt (Assert.DSLCond.toCond e.empty_res) condNow)

/-- `lr.2`'s frame:  the conjuncts of its P no branch writes. -/
def «lr.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (interpAt (Assert.DSLCond.toCond e.low_res) condNow)

/-- `pf.2`'s frame:  the conjuncts of its P no branch writes. -/
def «pf.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (interpAt (Assert.DSLCond.toCond e.priming_failure) condNow)

/-- `ph.2`'s frame:  the conjuncts of its P no branch writes. -/
def «ph.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow)

/-- `d.2`'s frame:  the conjuncts of its P no branch writes. -/
def «d.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (interpAt (Assert.DSLCond.toCond e.defective_btty) condNow)

/-- `btlo.2`'s frame:  the conjuncts of its P no branch writes. -/
def «btlo.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (interpAt (Assert.DSLCond.toCond e.low_battery_warning) condNow)

/-- `reset_max_dose.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_max_dose.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_hard_limit.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_hard_limit.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_empty.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_empty.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_low.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_low.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_prime_fail.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_prime_fail.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_pump_hot.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_pump_hot.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `reset_btty.2`'s frame:  the conjuncts of its P no branch writes. -/
def «reset_btty.2/F» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow

/-- `M_powerOn`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true and I[[iPCA_Assertions::NO_WARNING,now]] = true >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.NO_ALARM condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NO_WARNING condNow) trueItem)))

/-- `M_normal`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >> -/
def M_normal (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow)
    (enumItem "WarningType" "No_Warning"))

/-- `M_max_dose`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >> -/
def M_max_dose (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "at_max_drug_per_hour")

/-- `M_hard_limit`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >> -/
def M_hard_limit (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "hard_limit_violated")

/-- `M_empty`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >> -/
def M_empty (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Empty_Reservoir")

/-- `M_low`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >> -/
def M_low (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Low_Reservoir")

/-- `M_prime_fail`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >> -/
def M_prime_fail (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Priming_Failure")

/-- `M_pump_hot`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >> -/
def M_pump_hot (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Pump_Overheated")

/-- `M_btty`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >> -/
def M_btty (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Defective_Battery")) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow)
    (enumItem "AlarmType" "Low_Battery"))

/-- `md`'s condition (its source's occurrence `o`). -/
def X_md (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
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
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `hlv`'s condition (its source's occurrence `o`). -/
def X_hlv (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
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
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `er`'s condition (its source's occurrence `o`). -/
def X_er (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `lr`'s condition (its source's occurrence `o`). -/
def X_lr (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `pf`'s condition (its source's occurrence `o`). -/
def X_pf (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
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
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `ph`'s condition (its source's occurrence `o`). -/
def X_ph (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `d`'s condition (its source's occurrence `o`). -/
def X_d (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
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
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `btlo`'s condition (its source's occurrence `o`). -/
def X_btlo (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.max_dose_warning e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violation)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violation e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u)))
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
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

/-- `reset_max_dose`'s condition (its source's occurrence `o`). -/
def X_reset_max_dose (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_hard_limit`'s condition (its source's occurrence `o`). -/
def X_reset_hard_limit (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_empty`'s condition (its source's occurrence `o`). -/
def X_reset_empty (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_low`'s condition (its source's occurrence `o`). -/
def X_reset_low (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_prime_fail`'s condition (its source's occurrence `o`). -/
def X_reset_prime_fail (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_pump_hot`'s condition (its source's occurrence `o`). -/
def X_reset_pump_hot (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `reset_btty`'s condition (its source's occurrence `o`). -/
def X_reset_btty (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_reset_alarm e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_reset_alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_reset_alarm e.incomingBuffer e.elements u))))

/-- `quit_normal`'s condition (its source's occurrence `o`). -/
def X_quit_normal (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.max_dose_warning e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_res e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.priming_failure e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_hpt e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.defective_btty) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.defective_btty e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_battery_warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_battery_warning e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))))))))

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

/-- `go.3/P`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and (I[[iPCA_Assertions::NO_ALARM,now]] = true) and (I[[iPCA_Assertions::NO_WARNING,now]] = true) >> -/
def «go.3/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.NO_ALARM condNow) trueItem) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.NO_WARNING condNow) trueItem)))

/-- `md.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and max_dose_warning@now >> -/
def «md.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.max_dose_warning) condNow))

/-- `md.2.1.1/W`:  << (WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour >> -/
def «md.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "at_max_drug_per_hour") (enumItem "WarningType"
    "at_max_drug_per_hour")

/-- `md.2.2.1/Q`:  << I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >> -/
def «md.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType"
    "at_max_drug_per_hour")

/-- `md.2.4/P`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and max_dose_warning@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour) >> -/
def «md.2.4/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.max_dose_warning) condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow)
    (enumItem "WarningType" "at_max_drug_per_hour")))

/-- `pump_at_KVO_rate/M`:  << PUMP_KVO() >> -/
def «pump_at_KVO_rate/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_OVER_INFUSION condNow)
    trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BOLUS_OVER_INFUSION
    condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_OVER_INFUSION condNow) trueItem) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DOSE_INFUSED condNow) trueItem) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.BATTERY_VOLTAGE condNow)) (realOf (Get e.iPCA_Properties
    e.Low_Battery_Voltage condNow))))))

/-- `hlv.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and hard_limit_violation@now >> -/
def «hlv.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.hard_limit_violation) condNow))

/-- `hlv.2.1.1/W`:  << (WarningType::hard_limit_violated) = WarningType::hard_limit_violated >> -/
def «hlv.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "hard_limit_violated") (enumItem "WarningType"
    "hard_limit_violated")

/-- `hlv.2.2.1/Q`:  << I[[warning::itm::value,now]] = WarningType::hard_limit_violated >> -/
def «hlv.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType"
    "hard_limit_violated")

/-- `hlv.2.3/P`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and hard_limit_violation@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated) >> -/
def «hlv.2.3/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.hard_limit_violation) condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow)
    (enumItem "WarningType" "hard_limit_violated")))

/-- `er.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and empty_res@now >> -/
def «er.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.empty_res) condNow))

/-- `er.2.1.1/W`:  << (AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir >> -/
def «er.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Empty_Reservoir") (enumItem "AlarmType"
    "Empty_Reservoir")

/-- `er.2.2.1/Q`:  << I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >> -/
def «er.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "Empty_Reservoir")

/-- `er.2.4/P`:  << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and empty_res@now and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir) >> -/
def «er.2.4/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_res)
    condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Empty_Reservoir")))

/-- `stop_pumping_completely/M`:  << STOP_PUMP() >> -/
def «stop_pumping_completely/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PUMP_OVERHEATED condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.BATTERY_VOLTAGE condNow))
    (realOf (Get e.iPCA_Properties e.Defective_Battery_Voltage condNow))) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.TM_FAIL condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RAM_FAIL condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.ROM_FAIL condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CPU_FAIL condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.AIR_IN_LINE condNow) trueItem) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.UPSTREAM_OCCLUSION condNow) trueItem)
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.DOWNSTREAM_OCCLUSION condNow)
    trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.EMPTY_RESERVOIR condNow) trueItem)))))))))

/-- `lr.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_res@now >> -/
def «lr.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.low_res) condNow))

/-- `lr.2.1.1/W`:  << (WarningType::Low_Reservoir) = WarningType::Low_Reservoir >> -/
def «lr.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Low_Reservoir") (enumItem "WarningType"
    "Low_Reservoir")

/-- `lr.2.2.1/Q`:  << I[[warning::itm::value,now]] = WarningType::Low_Reservoir >> -/
def «lr.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType" "Low_Reservoir")

/-- `lr.2.3/P`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and low_res@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir) >> -/
def «lr.2.3/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_res)
    condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Low_Reservoir")))

/-- `pf.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and priming_failure@now >> -/
def «pf.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.priming_failure) condNow))

/-- `pf.2.1.1/W`:  << (WarningType::Priming_Failure) = WarningType::Priming_Failure >> -/
def «pf.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "WarningType" "Priming_Failure") (enumItem "WarningType"
    "Priming_Failure")

/-- `pf.2.2.1/Q`:  << I[[warning::itm::value,now]] = WarningType::Priming_Failure >> -/
def «pf.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType"
    "Priming_Failure")

/-- `pf.2.3/P`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and priming_failure@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure) >> -/
def «pf.2.3/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.priming_failure)
    condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "Priming_Failure")))

/-- `ph.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and pump_hpt@now >> -/
def «ph.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.pump_hpt) condNow))

/-- `ph.2.1.1/W`:  << (AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated >> -/
def «ph.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Pump_Overheated") (enumItem "AlarmType"
    "Pump_Overheated")

/-- `ph.2.2.1/Q`:  << I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >> -/
def «ph.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "Pump_Overheated")

/-- `ph.2.4/P`:  << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and pump_hpt@now and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated) >> -/
def «ph.2.4/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_hpt)
    condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Pump_Overheated")))

/-- `d.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and defective_btty@now >> -/
def «d.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.defective_btty) condNow))

/-- `d.2.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >> -/
def «d.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType"
    "Defective_Battery")

/-- `d.2.1.1/W`:  << (AlarmType::Defective_Battery) = AlarmType::Defective_Battery >> -/
def «d.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Defective_Battery") (enumItem "AlarmType"
    "Defective_Battery")

/-- `d.2.2.1/Q`:  << I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >> -/
def «d.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "Defective_Battery")

/-- `d.2.4/P`:  << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and defective_btty@now and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery) >> -/
def «d.2.4/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.defective_btty) condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow)
    (enumItem "AlarmType" "Defective_Battery")))

/-- `btlo.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_battery_warning@now >> -/
def «btlo.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "No_Alarm")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentWarning condNow) (enumItem "WarningType" "No_Warning")) (interpAt
    (Assert.DSLCond.toCond e.low_battery_warning) condNow))

/-- `btlo.2.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >> -/
def «btlo.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType" "Low_Battery")

/-- `btlo.2.1.1/W`:  << (AlarmType::Low_Battery) = AlarmType::Low_Battery >> -/
def «btlo.2.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmType" "Low_Battery") (enumItem "AlarmType" "Low_Battery")

/-- `btlo.2.2.1/Q`:  << I[[alarm::itm::value,now]] = AlarmType::Low_Battery >> -/
def «btlo.2.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "Low_Battery")

/-- `btlo.2.4/P`:  << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and low_battery_warning@now and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) >> -/
def «btlo.2.4/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.low_battery_warning) condNow) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow)
    (enumItem "AlarmType" "Low_Battery")))

/-- `reset_max_dose.1/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now >> -/
def «reset_max_dose.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "at_max_drug_per_hour")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow)

/-- `reset_max_dose.2.1/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >> -/
def «reset_max_dose.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem "WarningType"
    "No_Warning")

/-- `reset_max_dose.2.3/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >> -/
def «reset_max_dose.2.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem "AlarmType" "No_Alarm")

/-- `reset_max_dose.2.5/P`:  << cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >> -/
def «reset_max_dose.2.5/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "No_Warning")) (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow)
    (enumItem "AlarmType" "No_Alarm")))

/-- `reset_hard_limit.1/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now >> -/
def «reset_hard_limit.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "hard_limit_violated")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm)
    condNow)

/-- `reset_empty.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now >> -/
def «reset_empty.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Empty_Reservoir")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow)

/-- `reset_low.1/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now >> -/
def «reset_low.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Low_Reservoir")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow)

/-- `reset_prime_fail.1/Q`:  << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now >> -/
def «reset_prime_fail.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentWarning condNow) (enumItem
    "WarningType" "Priming_Failure")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow)

/-- `reset_pump_hot.1/Q`:  << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now >> -/
def «reset_pump_hot.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm condNow) (enumItem
    "AlarmType" "Pump_Overheated")) (interpAt (Assert.DSLCond.toCond e.cp_reset_alarm) condNow)

/-- `reset_btty.1/Q`:  << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now >> -/
def «reset_btty.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Thread e.currentAlarm
    condNow) (enumItem "AlarmType" "Defective_Battery")) (Assert.DSLEq.eq (Get e.Alarm_Thread
    e.currentAlarm condNow) (enumItem "AlarmType" "Low_Battery"))) (interpAt (Assert.DSLCond.toCond
    e.cp_reset_alarm) condNow)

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
    CarryBranch (M_powerOn e) a b1 ∧ CarryFrame (fun _ => True) b1 a ∧ CarryBranch (M_powerOn e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryThrough («go/F» e) a
    ∧ «sem:go.1» e b1 ∧ «sem:go.2» e b2

/-- What a performance `a` of `md.1`:  `accept AadlEvent via max_dose_warning` does. -/
def «sem:md.1» (e : Env) (a : Occurrence) : Prop :=
  ((«md.1/Q» e) (birth a) → («md.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `md.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour` does. -/
def «sem:md.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«md.2.1.1/W» e) (birth a) → (M_max_dose e) (effectiveEnd a))

/-- What a performance `a` of `md.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::at_max_drug_` does. -/
def «sem:md.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («md.1/Q» e) a a1 ∧ CarryDone (M_max_dose e) a1 a ∧
    «sem:md.2.1.1» e a1

/-- What a performance `a` of `md.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour` does. -/
def «sem:md.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«md.2.1.1/W» e) (birth a) → («md.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `md.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:md.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«md.2.2.1/Q» e) (birth a) → («md.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `md.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::at_max_dr` does. -/
def «sem:md.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («md.1/Q» e) a a1 ∧ Carry («md.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:md.2.2.1» e a1 ∧ «sem:md.2.2.2» e a2

/-- What a performance `a` of `md.2.3.1`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:md.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«md.1/Q» e) (birth a) → («md.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `md.2.3`:  `first start; then send new AadlEvent() via pump_at_KVO_rate; then done;` does. -/
def «sem:md.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («md.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:md.2.3.1» e a1

/-- What a performance `a` of `md.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:md.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 : Occurrence,
    CarryBranch («md.1/Q» e) a b1 ∧ CarryFrame (M_max_dose e) b1 a ∧ CarryBranch («md.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («md.1/Q» e) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryThrough («md.2/F» e) a
    ∧ «sem:md.2.1» e b1 ∧ «sem:md.2.2» e b2 ∧ «sem:md.2.3» e b3

/-- What a performance `a` of `md`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:md» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («md.1/Q» e) a a1 ∧ Carry («md.1/Q» e) a1 a2 ∧ CarryDone (M_max_dose e) a2 a ∧
    «sem:md.1» e a1 ∧ «sem:md.2» e a2

/-- What a performance `a` of `hlv.1`:  `accept AadlEvent via hard_limit_violation` does. -/
def «sem:hlv.1» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.1/Q» e) (birth a) → («hlv.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::hard_limit_violated` does. -/
def «sem:hlv.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.2.1.1/W» e) (birth a) → (M_hard_limit e) (effectiveEnd a))

/-- What a performance `a` of `hlv.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::hard_limit_v` does. -/
def «sem:hlv.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («hlv.1/Q» e) a a1 ∧ CarryDone (M_hard_limit e) a1 a ∧
    «sem:hlv.2.1.1» e a1

/-- What a performance `a` of `hlv.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated` does. -/
def «sem:hlv.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.2.1.1/W» e) (birth a) → («hlv.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `hlv.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:hlv.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«hlv.2.2.1/Q» e) (birth a) → («hlv.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `hlv.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::hard_limi` does. -/
def «sem:hlv.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («hlv.1/Q» e) a a1 ∧ Carry («hlv.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:hlv.2.2.1» e a1 ∧ «sem:hlv.2.2.2» e a2

/-- What a performance `a` of `hlv.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:hlv.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 : Occurrence,
    CarryBranch («hlv.1/Q» e) a b1 ∧ CarryFrame (M_hard_limit e) b1 a ∧ CarryBranch («hlv.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryThrough («hlv.2/F» e) a
    ∧ «sem:hlv.2.1» e b1 ∧ «sem:hlv.2.2» e b2

/-- What a performance `a` of `hlv`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:hlv» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («hlv.1/Q» e) a a1 ∧ Carry («hlv.1/Q» e) a1 a2 ∧ CarryDone (M_hard_limit e) a2 a ∧
    «sem:hlv.1» e a1 ∧ «sem:hlv.2» e a2

/-- What a performance `a` of `er.1`:  `accept AadlEvent via empty_res` does. -/
def «sem:er.1» (e : Env) (a : Occurrence) : Prop :=
  ((«er.1/Q» e) (birth a) → («er.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.2.1.1`:  `assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir` does. -/
def «sem:er.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«er.2.1.1/W» e) (birth a) → (M_empty e) (effectiveEnd a))

/-- What a performance `a` of `er.2.1`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;` does. -/
def «sem:er.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («er.1/Q» e) a a1 ∧ CarryDone (M_empty e) a1 a ∧
    «sem:er.2.1.1» e a1

/-- What a performance `a` of `er.2.2.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir` does. -/
def «sem:er.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«er.2.1.1/W» e) (birth a) → («er.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `er.2.2.2`:  `send alarm.itm via alarm` does. -/
def «sem:er.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«er.2.2.1/Q» e) (birth a) → («er.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `er.2.2`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservo` does. -/
def «sem:er.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («er.1/Q» e) a a1 ∧ Carry («er.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:er.2.2.1» e a1 ∧ «sem:er.2.2.2» e a2

/-- What a performance `a` of `er.2.3.1`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:er.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«er.1/Q» e) (birth a) → («er.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `er.2.3`:  `first start; then send new AadlEvent() via stop_pumping_completely; then done;` does. -/
def «sem:er.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («er.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:er.2.3.1» e a1

/-- What a performance `a` of `er.2`:  `action outputs { first start; then fork concurrently; then alarm_var; then alarm` does. -/
def «sem:er.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 : Occurrence,
    CarryBranch («er.1/Q» e) a b1 ∧ CarryFrame (M_empty e) b1 a ∧ CarryBranch («er.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («er.1/Q» e) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryThrough («er.2/F» e) a
    ∧ «sem:er.2.1» e b1 ∧ «sem:er.2.2» e b2 ∧ «sem:er.2.3» e b3

/-- What a performance `a` of `er`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:er» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («er.1/Q» e) a a1 ∧ Carry («er.1/Q» e) a1 a2 ∧ CarryDone (M_empty e) a2 a ∧
    «sem:er.1» e a1 ∧ «sem:er.2» e a2

/-- What a performance `a` of `lr.1`:  `accept AadlEvent via low_res` does. -/
def «sem:lr.1» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.1/Q» e) (birth a) → («lr.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::Low_Reservoir` does. -/
def «sem:lr.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.2.1.1/W» e) (birth a) → (M_low e) (effectiveEnd a))

/-- What a performance `a` of `lr.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::Low_Reservoi` does. -/
def «sem:lr.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («lr.1/Q» e) a a1 ∧ CarryDone (M_low e) a1 a ∧
    «sem:lr.2.1.1» e a1

/-- What a performance `a` of `lr.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir` does. -/
def «sem:lr.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.2.1.1/W» e) (birth a) → («lr.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `lr.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:lr.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«lr.2.2.1/Q» e) (birth a) → («lr.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `lr.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::Low_Reser` does. -/
def «sem:lr.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («lr.1/Q» e) a a1 ∧ Carry («lr.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:lr.2.2.1» e a1 ∧ «sem:lr.2.2.2» e a2

/-- What a performance `a` of `lr.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:lr.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 : Occurrence,
    CarryBranch («lr.1/Q» e) a b1 ∧ CarryFrame (M_low e) b1 a ∧ CarryBranch («lr.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryThrough («lr.2/F» e) a
    ∧ «sem:lr.2.1» e b1 ∧ «sem:lr.2.2» e b2

/-- What a performance `a` of `lr`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:lr» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («lr.1/Q» e) a a1 ∧ Carry («lr.1/Q» e) a1 a2 ∧ CarryDone (M_low e) a2 a ∧
    «sem:lr.1» e a1 ∧ «sem:lr.2» e a2

/-- What a performance `a` of `pf.1`:  `accept AadlEvent via priming_failure` does. -/
def «sem:pf.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.1/Q» e) (birth a) → («pf.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::Priming_Failure` does. -/
def «sem:pf.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.2.1.1/W» e) (birth a) → (M_prime_fail e) (effectiveEnd a))

/-- What a performance `a` of `pf.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::Priming_Fail` does. -/
def «sem:pf.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («pf.1/Q» e) a a1 ∧ CarryDone (M_prime_fail e) a1 a ∧
    «sem:pf.2.1.1» e a1

/-- What a performance `a` of `pf.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure` does. -/
def «sem:pf.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.2.1.1/W» e) (birth a) → («pf.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pf.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:pf.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pf.2.2.1/Q» e) (birth a) → («pf.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `pf.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::Priming_F` does. -/
def «sem:pf.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («pf.1/Q» e) a a1 ∧ Carry («pf.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:pf.2.2.1» e a1 ∧ «sem:pf.2.2.2» e a2

/-- What a performance `a` of `pf.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:pf.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 : Occurrence,
    CarryBranch («pf.1/Q» e) a b1 ∧ CarryFrame (M_prime_fail e) b1 a ∧ CarryBranch («pf.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryThrough («pf.2/F» e) a
    ∧ «sem:pf.2.1» e b1 ∧ «sem:pf.2.2» e b2

/-- What a performance `a` of `pf`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:pf» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («pf.1/Q» e) a a1 ∧ Carry («pf.1/Q» e) a1 a2 ∧ CarryDone (M_prime_fail e) a2 a ∧
    «sem:pf.1» e a1 ∧ «sem:pf.2» e a2

/-- What a performance `a` of `ph.1`:  `accept AadlEvent via pump_hpt` does. -/
def «sem:ph.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.1/Q» e) (birth a) → («ph.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.2.1.1`:  `assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated` does. -/
def «sem:ph.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.2.1.1/W» e) (birth a) → (M_pump_hot e) (effectiveEnd a))

/-- What a performance `a` of `ph.2.1`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;` does. -/
def «sem:ph.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («ph.1/Q» e) a a1 ∧ CarryDone (M_pump_hot e) a1 a ∧
    «sem:ph.2.1.1» e a1

/-- What a performance `a` of `ph.2.2.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated` does. -/
def «sem:ph.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.2.1.1/W» e) (birth a) → («ph.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ph.2.2.2`:  `send alarm.itm via alarm` does. -/
def «sem:ph.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.2.2.1/Q» e) (birth a) → («ph.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `ph.2.2`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheat` does. -/
def «sem:ph.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («ph.1/Q» e) a a1 ∧ Carry («ph.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:ph.2.2.1» e a1 ∧ «sem:ph.2.2.2» e a2

/-- What a performance `a` of `ph.2.3.1`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:ph.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ph.1/Q» e) (birth a) → («ph.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `ph.2.3`:  `first start; then send new AadlEvent() via stop_pumping_completely; then done;` does. -/
def «sem:ph.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («ph.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:ph.2.3.1» e a1

/-- What a performance `a` of `ph.2`:  `action outputs { first start; then fork concurrently; then alarm_var; then alarm` does. -/
def «sem:ph.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 : Occurrence,
    CarryBranch («ph.1/Q» e) a b1 ∧ CarryFrame (M_pump_hot e) b1 a ∧ CarryBranch («ph.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («ph.1/Q» e) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryThrough («ph.2/F» e) a
    ∧ «sem:ph.2.1» e b1 ∧ «sem:ph.2.2» e b2 ∧ «sem:ph.2.3» e b3

/-- What a performance `a` of `ph`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:ph» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («ph.1/Q» e) a a1 ∧ Carry («ph.1/Q» e) a1 a2 ∧ CarryDone (M_pump_hot e) a2 a ∧
    «sem:ph.1» e a1 ∧ «sem:ph.2» e a2

/-- What a performance `a` of `d.1`:  `accept AadlEvent via defective_btty` does. -/
def «sem:d.1» (e : Env) (a : Occurrence) : Prop :=
  ((«d.1/Q» e) (birth a) → («d.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `d.2.1.1`:  `assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery` does. -/
def «sem:d.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«d.2.1.1/W» e) (birth a) → («d.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `d.2.1`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::Defective_Batter` does. -/
def «sem:d.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («d.1/Q» e) a a1 ∧ CarryDone («d.2.1/Q» e) a1 a ∧
    «sem:d.2.1.1» e a1

/-- What a performance `a` of `d.2.2.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery` does. -/
def «sem:d.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«d.2.1.1/W» e) (birth a) → («d.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `d.2.2.2`:  `send alarm.itm via alarm` does. -/
def «sem:d.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«d.2.2.1/Q» e) (birth a) → («d.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `d.2.2`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Bat` does. -/
def «sem:d.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («d.1/Q» e) a a1 ∧ Carry («d.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:d.2.2.1» e a1 ∧ «sem:d.2.2.2» e a2

/-- What a performance `a` of `d.2.3.1`:  `send new AadlEvent() via stop_pumping_completely` does. -/
def «sem:d.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«d.1/Q» e) (birth a) → («d.1/Q» e) (effectiveEnd a)) ∧ Occurs e.stop_pumping_completely (effectiveEnd a)

/-- What a performance `a` of `d.2.3`:  `first start; then send new AadlEvent() via stop_pumping_completely; then done;` does. -/
def «sem:d.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («d.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:d.2.3.1» e a1

/-- What a performance `a` of `d.2`:  `action outputs { first start; then fork concurrently; then alarm_var; then alarm` does. -/
def «sem:d.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 : Occurrence,
    CarryBranch («d.1/Q» e) a b1 ∧ CarryFrame («d.2.1/Q» e) b1 a ∧ CarryBranch («d.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («d.1/Q» e) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryThrough («d.2/F» e) a
    ∧ «sem:d.2.1» e b1 ∧ «sem:d.2.2» e b2 ∧ «sem:d.2.3» e b3

/-- What a performance `a` of `d`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:d» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («d.1/Q» e) a a1 ∧ Carry («d.1/Q» e) a1 a2 ∧ CarryDone (M_btty e) a2 a ∧
    «sem:d.1» e a1 ∧ «sem:d.2» e a2

/-- What a performance `a` of `btlo.1`:  `accept AadlEvent via low_battery_warning` does. -/
def «sem:btlo.1» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.1/Q» e) (birth a) → («btlo.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `btlo.2.1.1`:  `assign currentAlarm := iPCA_Types::AlarmType::Low_Battery` does. -/
def «sem:btlo.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.2.1.1/W» e) (birth a) → («btlo.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `btlo.2.1`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::Low_Battery; the` does. -/
def «sem:btlo.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («btlo.1/Q» e) a a1 ∧ CarryDone («btlo.2.1/Q» e) a1 a ∧
    «sem:btlo.2.1.1» e a1

/-- What a performance `a` of `btlo.2.2.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery` does. -/
def «sem:btlo.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.2.1.1/W» e) (birth a) → («btlo.2.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `btlo.2.2.2`:  `send alarm.itm via alarm` does. -/
def «sem:btlo.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.2.2.1/Q» e) (birth a) → («btlo.2.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `btlo.2.2`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery {` does. -/
def «sem:btlo.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («btlo.1/Q» e) a a1 ∧ Carry («btlo.2.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:btlo.2.2.1» e a1 ∧ «sem:btlo.2.2.2» e a2

/-- What a performance `a` of `btlo.2.3.1`:  `send new AadlEvent() via pump_at_KVO_rate` does. -/
def «sem:btlo.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«btlo.1/Q» e) (birth a) → («btlo.1/Q» e) (effectiveEnd a)) ∧ Occurs e.pump_at_KVO_rate (effectiveEnd a)

/-- What a performance `a` of `btlo.2.3`:  `first start; then send new AadlEvent() via pump_at_KVO_rate; then done;` does. -/
def «sem:btlo.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («btlo.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:btlo.2.3.1» e a1

/-- What a performance `a` of `btlo.2`:  `action outputs { first start; then fork concurrently; then alarm_var; then alarm` does. -/
def «sem:btlo.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 : Occurrence,
    CarryBranch («btlo.1/Q» e) a b1 ∧ CarryFrame («btlo.2.1/Q» e) b1 a ∧ CarryBranch («btlo.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («btlo.1/Q» e) a b3 ∧ CarryFrame (fun _ => True) b3 a ∧ CarryThrough («btlo.2/F» e) a
    ∧ «sem:btlo.2.1» e b1 ∧ «sem:btlo.2.2» e b2 ∧ «sem:btlo.2.3» e b3

/-- What a performance `a` of `btlo`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:btlo» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («btlo.1/Q» e) a a1 ∧ Carry («btlo.1/Q» e) a1 a2 ∧ CarryDone (M_btty e) a2 a ∧
    «sem:btlo.1» e a1 ∧ «sem:btlo.2» e a2

/-- What a performance `a` of `reset_max_dose.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_max_dose.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_max_dose.1/Q» e) (birth a) → («reset_max_dose.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_max_dose.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_max_dose.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_max_dose.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_max_dose.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_max_dose.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_max_dose.2.1.1» e a1

/-- What a performance `a` of `reset_max_dose.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_max_dose.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_max_dose.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_max_dose.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_max_dose.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_max_dose.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_max_dose.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_max_dose.2.2.1» e a1 ∧ «sem:reset_max_dose.2.2.2» e a2

/-- What a performance `a` of `reset_max_dose.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_max_dose.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_max_dose.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_max_dose.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_max_dose.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_max_dose.2.3.1» e a1

/-- What a performance `a` of `reset_max_dose.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_max_dose.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_max_dose.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_max_dose.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_max_dose.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_max_dose.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_max_dose.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_max_dose.2.4.1» e a1 ∧ «sem:reset_max_dose.2.4.2» e a2

/-- What a performance `a` of `reset_max_dose.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_max_dose.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_max_dose.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_max_dose.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_max_dose.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_max_dose.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_max_dose.2/F» e) a
    ∧ «sem:reset_max_dose.2.1» e b1 ∧ «sem:reset_max_dose.2.2» e b2 ∧ «sem:reset_max_dose.2.3» e b3 ∧ «sem:reset_max_dose.2.4» e b4

/-- What a performance `a` of `reset_max_dose`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_max_dose» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_max_dose.1/Q» e) a a1 ∧ Carry («reset_max_dose.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_max_dose.1» e a1 ∧ «sem:reset_max_dose.2» e a2

/-- What a performance `a` of `reset_hard_limit.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_hard_limit.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_hard_limit.1/Q» e) (birth a) → («reset_hard_limit.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_hard_limit.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_hard_limit.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_hard_limit.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_hard_limit.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_hard_limit.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_hard_limit.2.1.1» e a1

/-- What a performance `a` of `reset_hard_limit.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_hard_limit.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_hard_limit.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_hard_limit.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_hard_limit.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_hard_limit.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_hard_limit.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_hard_limit.2.2.1» e a1 ∧ «sem:reset_hard_limit.2.2.2» e a2

/-- What a performance `a` of `reset_hard_limit.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_hard_limit.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_hard_limit.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_hard_limit.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_hard_limit.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_hard_limit.2.3.1» e a1

/-- What a performance `a` of `reset_hard_limit.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_hard_limit.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_hard_limit.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_hard_limit.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_hard_limit.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_hard_limit.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_hard_limit.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_hard_limit.2.4.1» e a1 ∧ «sem:reset_hard_limit.2.4.2» e a2

/-- What a performance `a` of `reset_hard_limit.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_hard_limit.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_hard_limit.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_hard_limit.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_hard_limit.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_hard_limit.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_hard_limit.2/F» e) a
    ∧ «sem:reset_hard_limit.2.1» e b1 ∧ «sem:reset_hard_limit.2.2» e b2 ∧ «sem:reset_hard_limit.2.3» e b3 ∧ «sem:reset_hard_limit.2.4» e b4

/-- What a performance `a` of `reset_hard_limit`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_hard_limit» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_hard_limit.1/Q» e) a a1 ∧ Carry («reset_hard_limit.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_hard_limit.1» e a1 ∧ «sem:reset_hard_limit.2» e a2

/-- What a performance `a` of `reset_empty.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_empty.1/Q» e) (birth a) → («reset_empty.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_empty.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_empty.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_empty.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_empty.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_empty.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_empty.2.1.1» e a1

/-- What a performance `a` of `reset_empty.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_empty.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_empty.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_empty.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_empty.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_empty.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_empty.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_empty.2.2.1» e a1 ∧ «sem:reset_empty.2.2.2» e a2

/-- What a performance `a` of `reset_empty.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_empty.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_empty.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_empty.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_empty.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_empty.2.3.1» e a1

/-- What a performance `a` of `reset_empty.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_empty.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_empty.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_empty.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_empty.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_empty.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_empty.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_empty.2.4.1» e a1 ∧ «sem:reset_empty.2.4.2» e a2

/-- What a performance `a` of `reset_empty.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_empty.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_empty.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_empty.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_empty.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_empty.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_empty.2/F» e) a
    ∧ «sem:reset_empty.2.1» e b1 ∧ «sem:reset_empty.2.2» e b2 ∧ «sem:reset_empty.2.3» e b3 ∧ «sem:reset_empty.2.4» e b4

/-- What a performance `a` of `reset_empty`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_empty.1/Q» e) a a1 ∧ Carry («reset_empty.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_empty.1» e a1 ∧ «sem:reset_empty.2» e a2

/-- What a performance `a` of `reset_low.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_low.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_low.1/Q» e) (birth a) → («reset_low.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_low.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_low.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_low.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_low.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_low.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_low.2.1.1» e a1

/-- What a performance `a` of `reset_low.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_low.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_low.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_low.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_low.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_low.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_low.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_low.2.2.1» e a1 ∧ «sem:reset_low.2.2.2» e a2

/-- What a performance `a` of `reset_low.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_low.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_low.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_low.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_low.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_low.2.3.1» e a1

/-- What a performance `a` of `reset_low.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_low.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_low.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_low.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_low.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_low.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_low.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_low.2.4.1» e a1 ∧ «sem:reset_low.2.4.2» e a2

/-- What a performance `a` of `reset_low.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_low.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_low.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_low.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_low.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_low.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_low.2/F» e) a
    ∧ «sem:reset_low.2.1» e b1 ∧ «sem:reset_low.2.2» e b2 ∧ «sem:reset_low.2.3» e b3 ∧ «sem:reset_low.2.4» e b4

/-- What a performance `a` of `reset_low`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_low» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_low.1/Q» e) a a1 ∧ Carry («reset_low.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_low.1» e a1 ∧ «sem:reset_low.2» e a2

/-- What a performance `a` of `reset_prime_fail.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_prime_fail.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_prime_fail.1/Q» e) (birth a) → («reset_prime_fail.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_prime_fail.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_prime_fail.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_prime_fail.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_prime_fail.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_prime_fail.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_prime_fail.2.1.1» e a1

/-- What a performance `a` of `reset_prime_fail.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_prime_fail.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_prime_fail.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_prime_fail.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_prime_fail.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_prime_fail.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_prime_fail.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_prime_fail.2.2.1» e a1 ∧ «sem:reset_prime_fail.2.2.2» e a2

/-- What a performance `a` of `reset_prime_fail.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_prime_fail.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_prime_fail.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_prime_fail.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_prime_fail.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_prime_fail.2.3.1» e a1

/-- What a performance `a` of `reset_prime_fail.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_prime_fail.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_prime_fail.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_prime_fail.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_prime_fail.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_prime_fail.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_prime_fail.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_prime_fail.2.4.1» e a1 ∧ «sem:reset_prime_fail.2.4.2» e a2

/-- What a performance `a` of `reset_prime_fail.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_prime_fail.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_prime_fail.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_prime_fail.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_prime_fail.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_prime_fail.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_prime_fail.2/F» e) a
    ∧ «sem:reset_prime_fail.2.1» e b1 ∧ «sem:reset_prime_fail.2.2» e b2 ∧ «sem:reset_prime_fail.2.3» e b3 ∧ «sem:reset_prime_fail.2.4» e b4

/-- What a performance `a` of `reset_prime_fail`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_prime_fail» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_prime_fail.1/Q» e) a a1 ∧ Carry («reset_prime_fail.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_prime_fail.1» e a1 ∧ «sem:reset_prime_fail.2» e a2

/-- What a performance `a` of `reset_pump_hot.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_pump_hot.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_pump_hot.1/Q» e) (birth a) → («reset_pump_hot.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_pump_hot.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_pump_hot.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_pump_hot.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_pump_hot.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_pump_hot.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_pump_hot.2.1.1» e a1

/-- What a performance `a` of `reset_pump_hot.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_pump_hot.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_pump_hot.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_pump_hot.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_pump_hot.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_pump_hot.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_pump_hot.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_pump_hot.2.2.1» e a1 ∧ «sem:reset_pump_hot.2.2.2» e a2

/-- What a performance `a` of `reset_pump_hot.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_pump_hot.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_pump_hot.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_pump_hot.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_pump_hot.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_pump_hot.2.3.1» e a1

/-- What a performance `a` of `reset_pump_hot.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_pump_hot.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_pump_hot.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_pump_hot.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_pump_hot.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_pump_hot.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_pump_hot.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_pump_hot.2.4.1» e a1 ∧ «sem:reset_pump_hot.2.4.2» e a2

/-- What a performance `a` of `reset_pump_hot.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_pump_hot.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_pump_hot.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_pump_hot.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_pump_hot.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_pump_hot.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_pump_hot.2/F» e) a
    ∧ «sem:reset_pump_hot.2.1» e b1 ∧ «sem:reset_pump_hot.2.2» e b2 ∧ «sem:reset_pump_hot.2.3» e b3 ∧ «sem:reset_pump_hot.2.4» e b4

/-- What a performance `a` of `reset_pump_hot`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_pump_hot» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_pump_hot.1/Q» e) a a1 ∧ Carry («reset_pump_hot.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_pump_hot.1» e a1 ∧ «sem:reset_pump_hot.2» e a2

/-- What a performance `a` of `reset_btty.1`:  `accept AadlEvent via cp_reset_alarm` does. -/
def «sem:reset_btty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«reset_btty.1/Q» e) (birth a) → («reset_btty.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_btty.2.1.1`:  `assign currentWarning := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_btty.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («reset_max_dose.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_btty.2.1`:  `first start; then assign currentWarning := iPCA_Types::WarningType::No_Warning; ` does. -/
def «sem:reset_btty.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_btty.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.1/Q» e) a1 a ∧
    «sem:reset_btty.2.1.1» e a1

/-- What a performance `a` of `reset_btty.2.2.1`:  `assign warning.itm.value := iPCA_Types::WarningType::No_Warning` does. -/
def «sem:reset_btty.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/W» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_btty.2.2.2`:  `send warning.itm via warning` does. -/
def «sem:reset_btty.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2.1/Q» e) (birth a) → («go.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.warning (effectiveEnd a)

/-- What a performance `a` of `reset_btty.2.2`:  `first start; then assign warning.itm.value := iPCA_Types::WarningType::No_Warnin` does. -/
def «sem:reset_btty.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_btty.1/Q» e) a a1 ∧ Carry («go.2.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_btty.2.2.1» e a1 ∧ «sem:reset_btty.2.2.2» e a2

/-- What a performance `a` of `reset_btty.2.3.1`:  `assign currentAlarm := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_btty.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («reset_max_dose.2.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_btty.2.3`:  `first start; then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm; then d` does. -/
def «sem:reset_btty.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («reset_btty.1/Q» e) a a1 ∧ CarryDone («reset_max_dose.2.3/Q» e) a1 a ∧
    «sem:reset_btty.2.3.1» e a1

/-- What a performance `a` of `reset_btty.2.4.1`:  `assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm` does. -/
def «sem:reset_btty.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/W» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reset_btty.2.4.2`:  `send alarm.itm via alarm` does. -/
def «sem:reset_btty.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1.1/Q» e) (birth a) → («go.1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm (effectiveEnd a)

/-- What a performance `a` of `reset_btty.2.4`:  `first start; then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm { @A` does. -/
def «sem:reset_btty.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_btty.1/Q» e) a a1 ∧ Carry («go.1.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:reset_btty.2.4.1» e a1 ∧ «sem:reset_btty.2.4.2» e a2

/-- What a performance `a` of `reset_btty.2`:  `action outputs { first start; then fork concurrently; then warning_var; then war` does. -/
def «sem:reset_btty.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 : Occurrence,
    CarryBranch («reset_btty.1/Q» e) a b1 ∧ CarryFrame («reset_max_dose.2.1/Q» e) b1 a ∧ CarryBranch («reset_btty.1/Q» e) a b2 ∧ CarryFrame (fun _ => True) b2 a ∧ CarryBranch («reset_btty.1/Q» e) a b3 ∧ CarryFrame («reset_max_dose.2.3/Q» e) b3 a ∧ CarryBranch («reset_btty.1/Q» e) a b4 ∧ CarryFrame (fun _ => True) b4 a ∧ CarryThrough («reset_btty.2/F» e) a
    ∧ «sem:reset_btty.2.1» e b1 ∧ «sem:reset_btty.2.2» e b2 ∧ «sem:reset_btty.2.3» e b3 ∧ «sem:reset_btty.2.4» e b4

/-- What a performance `a` of `reset_btty`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:reset_btty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («reset_btty.1/Q» e) a a1 ∧ Carry («reset_btty.1/Q» e) a1 a2 ∧ CarryDone (M_normal e) a2 a ∧
    «sem:reset_btty.1» e a1 ∧ «sem:reset_btty.2» e a2

/-- What a performance `a` of `quit_normal`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_normal» (e : Env) (a : Occurrence) : Prop :=
  True

open AT_2.Alarm_Thread.i in
section
theorem «tri:go.1.1» (e : Env) (a : Occurrence) (h : «sem:go.1.1» e a) :
    Triple (M_powerOn e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («go.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.1.2» (e : Env) (a : Occurrence) (h : «sem:go.1.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) :
    Triple (M_powerOn e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.2.1» (e : Env) (a : Occurrence) (h : «sem:go.2.1» e a) :
    Triple (M_powerOn e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («go.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go.2.2» (e : Env) (a : Occurrence) (h : «sem:go.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) :
    Triple (M_powerOn e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:go» (e : Env) (a : Occurrence) (h : «sem:go» e a) :
    Triple (M_powerOn e) a (M_normal e) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     intro hP
     have q1 := hcf1 («tri:go.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:go.2» e b2 hs2 (hcb2 hP))
     have hf : («go/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.2/F», «lr.2/F», «md.2/F», «pf.2/F», «ph.2/F», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («go.3/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.2/F», «lr.2/F», «md.2/F», «pf.2/F», «ph.2/F», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («go.3» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:md.1» (e : Env) (a : Occurrence) (h : «sem:md.1» e a) :
    Triple («md.1/Q» e) a («md.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:md.2.1.1» (e : Env) (a : Occurrence) (h : «sem:md.2.1.1» e a) :
    Triple («md.1/Q» e) a (M_max_dose e) :=
  reduce_assignment h (fun t h => («md.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:md.2.1» (e : Env) (a : Occurrence) (h : «sem:md.2.1» e a) :
    Triple («md.1/Q» e) a (M_max_dose e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:md.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:md.2.2.1» (e : Env) (a : Occurrence) (h : «sem:md.2.2.1» e a) :
    Triple («md.1/Q» e) a («md.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («md.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:md.2.2.2» (e : Env) (a : Occurrence) (h : «sem:md.2.2.2» e a) :
    Triple («md.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md.2.2» (e : Env) (a : Occurrence) (h : «sem:md.2.2» e a) :
    Triple («md.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md.2.3.1» (e : Env) (a : Occurrence) (h : «sem:md.2.3.1» e a) :
    Triple («md.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md.2.3» (e : Env) (a : Occurrence) (h : «sem:md.2.3» e a) :
    Triple («md.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:md.2» (e : Env) (a : Occurrence) (h : «sem:md.2» e a) :
    Triple («md.1/Q» e) a (M_max_dose e) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     intro hP
     have q1 := hcf1 («tri:md.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:md.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:md.2.3» e b3 hs3 (hcb3 hP))
     have hf : («md.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («md.2.4/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («md.2.4» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:md» (e : Env) (a : Occurrence) (h : «sem:md» e a) :
    Triple («md.1/Q» e) a (M_max_dose e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:md.1» e a1 hs1)) hc1 («tri:md.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:hlv.1» (e : Env) (a : Occurrence) (h : «sem:hlv.1» e a) :
    Triple («hlv.1/Q» e) a («hlv.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:hlv.2.1.1» (e : Env) (a : Occurrence) (h : «sem:hlv.2.1.1» e a) :
    Triple («hlv.1/Q» e) a (M_hard_limit e) :=
  reduce_assignment h (fun t h => («hlv.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:hlv.2.1» (e : Env) (a : Occurrence) (h : «sem:hlv.2.1» e a) :
    Triple («hlv.1/Q» e) a (M_hard_limit e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:hlv.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:hlv.2.2.1» (e : Env) (a : Occurrence) (h : «sem:hlv.2.2.1» e a) :
    Triple («hlv.1/Q» e) a («hlv.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («hlv.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:hlv.2.2.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2.2.2» e a) :
    Triple («hlv.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hlv.2.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2.2» e a) :
    Triple («hlv.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hlv.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2» e a) :
    Triple («hlv.1/Q» e) a (M_hard_limit e) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     intro hP
     have q1 := hcf1 («tri:hlv.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:hlv.2.2» e b2 hs2 (hcb2 hP))
     have hf : («hlv.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («hlv.2.3/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («hlv.2.3» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:hlv» (e : Env) (a : Occurrence) (h : «sem:hlv» e a) :
    Triple («hlv.1/Q» e) a (M_hard_limit e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:hlv.1» e a1 hs1)) hc1 («tri:hlv.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:er.1» (e : Env) (a : Occurrence) (h : «sem:er.1» e a) :
    Triple («er.1/Q» e) a («er.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:er.2.1.1» (e : Env) (a : Occurrence) (h : «sem:er.2.1.1» e a) :
    Triple («er.1/Q» e) a (M_empty e) :=
  reduce_assignment h (fun t h => («er.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:er.2.1» (e : Env) (a : Occurrence) (h : «sem:er.2.1» e a) :
    Triple («er.1/Q» e) a (M_empty e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:er.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:er.2.2.1» (e : Env) (a : Occurrence) (h : «sem:er.2.2.1» e a) :
    Triple («er.1/Q» e) a («er.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («er.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:er.2.2.2» (e : Env) (a : Occurrence) (h : «sem:er.2.2.2» e a) :
    Triple («er.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er.2.2» (e : Env) (a : Occurrence) (h : «sem:er.2.2» e a) :
    Triple («er.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er.2.3.1» (e : Env) (a : Occurrence) (h : «sem:er.2.3.1» e a) :
    Triple («er.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er.2.3» (e : Env) (a : Occurrence) (h : «sem:er.2.3» e a) :
    Triple («er.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:er.2» (e : Env) (a : Occurrence) (h : «sem:er.2» e a) :
    Triple («er.1/Q» e) a (M_empty e) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     intro hP
     have q1 := hcf1 («tri:er.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:er.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:er.2.3» e b3 hs3 (hcb3 hP))
     have hf : («er.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («er.2.4/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («er.2.4» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:er» (e : Env) (a : Occurrence) (h : «sem:er» e a) :
    Triple («er.1/Q» e) a (M_empty e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:er.1» e a1 hs1)) hc1 («tri:er.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:lr.1» (e : Env) (a : Occurrence) (h : «sem:lr.1» e a) :
    Triple («lr.1/Q» e) a («lr.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:lr.2.1.1» (e : Env) (a : Occurrence) (h : «sem:lr.2.1.1» e a) :
    Triple («lr.1/Q» e) a (M_low e) :=
  reduce_assignment h (fun t h => («lr.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lr.2.1» (e : Env) (a : Occurrence) (h : «sem:lr.2.1» e a) :
    Triple («lr.1/Q» e) a (M_low e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:lr.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:lr.2.2.1» (e : Env) (a : Occurrence) (h : «sem:lr.2.2.1» e a) :
    Triple («lr.1/Q» e) a («lr.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («lr.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:lr.2.2.2» (e : Env) (a : Occurrence) (h : «sem:lr.2.2.2» e a) :
    Triple («lr.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lr.2.2» (e : Env) (a : Occurrence) (h : «sem:lr.2.2» e a) :
    Triple («lr.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:lr.2» (e : Env) (a : Occurrence) (h : «sem:lr.2» e a) :
    Triple («lr.1/Q» e) a (M_low e) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     intro hP
     have q1 := hcf1 («tri:lr.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:lr.2.2» e b2 hs2 (hcb2 hP))
     have hf : («lr.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («lr.2.3/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («lr.2.3» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) :
    Triple («lr.1/Q» e) a (M_low e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:lr.1» e a1 hs1)) hc1 («tri:lr.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:pf.1» (e : Env) (a : Occurrence) (h : «sem:pf.1» e a) :
    Triple («pf.1/Q» e) a («pf.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pf.2.1.1» (e : Env) (a : Occurrence) (h : «sem:pf.2.1.1» e a) :
    Triple («pf.1/Q» e) a (M_prime_fail e) :=
  reduce_assignment h (fun t h => («pf.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pf.2.1» (e : Env) (a : Occurrence) (h : «sem:pf.2.1» e a) :
    Triple («pf.1/Q» e) a (M_prime_fail e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:pf.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:pf.2.2.1» (e : Env) (a : Occurrence) (h : «sem:pf.2.2.1» e a) :
    Triple («pf.1/Q» e) a («pf.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («pf.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pf.2.2.2» (e : Env) (a : Occurrence) (h : «sem:pf.2.2.2» e a) :
    Triple («pf.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pf.2.2» (e : Env) (a : Occurrence) (h : «sem:pf.2.2» e a) :
    Triple («pf.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pf.2» (e : Env) (a : Occurrence) (h : «sem:pf.2» e a) :
    Triple («pf.1/Q» e) a (M_prime_fail e) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     intro hP
     have q1 := hcf1 («tri:pf.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:pf.2.2» e b2 hs2 (hcb2 hP))
     have hf : («pf.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («pf.2.3/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («pf.2.3» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:pf» (e : Env) (a : Occurrence) (h : «sem:pf» e a) :
    Triple («pf.1/Q» e) a (M_prime_fail e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:pf.1» e a1 hs1)) hc1 («tri:pf.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:ph.1» (e : Env) (a : Occurrence) (h : «sem:ph.1» e a) :
    Triple («ph.1/Q» e) a («ph.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:ph.2.1.1» (e : Env) (a : Occurrence) (h : «sem:ph.2.1.1» e a) :
    Triple («ph.1/Q» e) a (M_pump_hot e) :=
  reduce_assignment h (fun t h => («ph.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ph.2.1» (e : Env) (a : Occurrence) (h : «sem:ph.2.1» e a) :
    Triple («ph.1/Q» e) a (M_pump_hot e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:ph.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:ph.2.2.1» (e : Env) (a : Occurrence) (h : «sem:ph.2.2.1» e a) :
    Triple («ph.1/Q» e) a («ph.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («ph.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:ph.2.2.2» (e : Env) (a : Occurrence) (h : «sem:ph.2.2.2» e a) :
    Triple («ph.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph.2.2» (e : Env) (a : Occurrence) (h : «sem:ph.2.2» e a) :
    Triple («ph.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph.2.3.1» (e : Env) (a : Occurrence) (h : «sem:ph.2.3.1» e a) :
    Triple («ph.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph.2.3» (e : Env) (a : Occurrence) (h : «sem:ph.2.3» e a) :
    Triple («ph.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ph.2» (e : Env) (a : Occurrence) (h : «sem:ph.2» e a) :
    Triple («ph.1/Q» e) a (M_pump_hot e) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     intro hP
     have q1 := hcf1 («tri:ph.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:ph.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:ph.2.3» e b3 hs3 (hcb3 hP))
     have hf : («ph.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («ph.2.4/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («ph.2.4» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) :
    Triple («ph.1/Q» e) a (M_pump_hot e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:ph.1» e a1 hs1)) hc1 («tri:ph.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:d.1» (e : Env) (a : Occurrence) (h : «sem:d.1» e a) :
    Triple («d.1/Q» e) a («d.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:d.2.1.1» (e : Env) (a : Occurrence) (h : «sem:d.2.1.1» e a) :
    Triple («d.1/Q» e) a («d.2.1/Q» e) :=
  reduce_assignment h (fun t h => («d.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:d.2.1» (e : Env) (a : Occurrence) (h : «sem:d.2.1» e a) :
    Triple («d.1/Q» e) a («d.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:d.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:d.2.2.1» (e : Env) (a : Occurrence) (h : «sem:d.2.2.1» e a) :
    Triple («d.1/Q» e) a («d.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («d.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:d.2.2.2» (e : Env) (a : Occurrence) (h : «sem:d.2.2.2» e a) :
    Triple («d.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:d.2.2» (e : Env) (a : Occurrence) (h : «sem:d.2.2» e a) :
    Triple («d.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:d.2.3.1» (e : Env) (a : Occurrence) (h : «sem:d.2.3.1» e a) :
    Triple («d.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:d.2.3» (e : Env) (a : Occurrence) (h : «sem:d.2.3» e a) :
    Triple («d.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:d.2» (e : Env) (a : Occurrence) (h : «sem:d.2» e a) :
    Triple («d.1/Q» e) a (M_btty e) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     intro hP
     have q1 := hcf1 («tri:d.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:d.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:d.2.3» e b3 hs3 (hcb3 hP))
     have hf : («d.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («d.2.4/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («d.2.4» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:d» (e : Env) (a : Occurrence) (h : «sem:d» e a) :
    Triple («d.1/Q» e) a (M_btty e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:d.1» e a1 hs1)) hc1 («tri:d.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:btlo.1» (e : Env) (a : Occurrence) (h : «sem:btlo.1» e a) :
    Triple («btlo.1/Q» e) a («btlo.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:btlo.2.1.1» (e : Env) (a : Occurrence) (h : «sem:btlo.2.1.1» e a) :
    Triple («btlo.1/Q» e) a («btlo.2.1/Q» e) :=
  reduce_assignment h (fun t h => («btlo.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:btlo.2.1» (e : Env) (a : Occurrence) (h : «sem:btlo.2.1» e a) :
    Triple («btlo.1/Q» e) a («btlo.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:btlo.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:btlo.2.2.1» (e : Env) (a : Occurrence) (h : «sem:btlo.2.2.1» e a) :
    Triple («btlo.1/Q» e) a («btlo.2.2.1/Q» e) :=
  reduce_assignment h (fun t h => («btlo.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:btlo.2.2.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2.2.2» e a) :
    Triple («btlo.2.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo.2.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2.2» e a) :
    Triple («btlo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo.2.3.1» (e : Env) (a : Occurrence) (h : «sem:btlo.2.3.1» e a) :
    Triple («btlo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo.2.3» (e : Env) (a : Occurrence) (h : «sem:btlo.2.3» e a) :
    Triple («btlo.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:btlo.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2» e a) :
    Triple («btlo.1/Q» e) a (M_btty e) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     intro hP
     have q1 := hcf1 («tri:btlo.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:btlo.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:btlo.2.3» e b3 hs3 (hcb3 hP))
     have hf : («btlo.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («btlo.2.4/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («btlo.2.4» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:btlo» (e : Env) (a : Occurrence) (h : «sem:btlo» e a) :
    Triple («btlo.1/Q» e) a (M_btty e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:btlo.1» e a1 hs1)) hc1 («tri:btlo.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_max_dose.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («reset_max_dose.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_max_dose.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.1.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_max_dose.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_max_dose.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_max_dose.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_max_dose.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.2.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_max_dose.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_max_dose.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_max_dose.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.2» e a) :
    Triple («reset_max_dose.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_max_dose.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.3.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_max_dose.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_max_dose.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.3» e a) :
    Triple («reset_max_dose.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_max_dose.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_max_dose.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.4.1» e a) :
    Triple («reset_max_dose.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_max_dose.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_max_dose.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_max_dose.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.4» e a) :
    Triple («reset_max_dose.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_max_dose.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2» e a) :
    Triple («reset_max_dose.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_max_dose.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_max_dose.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_max_dose.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_max_dose.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_max_dose.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_max_dose.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_max_dose» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose» e a) :
    Triple («reset_max_dose.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_max_dose.1» e a1 hs1)) hc1 («tri:reset_max_dose.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_hard_limit.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («reset_hard_limit.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_hard_limit.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.1.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_hard_limit.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_hard_limit.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_hard_limit.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_hard_limit.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.2.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_hard_limit.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_hard_limit.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_hard_limit.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.2» e a) :
    Triple («reset_hard_limit.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_hard_limit.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.3.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_hard_limit.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_hard_limit.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.3» e a) :
    Triple («reset_hard_limit.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_hard_limit.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_hard_limit.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.4.1» e a) :
    Triple («reset_hard_limit.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_hard_limit.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_hard_limit.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_hard_limit.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.4» e a) :
    Triple («reset_hard_limit.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_hard_limit.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2» e a) :
    Triple («reset_hard_limit.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_hard_limit.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_hard_limit.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_hard_limit.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_hard_limit.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_hard_limit.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_hard_limit.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_hard_limit» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit» e a) :
    Triple («reset_hard_limit.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_hard_limit.1» e a1 hs1)) hc1 («tri:reset_hard_limit.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_empty.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.1» e a) :
    Triple («reset_empty.1/Q» e) a («reset_empty.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_empty.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.1.1» e a) :
    Triple («reset_empty.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_empty.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_empty.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.1» e a) :
    Triple («reset_empty.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_empty.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_empty.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.2.1» e a) :
    Triple («reset_empty.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_empty.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_empty.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_empty.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.2» e a) :
    Triple («reset_empty.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_empty.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.3.1» e a) :
    Triple («reset_empty.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_empty.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_empty.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.3» e a) :
    Triple («reset_empty.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_empty.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_empty.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.4.1» e a) :
    Triple («reset_empty.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_empty.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_empty.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_empty.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.4» e a) :
    Triple («reset_empty.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_empty.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2» e a) :
    Triple («reset_empty.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_empty.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_empty.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_empty.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_empty.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_empty.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_empty.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_empty» (e : Env) (a : Occurrence) (h : «sem:reset_empty» e a) :
    Triple («reset_empty.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_empty.1» e a1 hs1)) hc1 («tri:reset_empty.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_low.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.1» e a) :
    Triple («reset_low.1/Q» e) a («reset_low.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_low.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.1.1» e a) :
    Triple («reset_low.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_low.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_low.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.1» e a) :
    Triple («reset_low.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_low.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_low.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.2.1» e a) :
    Triple («reset_low.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_low.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_low.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_low.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.2» e a) :
    Triple («reset_low.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_low.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.3.1» e a) :
    Triple («reset_low.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_low.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_low.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.3» e a) :
    Triple («reset_low.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_low.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_low.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.4.1» e a) :
    Triple («reset_low.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_low.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_low.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_low.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.4» e a) :
    Triple («reset_low.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_low.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2» e a) :
    Triple («reset_low.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_low.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_low.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_low.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_low.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_low.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_low.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_low» (e : Env) (a : Occurrence) (h : «sem:reset_low» e a) :
    Triple («reset_low.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_low.1» e a1 hs1)) hc1 («tri:reset_low.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_prime_fail.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («reset_prime_fail.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_prime_fail.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.1.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_prime_fail.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_prime_fail.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_prime_fail.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_prime_fail.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.2.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_prime_fail.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_prime_fail.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_prime_fail.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.2» e a) :
    Triple («reset_prime_fail.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_prime_fail.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.3.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_prime_fail.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_prime_fail.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.3» e a) :
    Triple («reset_prime_fail.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_prime_fail.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_prime_fail.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.4.1» e a) :
    Triple («reset_prime_fail.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_prime_fail.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_prime_fail.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_prime_fail.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.4» e a) :
    Triple («reset_prime_fail.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_prime_fail.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2» e a) :
    Triple («reset_prime_fail.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_prime_fail.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_prime_fail.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_prime_fail.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_prime_fail.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_prime_fail.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_prime_fail.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_prime_fail» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail» e a) :
    Triple («reset_prime_fail.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_prime_fail.1» e a1 hs1)) hc1 («tri:reset_prime_fail.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_pump_hot.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («reset_pump_hot.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_pump_hot.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.1.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_pump_hot.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_pump_hot.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_pump_hot.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_pump_hot.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.2.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_pump_hot.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_pump_hot.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_pump_hot.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.2» e a) :
    Triple («reset_pump_hot.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_pump_hot.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.3.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_pump_hot.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_pump_hot.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.3» e a) :
    Triple («reset_pump_hot.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_pump_hot.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_pump_hot.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.4.1» e a) :
    Triple («reset_pump_hot.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_pump_hot.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_pump_hot.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_pump_hot.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.4» e a) :
    Triple («reset_pump_hot.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_pump_hot.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2» e a) :
    Triple («reset_pump_hot.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_pump_hot.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_pump_hot.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_pump_hot.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_pump_hot.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_pump_hot.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.1/Q», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.1/Q», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_pump_hot.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_pump_hot» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot» e a) :
    Triple («reset_pump_hot.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_pump_hot.1» e a1 hs1)) hc1 («tri:reset_pump_hot.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:reset_btty.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.1» e a) :
    Triple («reset_btty.1/Q» e) a («reset_btty.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:reset_btty.2.1.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.1.1» e a) :
    Triple («reset_btty.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_btty.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_btty.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.1» e a) :
    Triple («reset_btty.1/Q» e) a («reset_max_dose.2.1/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_btty.2.1.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_btty.2.2.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.2.1» e a) :
    Triple («reset_btty.1/Q» e) a («go.2.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_btty.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_btty.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.2.2» e a) :
    Triple («go.2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_btty.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.2» e a) :
    Triple («reset_btty.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_btty.2.3.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.3.1» e a) :
    Triple («reset_btty.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  reduce_assignment h (fun t h => («reset_btty.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_btty.2.3» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.3» e a) :
    Triple («reset_btty.1/Q» e) a («reset_max_dose.2.3/Q» e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:reset_btty.2.3.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:reset_btty.2.4.1» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.4.1» e a) :
    Triple («reset_btty.1/Q» e) a («go.1.1/Q» e) :=
  reduce_assignment h (fun t h => («reset_btty.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:reset_btty.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.4.2» e a) :
    Triple («go.1.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_btty.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.4» e a) :
    Triple («reset_btty.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:reset_btty.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2» e a) :
    Triple («reset_btty.1/Q» e) a (M_normal e) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     intro hP
     have q1 := hcf1 («tri:reset_btty.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:reset_btty.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:reset_btty.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:reset_btty.2.4» e b4 hs4 (hcb4 hP))
     have hf : («reset_btty.2/F» e) (birth a) := by
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.1/Q», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.1/Q», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («reset_max_dose.2.5/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_btty, M_empty, M_hard_limit, M_low, M_max_dose, M_normal, M_powerOn, M_prime_fail, M_pump_hot, «btlo.1/Q», «btlo.2.1.1/W», «btlo.2.1/Q», «btlo.2.2.1/Q», «btlo.2.4/P», «btlo.2/F», «d.1/Q», «d.2.1.1/W», «d.2.1/Q», «d.2.2.1/Q», «d.2.4/P», «d.2/F», «er.1/Q», «er.2.1.1/W», «er.2.2.1/Q», «er.2.4/P», «er.2/F», «go.1.1/Q», «go.1.1/W», «go.2.1/Q», «go.2.1/W», «go.3/P», «go/F», «hlv.1/Q», «hlv.2.1.1/W», «hlv.2.2.1/Q», «hlv.2.3/P», «hlv.2/F», «lr.1/Q», «lr.2.1.1/W», «lr.2.2.1/Q», «lr.2.3/P», «lr.2/F», «md.1/Q», «md.2.1.1/W», «md.2.2.1/Q», «md.2.4/P», «md.2/F», «pf.1/Q», «pf.2.1.1/W», «pf.2.2.1/Q», «pf.2.3/P», «pf.2/F», «ph.1/Q», «ph.2.1.1/W», «ph.2.2.1/Q», «ph.2.4/P», «ph.2/F», «pump_at_KVO_rate/M», «reset_btty.1/Q», «reset_btty.2/F», «reset_empty.1/Q», «reset_empty.2/F», «reset_hard_limit.1/Q», «reset_hard_limit.2/F», «reset_low.1/Q», «reset_low.2/F», «reset_max_dose.1/Q», «reset_max_dose.2.1/Q», «reset_max_dose.2.3/Q», «reset_max_dose.2.5/P», «reset_max_dose.2/F», «reset_prime_fail.1/Q», «reset_prime_fail.2/F», «reset_pump_hot.1/Q», «reset_pump_hot.2/F», «stop_pumping_completely/M»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («reset_btty.2.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:reset_btty» (e : Env) (a : Occurrence) (h : «sem:reset_btty» e a) :
    Triple («reset_btty.1/Q» e) a (M_normal e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:reset_btty.1» e a1 hs1)) hc1 («tri:reset_btty.2» e a2 hs2))
       hd (fun _ h => h)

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
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:go.1.1» e a1 hs1 p1)
     exact «out:go.1.2@go.1.2» e a2 hs2 p2

theorem «out:go.1.2@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     exact «out:go.1.2@go.1» e b1 hs1 (hcb1 hP)

theorem «out:go.2.2@go.2.2» (e : Env) (a : Occurrence) (h : «sem:go.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:go.2.2@go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:go.2.1» e a1 hs1 p1)
     exact «out:go.2.2@go.2.2» e a2 hs2 p2

theorem «out:go.2.2@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (M_powerOn e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     exact «out:go.2.2@go.2» e b2 hs2 (hcb2 hP)

theorem «out:md.2.2.2@md.2.2.2» (e : Env) (a : Occurrence) (h : «sem:md.2.2.2» e a) (hP : («md.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:md.2.2.2@md.2.2» (e : Env) (a : Occurrence) (h : «sem:md.2.2» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:md.2.2.1» e a1 hs1 p1)
     exact «out:md.2.2.2@md.2.2.2» e a2 hs2 p2

theorem «out:md.2.2.2@md.2» (e : Env) (a : Occurrence) (h : «sem:md.2» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:md.2.2.2@md.2.2» e b2 hs2 (hcb2 hP)

theorem «out:md.2.2.2@md» (e : Env) (a : Occurrence) (h : «sem:md» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:md.1» e a1 hs1 p1)
     exact «out:md.2.2.2@md.2» e a2 hs2 p2

theorem «out:md.2.3.1@md.2.3.1» (e : Env) (a : Occurrence) (h : «sem:md.2.3.1» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («md.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:md.2.3.1@md.2.3» (e : Env) (a : Occurrence) (h : «sem:md.2.3» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     exact «out:md.2.3.1@md.2.3.1» e a1 hs1 p1

theorem «out:md.2.3.1@md.2» (e : Env) (a : Occurrence) (h : «sem:md.2» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:md.2.3.1@md.2.3» e b3 hs3 (hcb3 hP)

theorem «out:md.2.3.1@md» (e : Env) (a : Occurrence) (h : «sem:md» e a) (hP : («md.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:md.1» e a1 hs1 p1)
     exact «out:md.2.3.1@md.2» e a2 hs2 p2

theorem «out:hlv.2.2.2@hlv.2.2.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2.2.2» e a) (hP : («hlv.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:hlv.2.2.2@hlv.2.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2.2» e a) (hP : («hlv.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:hlv.2.2.1» e a1 hs1 p1)
     exact «out:hlv.2.2.2@hlv.2.2.2» e a2 hs2 p2

theorem «out:hlv.2.2.2@hlv.2» (e : Env) (a : Occurrence) (h : «sem:hlv.2» e a) (hP : («hlv.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     exact «out:hlv.2.2.2@hlv.2.2» e b2 hs2 (hcb2 hP)

theorem «out:hlv.2.2.2@hlv» (e : Env) (a : Occurrence) (h : «sem:hlv» e a) (hP : («hlv.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:hlv.1» e a1 hs1 p1)
     exact «out:hlv.2.2.2@hlv.2» e a2 hs2 p2

theorem «out:er.2.2.2@er.2.2.2» (e : Env) (a : Occurrence) (h : «sem:er.2.2.2» e a) (hP : («er.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:er.2.2.2@er.2.2» (e : Env) (a : Occurrence) (h : «sem:er.2.2» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:er.2.2.1» e a1 hs1 p1)
     exact «out:er.2.2.2@er.2.2.2» e a2 hs2 p2

theorem «out:er.2.2.2@er.2» (e : Env) (a : Occurrence) (h : «sem:er.2» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:er.2.2.2@er.2.2» e b2 hs2 (hcb2 hP)

theorem «out:er.2.2.2@er» (e : Env) (a : Occurrence) (h : «sem:er» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:er.1» e a1 hs1 p1)
     exact «out:er.2.2.2@er.2» e a2 hs2 p2

theorem «out:er.2.3.1@er.2.3.1» (e : Env) (a : Occurrence) (h : «sem:er.2.3.1» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («er.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:er.2.3.1@er.2.3» (e : Env) (a : Occurrence) (h : «sem:er.2.3» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     exact «out:er.2.3.1@er.2.3.1» e a1 hs1 p1

theorem «out:er.2.3.1@er.2» (e : Env) (a : Occurrence) (h : «sem:er.2» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:er.2.3.1@er.2.3» e b3 hs3 (hcb3 hP)

theorem «out:er.2.3.1@er» (e : Env) (a : Occurrence) (h : «sem:er» e a) (hP : («er.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:er.1» e a1 hs1 p1)
     exact «out:er.2.3.1@er.2» e a2 hs2 p2

theorem «out:lr.2.2.2@lr.2.2.2» (e : Env) (a : Occurrence) (h : «sem:lr.2.2.2» e a) (hP : («lr.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:lr.2.2.2@lr.2.2» (e : Env) (a : Occurrence) (h : «sem:lr.2.2» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:lr.2.2.1» e a1 hs1 p1)
     exact «out:lr.2.2.2@lr.2.2.2» e a2 hs2 p2

theorem «out:lr.2.2.2@lr.2» (e : Env) (a : Occurrence) (h : «sem:lr.2» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     exact «out:lr.2.2.2@lr.2.2» e b2 hs2 (hcb2 hP)

theorem «out:lr.2.2.2@lr» (e : Env) (a : Occurrence) (h : «sem:lr» e a) (hP : («lr.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:lr.1» e a1 hs1 p1)
     exact «out:lr.2.2.2@lr.2» e a2 hs2 p2

theorem «out:pf.2.2.2@pf.2.2.2» (e : Env) (a : Occurrence) (h : «sem:pf.2.2.2» e a) (hP : («pf.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pf.2.2.2@pf.2.2» (e : Env) (a : Occurrence) (h : «sem:pf.2.2» e a) (hP : («pf.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:pf.2.2.1» e a1 hs1 p1)
     exact «out:pf.2.2.2@pf.2.2.2» e a2 hs2 p2

theorem «out:pf.2.2.2@pf.2» (e : Env) (a : Occurrence) (h : «sem:pf.2» e a) (hP : («pf.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, hcb1, hcf1, hcb2, hcf2, hft, hs1, hs2⟩ := h
     exact «out:pf.2.2.2@pf.2.2» e b2 hs2 (hcb2 hP)

theorem «out:pf.2.2.2@pf» (e : Env) (a : Occurrence) (h : «sem:pf» e a) (hP : («pf.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:pf.1» e a1 hs1 p1)
     exact «out:pf.2.2.2@pf.2» e a2 hs2 p2

theorem «out:ph.2.2.2@ph.2.2.2» (e : Env) (a : Occurrence) (h : «sem:ph.2.2.2» e a) (hP : («ph.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ph.2.2.2@ph.2.2» (e : Env) (a : Occurrence) (h : «sem:ph.2.2» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:ph.2.2.1» e a1 hs1 p1)
     exact «out:ph.2.2.2@ph.2.2.2» e a2 hs2 p2

theorem «out:ph.2.2.2@ph.2» (e : Env) (a : Occurrence) (h : «sem:ph.2» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:ph.2.2.2@ph.2.2» e b2 hs2 (hcb2 hP)

theorem «out:ph.2.2.2@ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:ph.1» e a1 hs1 p1)
     exact «out:ph.2.2.2@ph.2» e a2 hs2 p2

theorem «out:ph.2.3.1@ph.2.3.1» (e : Env) (a : Occurrence) (h : «sem:ph.2.3.1» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («ph.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:ph.2.3.1@ph.2.3» (e : Env) (a : Occurrence) (h : «sem:ph.2.3» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     exact «out:ph.2.3.1@ph.2.3.1» e a1 hs1 p1

theorem «out:ph.2.3.1@ph.2» (e : Env) (a : Occurrence) (h : «sem:ph.2» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:ph.2.3.1@ph.2.3» e b3 hs3 (hcb3 hP)

theorem «out:ph.2.3.1@ph» (e : Env) (a : Occurrence) (h : «sem:ph» e a) (hP : («ph.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:ph.1» e a1 hs1 p1)
     exact «out:ph.2.3.1@ph.2» e a2 hs2 p2

theorem «out:d.2.2.2@d.2.2.2» (e : Env) (a : Occurrence) (h : «sem:d.2.2.2» e a) (hP : («d.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:d.2.2.2@d.2.2» (e : Env) (a : Occurrence) (h : «sem:d.2.2» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:d.2.2.1» e a1 hs1 p1)
     exact «out:d.2.2.2@d.2.2.2» e a2 hs2 p2

theorem «out:d.2.2.2@d.2» (e : Env) (a : Occurrence) (h : «sem:d.2» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:d.2.2.2@d.2.2» e b2 hs2 (hcb2 hP)

theorem «out:d.2.2.2@d» (e : Env) (a : Occurrence) (h : «sem:d» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:d.1» e a1 hs1 p1)
     exact «out:d.2.2.2@d.2» e a2 hs2 p2

theorem «out:d.2.3.1@d.2.3.1» (e : Env) (a : Occurrence) (h : «sem:d.2.3.1» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  ⟨a, h.2, («d.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:d.2.3.1@d.2.3» (e : Env) (a : Occurrence) (h : «sem:d.2.3» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     exact «out:d.2.3.1@d.2.3.1» e a1 hs1 p1

theorem «out:d.2.3.1@d.2» (e : Env) (a : Occurrence) (h : «sem:d.2» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:d.2.3.1@d.2.3» e b3 hs3 (hcb3 hP)

theorem «out:d.2.3.1@d» (e : Env) (a : Occurrence) (h : «sem:d» e a) (hP : («d.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:d.1» e a1 hs1 p1)
     exact «out:d.2.3.1@d.2» e a2 hs2 p2

theorem «out:btlo.2.2.2@btlo.2.2.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2.2.2» e a) (hP : («btlo.2.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:btlo.2.2.2@btlo.2.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2.2» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:btlo.2.2.1» e a1 hs1 p1)
     exact «out:btlo.2.2.2@btlo.2.2.2» e a2 hs2 p2

theorem «out:btlo.2.2.2@btlo.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:btlo.2.2.2@btlo.2.2» e b2 hs2 (hcb2 hP)

theorem «out:btlo.2.2.2@btlo» (e : Env) (a : Occurrence) (h : «sem:btlo» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:btlo.1» e a1 hs1 p1)
     exact «out:btlo.2.2.2@btlo.2» e a2 hs2 p2

theorem «out:btlo.2.3.1@btlo.2.3.1» (e : Env) (a : Occurrence) (h : «sem:btlo.2.3.1» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  ⟨a, h.2, («btlo.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:btlo.2.3.1@btlo.2.3» (e : Env) (a : Occurrence) (h : «sem:btlo.2.3» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     exact «out:btlo.2.3.1@btlo.2.3.1» e a1 hs1 p1

theorem «out:btlo.2.3.1@btlo.2» (e : Env) (a : Occurrence) (h : «sem:btlo.2» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hft, hs1, hs2, hs3⟩ := h
     exact «out:btlo.2.3.1@btlo.2.3» e b3 hs3 (hcb3 hP)

theorem «out:btlo.2.3.1@btlo» (e : Env) (a : Occurrence) (h : «sem:btlo» e a) (hP : («btlo.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:btlo.1» e a1 hs1 p1)
     exact «out:btlo.2.3.1@btlo.2» e a2 hs2 p2

theorem «out:reset_max_dose.2.2.2@reset_max_dose.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_max_dose.2.2.2@reset_max_dose.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.2» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_max_dose.2.2.1» e a1 hs1 p1)
     exact «out:reset_max_dose.2.2.2@reset_max_dose.2.2.2» e a2 hs2 p2

theorem «out:reset_max_dose.2.2.2@reset_max_dose.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_max_dose.2.2.2@reset_max_dose.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_max_dose.2.2.2@reset_max_dose» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_max_dose.1» e a1 hs1 p1)
     exact «out:reset_max_dose.2.2.2@reset_max_dose.2» e a2 hs2 p2

theorem «out:reset_max_dose.2.4.2@reset_max_dose.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_max_dose.2.4.2@reset_max_dose.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2.4» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_max_dose.2.4.1» e a1 hs1 p1)
     exact «out:reset_max_dose.2.4.2@reset_max_dose.2.4.2» e a2 hs2 p2

theorem «out:reset_max_dose.2.4.2@reset_max_dose.2» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose.2» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_max_dose.2.4.2@reset_max_dose.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_max_dose.2.4.2@reset_max_dose» (e : Env) (a : Occurrence) (h : «sem:reset_max_dose» e a) (hP : («reset_max_dose.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_max_dose.1» e a1 hs1 p1)
     exact «out:reset_max_dose.2.4.2@reset_max_dose.2» e a2 hs2 p2

theorem «out:reset_hard_limit.2.2.2@reset_hard_limit.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_hard_limit.2.2.2@reset_hard_limit.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.2» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_hard_limit.2.2.1» e a1 hs1 p1)
     exact «out:reset_hard_limit.2.2.2@reset_hard_limit.2.2.2» e a2 hs2 p2

theorem «out:reset_hard_limit.2.2.2@reset_hard_limit.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_hard_limit.2.2.2@reset_hard_limit.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_hard_limit.2.2.2@reset_hard_limit» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_hard_limit.1» e a1 hs1 p1)
     exact «out:reset_hard_limit.2.2.2@reset_hard_limit.2» e a2 hs2 p2

theorem «out:reset_hard_limit.2.4.2@reset_hard_limit.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_hard_limit.2.4.2@reset_hard_limit.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2.4» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_hard_limit.2.4.1» e a1 hs1 p1)
     exact «out:reset_hard_limit.2.4.2@reset_hard_limit.2.4.2» e a2 hs2 p2

theorem «out:reset_hard_limit.2.4.2@reset_hard_limit.2» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit.2» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_hard_limit.2.4.2@reset_hard_limit.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_hard_limit.2.4.2@reset_hard_limit» (e : Env) (a : Occurrence) (h : «sem:reset_hard_limit» e a) (hP : («reset_hard_limit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_hard_limit.1» e a1 hs1 p1)
     exact «out:reset_hard_limit.2.4.2@reset_hard_limit.2» e a2 hs2 p2

theorem «out:reset_empty.2.2.2@reset_empty.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_empty.2.2.2@reset_empty.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.2» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_empty.2.2.1» e a1 hs1 p1)
     exact «out:reset_empty.2.2.2@reset_empty.2.2.2» e a2 hs2 p2

theorem «out:reset_empty.2.2.2@reset_empty.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_empty.2.2.2@reset_empty.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_empty.2.2.2@reset_empty» (e : Env) (a : Occurrence) (h : «sem:reset_empty» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_empty.1» e a1 hs1 p1)
     exact «out:reset_empty.2.2.2@reset_empty.2» e a2 hs2 p2

theorem «out:reset_empty.2.4.2@reset_empty.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_empty.2.4.2@reset_empty.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2.4» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_empty.2.4.1» e a1 hs1 p1)
     exact «out:reset_empty.2.4.2@reset_empty.2.4.2» e a2 hs2 p2

theorem «out:reset_empty.2.4.2@reset_empty.2» (e : Env) (a : Occurrence) (h : «sem:reset_empty.2» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_empty.2.4.2@reset_empty.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_empty.2.4.2@reset_empty» (e : Env) (a : Occurrence) (h : «sem:reset_empty» e a) (hP : («reset_empty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_empty.1» e a1 hs1 p1)
     exact «out:reset_empty.2.4.2@reset_empty.2» e a2 hs2 p2

theorem «out:reset_low.2.2.2@reset_low.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_low.2.2.2@reset_low.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.2» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_low.2.2.1» e a1 hs1 p1)
     exact «out:reset_low.2.2.2@reset_low.2.2.2» e a2 hs2 p2

theorem «out:reset_low.2.2.2@reset_low.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_low.2.2.2@reset_low.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_low.2.2.2@reset_low» (e : Env) (a : Occurrence) (h : «sem:reset_low» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_low.1» e a1 hs1 p1)
     exact «out:reset_low.2.2.2@reset_low.2» e a2 hs2 p2

theorem «out:reset_low.2.4.2@reset_low.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_low.2.4.2@reset_low.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_low.2.4» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_low.2.4.1» e a1 hs1 p1)
     exact «out:reset_low.2.4.2@reset_low.2.4.2» e a2 hs2 p2

theorem «out:reset_low.2.4.2@reset_low.2» (e : Env) (a : Occurrence) (h : «sem:reset_low.2» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_low.2.4.2@reset_low.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_low.2.4.2@reset_low» (e : Env) (a : Occurrence) (h : «sem:reset_low» e a) (hP : («reset_low.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_low.1» e a1 hs1 p1)
     exact «out:reset_low.2.4.2@reset_low.2» e a2 hs2 p2

theorem «out:reset_prime_fail.2.2.2@reset_prime_fail.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_prime_fail.2.2.2@reset_prime_fail.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.2» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_prime_fail.2.2.1» e a1 hs1 p1)
     exact «out:reset_prime_fail.2.2.2@reset_prime_fail.2.2.2» e a2 hs2 p2

theorem «out:reset_prime_fail.2.2.2@reset_prime_fail.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_prime_fail.2.2.2@reset_prime_fail.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_prime_fail.2.2.2@reset_prime_fail» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_prime_fail.1» e a1 hs1 p1)
     exact «out:reset_prime_fail.2.2.2@reset_prime_fail.2» e a2 hs2 p2

theorem «out:reset_prime_fail.2.4.2@reset_prime_fail.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_prime_fail.2.4.2@reset_prime_fail.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2.4» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_prime_fail.2.4.1» e a1 hs1 p1)
     exact «out:reset_prime_fail.2.4.2@reset_prime_fail.2.4.2» e a2 hs2 p2

theorem «out:reset_prime_fail.2.4.2@reset_prime_fail.2» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail.2» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_prime_fail.2.4.2@reset_prime_fail.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_prime_fail.2.4.2@reset_prime_fail» (e : Env) (a : Occurrence) (h : «sem:reset_prime_fail» e a) (hP : («reset_prime_fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_prime_fail.1» e a1 hs1 p1)
     exact «out:reset_prime_fail.2.4.2@reset_prime_fail.2» e a2 hs2 p2

theorem «out:reset_pump_hot.2.2.2@reset_pump_hot.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_pump_hot.2.2.2@reset_pump_hot.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.2» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_pump_hot.2.2.1» e a1 hs1 p1)
     exact «out:reset_pump_hot.2.2.2@reset_pump_hot.2.2.2» e a2 hs2 p2

theorem «out:reset_pump_hot.2.2.2@reset_pump_hot.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_pump_hot.2.2.2@reset_pump_hot.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_pump_hot.2.2.2@reset_pump_hot» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_pump_hot.1» e a1 hs1 p1)
     exact «out:reset_pump_hot.2.2.2@reset_pump_hot.2» e a2 hs2 p2

theorem «out:reset_pump_hot.2.4.2@reset_pump_hot.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_pump_hot.2.4.2@reset_pump_hot.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2.4» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_pump_hot.2.4.1» e a1 hs1 p1)
     exact «out:reset_pump_hot.2.4.2@reset_pump_hot.2.4.2» e a2 hs2 p2

theorem «out:reset_pump_hot.2.4.2@reset_pump_hot.2» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot.2» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_pump_hot.2.4.2@reset_pump_hot.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_pump_hot.2.4.2@reset_pump_hot» (e : Env) (a : Occurrence) (h : «sem:reset_pump_hot» e a) (hP : («reset_pump_hot.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_pump_hot.1» e a1 hs1 p1)
     exact «out:reset_pump_hot.2.4.2@reset_pump_hot.2» e a2 hs2 p2

theorem «out:reset_btty.2.2.2@reset_btty.2.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.2.2» e a) (hP : («go.2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_btty.2.2.2@reset_btty.2.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.2» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_btty.2.2.1» e a1 hs1 p1)
     exact «out:reset_btty.2.2.2@reset_btty.2.2.2» e a2 hs2 p2

theorem «out:reset_btty.2.2.2@reset_btty.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_btty.2.2.2@reset_btty.2.2» e b2 hs2 (hcb2 hP)

theorem «out:reset_btty.2.2.2@reset_btty» (e : Env) (a : Occurrence) (h : «sem:reset_btty» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_btty.1» e a1 hs1 p1)
     exact «out:reset_btty.2.2.2@reset_btty.2» e a2 hs2 p2

theorem «out:reset_btty.2.4.2@reset_btty.2.4.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.4.2» e a) (hP : («go.1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reset_btty.2.4.2@reset_btty.2.4» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2.4» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_btty.2.4.1» e a1 hs1 p1)
     exact «out:reset_btty.2.4.2@reset_btty.2.4.2» e a2 hs2 p2

theorem «out:reset_btty.2.4.2@reset_btty.2» (e : Env) (a : Occurrence) (h : «sem:reset_btty.2» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨b1, b2, b3, b4, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hft, hs1, hs2, hs3, hs4⟩ := h
     exact «out:reset_btty.2.4.2@reset_btty.2.4» e b4 hs4 (hcb4 hP)

theorem «out:reset_btty.2.4.2@reset_btty» (e : Env) (a : Occurrence) (h : «sem:reset_btty» e a) (hP : («reset_btty.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun _ h => h) _ hP)
     have p2 := hc1 («tri:reset_btty.1» e a1 hs1 p1)
     exact «out:reset_btty.2.4.2@reset_btty.2» e a2 hs2 p2

end

/-! ## Its state machine -/

inductive State | powerOn | normal | max_dose | hard_limit | empty | low | prime_fail | pump_hot | btty | done_

inductive Trans
  | go
  | md
  | hlv
  | er
  | lr
  | pf
  | ph
  | d
  | btlo
  | reset_max_dose
  | reset_hard_limit
  | reset_empty
  | reset_low
  | reset_prime_fail
  | reset_pump_hot
  | reset_btty
  | quit_normal

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .normal => (M_normal e)
  | .max_dose => (M_max_dose e)
  | .hard_limit => (M_hard_limit e)
  | .empty => (M_empty e)
  | .low => (M_low e)
  | .prime_fail => (M_prime_fail e)
  | .pump_hot => (M_pump_hot e)
  | .btty => (M_btty e)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .go => .powerOn
  | .md => .normal
  | .hlv => .normal
  | .er => .normal
  | .lr => .normal
  | .pf => .normal
  | .ph => .normal
  | .d => .normal
  | .btlo => .normal
  | .reset_max_dose => .max_dose
  | .reset_hard_limit => .hard_limit
  | .reset_empty => .empty
  | .reset_low => .low
  | .reset_prime_fail => .prime_fail
  | .reset_pump_hot => .pump_hot
  | .reset_btty => .btty
  | .quit_normal => .normal

def target : Trans → State
  | .go => .normal
  | .md => .max_dose
  | .hlv => .hard_limit
  | .er => .empty
  | .lr => .low
  | .pf => .prime_fail
  | .ph => .pump_hot
  | .d => .btty
  | .btlo => .btty
  | .reset_max_dose => .normal
  | .reset_hard_limit => .normal
  | .reset_empty => .normal
  | .reset_low => .normal
  | .reset_prime_fail => .normal
  | .reset_pump_hot => .normal
  | .reset_btty => .normal
  | .quit_normal => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .md, o => (X_md e o)
  | .hlv, o => (X_hlv e o)
  | .er, o => (X_er e o)
  | .lr, o => (X_lr e o)
  | .pf, o => (X_pf e o)
  | .ph, o => (X_ph e o)
  | .d, o => (X_d e o)
  | .btlo, o => (X_btlo e o)
  | .reset_max_dose, o => (X_reset_max_dose e o)
  | .reset_hard_limit, o => (X_reset_hard_limit e o)
  | .reset_empty, o => (X_reset_empty e o)
  | .reset_low, o => (X_reset_low e o)
  | .reset_prime_fail, o => (X_reset_prime_fail e o)
  | .reset_pump_hot, o => (X_reset_pump_hot e o)
  | .reset_btty, o => (X_reset_btty e o)
  | .quit_normal, o => (X_quit_normal e o)

def complete : State → Prop
  | .powerOn => False
  | .normal => True
  | .max_dose => True
  | .hard_limit => True
  | .empty => True
  | .low => True
  | .prime_fail => True
  | .pump_hot => True
  | .btty => True
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .normal => False
  | .max_dose => False
  | .hard_limit => False
  | .empty => False
  | .low => False
  | .prime_fail => False
  | .pump_hot => False
  | .btty => False
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, a => ∃ eff : Occurrence, CarryTest (M_powerOn e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:go» e eff
  | .md, _, a => ∃ eff : Occurrence, CarryTest («md.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:md» e eff
  | .hlv, _, a => ∃ eff : Occurrence, CarryTest («hlv.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hlv» e eff
  | .er, _, a => ∃ eff : Occurrence, CarryTest («er.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:er» e eff
  | .lr, _, a => ∃ eff : Occurrence, CarryTest («lr.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:lr» e eff
  | .pf, _, a => ∃ eff : Occurrence, CarryTest («pf.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pf» e eff
  | .ph, _, a => ∃ eff : Occurrence, CarryTest («ph.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:ph» e eff
  | .d, _, a => ∃ eff : Occurrence, CarryTest («d.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:d» e eff
  | .btlo, _, a => ∃ eff : Occurrence, CarryTest («btlo.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:btlo» e eff
  | .reset_max_dose, _, a => ∃ eff : Occurrence, CarryTest («reset_max_dose.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_max_dose» e eff
  | .reset_hard_limit, _, a => ∃ eff : Occurrence, CarryTest («reset_hard_limit.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_hard_limit» e eff
  | .reset_empty, _, a => ∃ eff : Occurrence, CarryTest («reset_empty.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_empty» e eff
  | .reset_low, _, a => ∃ eff : Occurrence, CarryTest («reset_low.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_low» e eff
  | .reset_prime_fail, _, a => ∃ eff : Occurrence, CarryTest («reset_prime_fail.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_prime_fail» e eff
  | .reset_pump_hot, _, a => ∃ eff : Occurrence, CarryTest («reset_pump_hot.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_pump_hot» e eff
  | .reset_btty, _, a => ∃ eff : Occurrence, CarryTest («reset_btty.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reset_btty» e eff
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
  · -- md:  normal -> max_dose
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.md o t → («md.1/Q» e) t := fun t h => («md.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:md» e eff hs (hc (hpre _ hP))
  · -- hlv:  normal -> hard_limit
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hlv o t → («hlv.1/Q» e) t := fun t h => («hlv.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:hlv» e eff hs (hc (hpre _ hP))
  · -- er:  normal -> empty
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.er o t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:er» e eff hs (hc (hpre _ hP))
  · -- lr:  normal -> low
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.lr o t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:lr» e eff hs (hc (hpre _ hP))
  · -- pf:  normal -> prime_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pf o t → («pf.1/Q» e) t := fun t h => («pf.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:pf» e eff hs (hc (hpre _ hP))
  · -- ph:  normal -> pump_hot
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.ph o t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:ph» e eff hs (hc (hpre _ hP))
  · -- d:  normal -> btty
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.d o t → («d.1/Q» e) t := fun t h => («d.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:d» e eff hs (hc (hpre _ hP))
  · -- btlo:  normal -> btty
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.btlo o t → («btlo.1/Q» e) t := fun t h => («btlo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:btlo» e eff hs (hc (hpre _ hP))
  · -- reset_max_dose:  max_dose -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_max_dose o t → («reset_max_dose.1/Q» e) t := fun t h => («reset_max_dose.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_max_dose» e eff hs (hc (hpre _ hP))
  · -- reset_hard_limit:  hard_limit -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_hard_limit o t → («reset_hard_limit.1/Q» e) t := fun t h => («reset_hard_limit.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_hard_limit» e eff hs (hc (hpre _ hP))
  · -- reset_empty:  empty -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_empty o t → («reset_empty.1/Q» e) t := fun t h => («reset_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_empty» e eff hs (hc (hpre _ hP))
  · -- reset_low:  low -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_low o t → («reset_low.1/Q» e) t := fun t h => («reset_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_low» e eff hs (hc (hpre _ hP))
  · -- reset_prime_fail:  prime_fail -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_prime_fail o t → («reset_prime_fail.1/Q» e) t := fun t h => («reset_prime_fail.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_prime_fail» e eff hs (hc (hpre _ hP))
  · -- reset_pump_hot:  pump_hot -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_pump_hot o t → («reset_pump_hot.1/Q» e) t := fun t h => («reset_pump_hot.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_pump_hot» e eff hs (hc (hpre _ hP))
  · -- reset_btty:  btty -> normal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reset_btty o t → («reset_btty.1/Q» e) t := fun t h => («reset_btty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:reset_btty» e eff hs (hc (hpre _ hP))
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
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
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
/-- Whenever `md` is taken, its send `md.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:md.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.md) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.md (r.stateOcc i) t → («md.1/Q» e) t := fun t h => («md.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:md.2.2.2@md» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `md` is taken, its send `md.2.3.1` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:md.2.3.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.md) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.md (r.stateOcc i) t → («md.1/Q» e) t := fun t h => («md.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:md.2.3.1@md» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `hlv` is taken, its send `hlv.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:hlv.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.hlv) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.hlv (r.stateOcc i) t → («hlv.1/Q» e) t := fun t h => («hlv.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:hlv.2.2.2@hlv» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `er` is taken, its send `er.2.2.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:er.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.er) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.er (r.stateOcc i) t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:er.2.2.2@er» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `er` is taken, its send `er.2.3.1` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:er.2.3.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.er) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.er (r.stateOcc i) t → («er.1/Q» e) t := fun t h => («er.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:er.2.3.1@er» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `lr` is taken, its send `lr.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:lr.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.lr) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.lr (r.stateOcc i) t → («lr.1/Q» e) t := fun t h => («lr.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:lr.2.2.2@lr» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `pf` is taken, its send `pf.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:pf.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pf) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pf (r.stateOcc i) t → («pf.1/Q» e) t := fun t h => («pf.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pf.2.2.2@pf» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ph` is taken, its send `ph.2.2.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:ph.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ph) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ph (r.stateOcc i) t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:ph.2.2.2@ph» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `ph` is taken, its send `ph.2.3.1` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:ph.2.3.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ph) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ph (r.stateOcc i) t → («ph.1/Q» e) t := fun t h => («ph.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:ph.2.3.1@ph» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `d` is taken, its send `d.2.2.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:d.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.d) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.d (r.stateOcc i) t → («d.1/Q» e) t := fun t h => («d.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:d.2.2.2@d» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `d` is taken, its send `d.2.3.1` via `stop_pumping_completely` is performed, with `stop_pumping_completely`'s guaranty true when it starts. -/
theorem «sends:d.2.3.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.d) :
    ∃ snd : Occurrence, Occurs e.stop_pumping_completely (effectiveEnd snd) ∧ («stop_pumping_completely/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.d (r.stateOcc i) t → («d.1/Q» e) t := fun t h => («d.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:d.2.3.1@d» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `btlo` is taken, its send `btlo.2.2.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:btlo.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.btlo) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.btlo (r.stateOcc i) t → («btlo.1/Q» e) t := fun t h => («btlo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:btlo.2.2.2@btlo» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `btlo` is taken, its send `btlo.2.3.1` via `pump_at_KVO_rate` is performed, with `pump_at_KVO_rate`'s guaranty true when it starts. -/
theorem «sends:btlo.2.3.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.btlo) :
    ∃ snd : Occurrence, Occurs e.pump_at_KVO_rate (effectiveEnd snd) ∧ («pump_at_KVO_rate/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.btlo (r.stateOcc i) t → («btlo.1/Q» e) t := fun t h => («btlo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:btlo.2.3.1@btlo» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_max_dose` is taken, its send `reset_max_dose.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_max_dose.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_max_dose) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_max_dose (r.stateOcc i) t → («reset_max_dose.1/Q» e) t := fun t h => («reset_max_dose.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_max_dose.2.2.2@reset_max_dose» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_max_dose` is taken, its send `reset_max_dose.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_max_dose.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_max_dose) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_max_dose (r.stateOcc i) t → («reset_max_dose.1/Q» e) t := fun t h => («reset_max_dose.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_max_dose.2.4.2@reset_max_dose» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_hard_limit` is taken, its send `reset_hard_limit.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_hard_limit.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_hard_limit) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_hard_limit (r.stateOcc i) t → («reset_hard_limit.1/Q» e) t := fun t h => («reset_hard_limit.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_hard_limit.2.2.2@reset_hard_limit» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_hard_limit` is taken, its send `reset_hard_limit.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_hard_limit.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_hard_limit) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_hard_limit (r.stateOcc i) t → («reset_hard_limit.1/Q» e) t := fun t h => («reset_hard_limit.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_hard_limit.2.4.2@reset_hard_limit» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_empty` is taken, its send `reset_empty.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_empty.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_empty) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_empty (r.stateOcc i) t → («reset_empty.1/Q» e) t := fun t h => («reset_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_empty.2.2.2@reset_empty» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_empty` is taken, its send `reset_empty.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_empty.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_empty) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_empty (r.stateOcc i) t → («reset_empty.1/Q» e) t := fun t h => («reset_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_empty.2.4.2@reset_empty» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_low` is taken, its send `reset_low.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_low.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_low) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_low (r.stateOcc i) t → («reset_low.1/Q» e) t := fun t h => («reset_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_low.2.2.2@reset_low» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_low` is taken, its send `reset_low.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_low.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_low) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_low (r.stateOcc i) t → («reset_low.1/Q» e) t := fun t h => («reset_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_low.2.4.2@reset_low» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_prime_fail` is taken, its send `reset_prime_fail.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_prime_fail.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_prime_fail) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_prime_fail (r.stateOcc i) t → («reset_prime_fail.1/Q» e) t := fun t h => («reset_prime_fail.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_prime_fail.2.2.2@reset_prime_fail» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_prime_fail` is taken, its send `reset_prime_fail.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_prime_fail.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_prime_fail) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_prime_fail (r.stateOcc i) t → («reset_prime_fail.1/Q» e) t := fun t h => («reset_prime_fail.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_prime_fail.2.4.2@reset_prime_fail» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_pump_hot` is taken, its send `reset_pump_hot.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_pump_hot.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_pump_hot) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_pump_hot (r.stateOcc i) t → («reset_pump_hot.1/Q» e) t := fun t h => («reset_pump_hot.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_pump_hot.2.2.2@reset_pump_hot» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_pump_hot` is taken, its send `reset_pump_hot.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_pump_hot.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_pump_hot) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_pump_hot (r.stateOcc i) t → («reset_pump_hot.1/Q» e) t := fun t h => («reset_pump_hot.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_pump_hot.2.4.2@reset_pump_hot» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_btty` is taken, its send `reset_btty.2.2.2` via `warning` is performed, (`warning` has no guaranty). -/
theorem «sends:reset_btty.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_btty) :
    ∃ snd : Occurrence, Occurs e.warning (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_btty (r.stateOcc i) t → («reset_btty.1/Q» e) t := fun t h => («reset_btty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_btty.2.2.2@reset_btty» e eff hs (hc (hpre _ hP))

open AT_2.Alarm_Thread.i in
/-- Whenever `reset_btty` is taken, its send `reset_btty.2.4.2` via `alarm` is performed, (`alarm` has no guaranty). -/
theorem «sends:reset_btty.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reset_btty) :
    ∃ snd : Occurrence, Occurs e.alarm (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (AT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reset_btty (r.stateOcc i) t → («reset_btty.1/Q» e) t := fun t h => («reset_btty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:reset_btty.2.4.2@reset_btty» e eff hs (hc (hpre _ hP))

end AT
