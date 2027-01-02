import PO
import AT
import SYS
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# StopPump:  a STOP_PUMP condition reaches the pump's `halt`

The Open PCA Pump stops pumping on any of the conditions `STOP_PUMP()` names (the pump overheated,
neither a usable battery nor a usable supply, three alert-stop-start sequences in 10 minutes, a CPU,
RAM, ROM or timer failure, air in line, an upstream or downstream occlusion, an empty reservoir).
Two parts send `halt` to the mechanical pump:

- **Alarm_Thread** (`AT.lean`), whose port `stop_pumping_completely` guarantees `STOP_PUMP()`.
  It sends there on 7 transitions (`stopping`):  `er` (empty reservoir), `ph` (pump overheated),
  `np` (no power), `uso` and `dso` (upstream and downstream occlusion), `bub` (air in line) and
  `ass` (alert-stop-start), each from `normal`, where it hears every hazard whatever alarm or
  warning it has issued (since 2026-12-29;  before, 48 transitions from eight states);
- **the Error_Detector** (`Safety.i`'s `error_detect`), a device with no behavior in the model
  whose port `halt` guarantees a CPU, RAM, ROM or timer failure:  a contract relied on, not proved
  ("Not in BLESS", 2026-12-08).

The pump's port `halt` assumes `STOP_PUMP()`.  This file chains the proofs end to end, as PO-SA's
`Alarms.lean` does its alarms:

1. **the send** (`AT.«sends:er.2»` and the like for the others, written by Correct.py):
   in every run of Alarm_Thread that starts in `powerOn` with its assertion true, whenever one of
   them is taken, its effect sends at `stop_pumping_completely`, with
   `STOP_PUMP()` true when the send starts;
2. **the connection** (`SYS.PCA_Function_i`, `ha_1`, from SYS_0.lean's obligation):  what
   Alarm_Thread's port asserts there, with its assumptions (which hold at every instant,
   `AT.Env.assume`), the pump's `halt` may assume;
3. **the delivery** (`Path`):  the event leaves Alarm_Thread through two delegations out
   (`PCA_Alarm_Process.i`'s `spc`, `iPCA_Safety.i`'s `ap_halt`), crosses
   `Generic_Medical_Function.i`'s `EventConnection` `ha` to the peripherals, and is delegated in to
   the pump (`iPCA_Fluid.i`'s `h`), arriving there (`SFS.Arrives`) no earlier than it was sent.

The same event goes to Rate_Controller and Boss_Thread (`ToOperation`, `alarm_thread_tells_operation`),
whose ports assume nothing of it.

The components' VCs are proved apart, each over its own `Env`, so `Wiring` states that the
features `ha_1`'s ends read are Alarm_Thread's:  its ports, and the package's ghosts and
properties.
-/

namespace StopPump

/-- The features `PCA_Function.i`'s connection `ha_1` reads are Alarm_Thread's:  its ports (`ha_1`'s
source end is `safety_subsystem.alarm_process.alarm_thr.stop_pumping_completely`), and the
package's ghosts (`iPCA_Assertions`) and properties (`iPCA_Properties`). -/
structure Wiring (ea : AT.Env) (es : SYS.PCA_Function_i.Env) : Prop where
  max_dose_warning : es.max_dose_warning = ea.max_dose_warning
  iPCA_Assertions : es.iPCA_Assertions = ea.iPCA_Assertions
  MAX_DOSE_INFUSED : es.MAX_DOSE_INFUSED = ea.MAX_DOSE_INFUSED
  hard_limit_violation : es.hard_limit_violation = ea.hard_limit_violation
  HARD_LIMIT_VIOLATED : es.HARD_LIMIT_VIOLATED = ea.HARD_LIMIT_VIOLATED
  empty_res : es.empty_res = ea.empty_res
  EMPTY_RESERVOIR : es.EMPTY_RESERVOIR = ea.EMPTY_RESERVOIR
  low_res : es.low_res = ea.low_res
  LOW_RESERVOIR : es.LOW_RESERVOIR = ea.LOW_RESERVOIR
  pump_hpt : es.pump_hpt = ea.pump_hpt
  PUMP_OVERHEATED : es.PUMP_OVERHEATED = ea.PUMP_OVERHEATED
  upstream_occlusion : es.upstream_occlusion = ea.upstream_occlusion
  UPSTREAM_OCCLUSION : es.UPSTREAM_OCCLUSION = ea.UPSTREAM_OCCLUSION
  downstream_occlusion : es.downstream_occlusion = ea.downstream_occlusion
  DOWNSTREAM_OCCLUSION : es.DOWNSTREAM_OCCLUSION = ea.DOWNSTREAM_OCCLUSION
  bubble : es.bubble = ea.bubble
  AIR_IN_LINE : es.AIR_IN_LINE = ea.AIR_IN_LINE
  door_opened : es.door_opened = ea.door_opened
  DOOR_OPEN : es.DOOR_OPEN = ea.DOOR_OPEN
  priming_failure : es.priming_failure = ea.priming_failure
  PRIME_FAIL : es.PRIME_FAIL = ea.PRIME_FAIL
  drug_not_in_library : es.drug_not_in_library = ea.drug_not_in_library
  DRUG_NOT_IN_LIBRARY : es.DRUG_NOT_IN_LIBRARY = ea.DRUG_NOT_IN_LIBRARY
  defective_btty : es.defective_btty = ea.defective_btty
  BATTERY_VOLTAGE : es.BATTERY_VOLTAGE = ea.BATTERY_VOLTAGE
  iPCA_Properties : es.iPCA_Properties = ea.iPCA_Properties
  Defective_Battery_Voltage : es.Defective_Battery_Voltage = ea.Defective_Battery_Voltage
  low_battery_warning : es.low_battery_warning = ea.low_battery_warning
  Low_Battery_Voltage : es.Low_Battery_Voltage = ea.Low_Battery_Voltage
  voltage_oor : es.voltage_oor = ea.voltage_oor
  POWER_VOLTAGE : es.POWER_VOLTAGE = ea.POWER_VOLTAGE
  Minimum_Power_Voltage : es.Minimum_Power_Voltage = ea.Minimum_Power_Voltage
  Maximum_Power_Voltage : es.Maximum_Power_Voltage = ea.Maximum_Power_Voltage
  supply_failure : es.supply_failure = ea.supply_failure
  Power_Failure_Voltage : es.Power_Failure_Voltage = ea.Power_Failure_Voltage
  battery_backup : es.battery_backup = ea.battery_backup
  BATTERY_CURRENT : es.BATTERY_CURRENT = ea.BATTERY_CURRENT
  no_power : es.no_power = ea.no_power
  basal_overinfusion : es.basal_overinfusion = ea.basal_overinfusion
  BASAL_OVER_INFUSION : es.BASAL_OVER_INFUSION = ea.BASAL_OVER_INFUSION
  bolus_overinfusion : es.bolus_overinfusion = ea.bolus_overinfusion
  BOLUS_OVER_INFUSION : es.BOLUS_OVER_INFUSION = ea.BOLUS_OVER_INFUSION
  square_bolus_overinfusion : es.square_bolus_overinfusion = ea.square_bolus_overinfusion
  SQUARE_OVER_INFUSION : es.SQUARE_OVER_INFUSION = ea.SQUARE_OVER_INFUSION
  basal_underinfusion : es.basal_underinfusion = ea.basal_underinfusion
  BASAL_UNDER_INFUSION : es.BASAL_UNDER_INFUSION = ea.BASAL_UNDER_INFUSION
  bolus_underinfusion : es.bolus_underinfusion = ea.bolus_underinfusion
  BOLUS_UNDER_INFUSION : es.BOLUS_UNDER_INFUSION = ea.BOLUS_UNDER_INFUSION
  square_bolus_underinfusion : es.square_bolus_underinfusion = ea.square_bolus_underinfusion
  SQUARE_UNDER_INFUSION : es.SQUARE_UNDER_INFUSION = ea.SQUARE_UNDER_INFUSION
  bolus_withheld : es.bolus_withheld = ea.bolus_withheld
  MAX_DRUG_PER_HOUR : es.MAX_DRUG_PER_HOUR = ea.MAX_DRUG_PER_HOUR
  DRUG_IN_LAST_HOUR : es.DRUG_IN_LAST_HOUR = ea.DRUG_IN_LAST_HOUR
  PRESCRIBED_VTBI : es.PRESCRIBED_VTBI = ea.PRESCRIBED_VTBI
  security_fault : es.security_fault = ea.security_fault
  SECURITY_FAULT : es.SECURITY_FAULT = ea.SECURITY_FAULT
  long_pause : es.long_pause = ea.long_pause
  LONG_PAUSE : es.LONG_PAUSE = ea.LONG_PAUSE
  alert_stop_start : es.alert_stop_start = ea.alert_stop_start
  FIRST_OF_THREE : es.FIRST_OF_THREE = ea.FIRST_OF_THREE
  Alert_Sequence_Period_s : es.Alert_Sequence_Period_s = ea.Alert_Sequence_Period_s
  alarm_thr : es.alarm_thr = ea.Alarm_Thread
  issued_max_dose : es.issued_max_dose = ea.issued_max_dose
  issued_defective_battery : es.issued_defective_battery = ea.issued_defective_battery
  issued_low_battery : es.issued_low_battery = ea.issued_low_battery
  issued_voltage_oor : es.issued_voltage_oor = ea.issued_voltage_oor
  issued_supply_failure : es.issued_supply_failure = ea.issued_supply_failure
  issued_battery_backup : es.issued_battery_backup = ea.issued_battery_backup
  issued_basal_over : es.issued_basal_over = ea.issued_basal_over
  issued_bolus_over : es.issued_bolus_over = ea.issued_bolus_over
  issued_square_bolus_over : es.issued_square_bolus_over = ea.issued_square_bolus_over
  issued_basal_under : es.issued_basal_under = ea.issued_basal_under
  issued_bolus_under : es.issued_bolus_under = ea.issued_bolus_under
  issued_square_bolus_under : es.issued_square_bolus_under = ea.issued_square_bolus_under
  pumping_mode : es.pumping_mode = ea.pumping_mode
  itm : es.itm = ea.itm
  value : es.value = ea.value
  LAST_ACTION_A : es.LAST_ACTION_A = ea.LAST_ACTION_A
  TM_FAIL : es.TM_FAIL = ea.TM_FAIL
  RAM_FAIL : es.RAM_FAIL = ea.RAM_FAIL
  ROM_FAIL : es.ROM_FAIL = ea.ROM_FAIL
  CPU_FAIL : es.CPU_FAIL = ea.CPU_FAIL

/-- The event connections from the pump's `halt`'s sender to it, past the safety subsystem:
`safety_subsystem.halt` to `sensors_actuators.halt` (`Generic_Medical_Function.i`'s `ha`, an
`EventConnection`), then to the pump's `halt` (`iPCA_Fluid.i`'s `h`, an `EventConnectionIn`). -/
structure ToPump (ss : Occurrence) where
  /-- `sensors_actuators.halt` -/
  sa : Occurrence
  /-- `sensors_actuators.pump.halt` -/
  pump : Occurrence
  ha : EventConnectionSemantics ss sa
  h : EventConnectionInSemantics sa pump

/-- Alarm_Thread's `stop_pumping_completely` to the safety subsystem's `halt`:  two delegations
out, `PCA_Alarm_Process.i`'s `spc` and `iPCA_Safety.i`'s `ap_halt` (`EventConnectionOut`s), then on
to the pump (`ToPump`). -/
structure Path (src : Occurrence) where
  /-- `alarm_process.halt` -/
  ap : Occurrence
  /-- `safety_subsystem.halt` -/
  ss : Occurrence
  spc : EventConnectionOutSemantics src ap
  ap_halt : EventConnectionOutSemantics ap ss
  toPump : ToPump ss

/-- Along its path, an event sent at Alarm_Thread's `stop_pumping_completely` at `t` arrives at the
pump's `halt` no earlier (`SFS.eventConnection_delivers`). -/
theorem Path.delivers {src : Occurrence} (p : Path src) {t : Time} (h : Occurs src t) :
    ∃ u : Time, t ≤ u ∧ Arrives p.toPump.pump u :=
  eventConnection_delivers (p.spc.trans p.ap_halt) p.toPump.ha p.toPump.h h

/-- Alarm_Thread's `stop_pumping_completely` to the operation subsystem's two threads (2027-01-01;
before, nothing connected it to them):  two delegations out, `PCA_Alarm_Process.i`'s `spo` and
`iPCA_Safety.i`'s `fo` (its `Halt`);  `PCA_Function.i`'s connection `o_s` (its `Halt`);  two
delegations in, each named `stp`;  then `spc` to Rate_Controller, `rc`, and `bspc` to Boss_Thread. -/
structure ToOperation (src rc boss : Occurrence) where
  /-- `alarm_process.from_operation.Halt` -/
  ap : Occurrence
  /-- `safety_subsystem.from_operation.Halt` -/
  ss : Occurrence
  /-- `operation_subsystem.to_safety.Halt` -/
  op : Occurrence
  /-- `operation_process.stop_pumping_completely` -/
  process : Occurrence
  /-- `operation_threads.stop_pumping_completely` -/
  group : Occurrence
  spo : EventConnectionOutSemantics src ap
  fo : EventConnectionOutSemantics ap ss
  o_s : EventConnectionSemantics ss op
  stp : EventConnectionInSemantics op process
  stp' : EventConnectionInSemantics process group
  spc : EventConnectionInSemantics group rc
  bspc : EventConnectionInSemantics group boss

/-- Along it, an event sent at `t` arrives at both, no earlier. -/
theorem ToOperation.delivers {src rc boss : Occurrence} (p : ToOperation src rc boss) {t : Time}
    (h : Occurs src t) : (∃ u : Time, t ≤ u ∧ Arrives rc u) ∧ ∃ u : Time, t ≤ u ∧ Arrives boss u :=
  ⟨eventConnection_delivers (p.spo.trans p.fo) p.o_s ((p.stp.trans p.stp').trans p.spc) h,
    eventConnection_delivers (p.spo.trans p.fo) p.o_s ((p.stp.trans p.stp').trans p.bspc) h⟩

variable {ea : AT.Env} {es : SYS.PCA_Function_i.Env}

/-- What Alarm_Thread's `stop_pumping_completely` asserts, with its assumptions, is `ha_1`'s source
end's assertion (its assumptions hold at every instant, `AT.Env.assume`). -/
theorem ha_1_source (w : Wiring ea es) {t : Time} (hM : AT.«stop_pumping_completely/M» ea t) :
    SYS.PCA_Function_i.source es .ha_1 () t := by
  have hA := ea.assume t
  simp only [SYS.PCA_Function_i.source, w.max_dose_warning, w.iPCA_Assertions, w.MAX_DOSE_INFUSED,
      w.hard_limit_violation, w.HARD_LIMIT_VIOLATED, w.empty_res, w.EMPTY_RESERVOIR, w.low_res,
      w.LOW_RESERVOIR, w.pump_hpt, w.PUMP_OVERHEATED, w.upstream_occlusion, w.UPSTREAM_OCCLUSION,
      w.downstream_occlusion, w.DOWNSTREAM_OCCLUSION, w.bubble, w.AIR_IN_LINE, w.door_opened,
      w.DOOR_OPEN, w.priming_failure, w.PRIME_FAIL,
      w.drug_not_in_library, w.DRUG_NOT_IN_LIBRARY, w.defective_btty, w.BATTERY_VOLTAGE,
      w.iPCA_Properties, w.Defective_Battery_Voltage, w.low_battery_warning,
      w.Low_Battery_Voltage, w.voltage_oor, w.POWER_VOLTAGE, w.Minimum_Power_Voltage,
      w.Maximum_Power_Voltage, w.supply_failure, w.Power_Failure_Voltage, w.battery_backup,
      w.BATTERY_CURRENT, w.no_power, w.basal_overinfusion, w.BASAL_OVER_INFUSION,
      w.bolus_overinfusion, w.BOLUS_OVER_INFUSION, w.square_bolus_overinfusion,
      w.SQUARE_OVER_INFUSION, w.basal_underinfusion, w.BASAL_UNDER_INFUSION,
      w.bolus_underinfusion, w.BOLUS_UNDER_INFUSION, w.square_bolus_underinfusion,
      w.SQUARE_UNDER_INFUSION, w.bolus_withheld, w.MAX_DRUG_PER_HOUR, w.DRUG_IN_LAST_HOUR,
      w.PRESCRIBED_VTBI, w.security_fault, w.SECURITY_FAULT, w.long_pause, w.LONG_PAUSE,
      w.alert_stop_start, w.FIRST_OF_THREE, w.Alert_Sequence_Period_s, w.alarm_thr,
      w.issued_max_dose, w.issued_defective_battery, w.issued_low_battery, w.issued_voltage_oor,
      w.issued_supply_failure, w.issued_battery_backup, w.issued_basal_over, w.issued_bolus_over,
      w.issued_square_bolus_over, w.issued_basal_under, w.issued_bolus_under,
      w.issued_square_bolus_under, w.pumping_mode, w.itm, w.value, w.LAST_ACTION_A, w.TM_FAIL,
      w.RAM_FAIL, w.ROM_FAIL, w.CPU_FAIL]
  simp only [AT.«stop_pumping_completely/M»] at hM
  simp only [PO.dsl_and] at hA hM ⊢
  casesm* _ ∧ _
  and_intros <;> first
    | assumption
    | (rw [w.iPCA_Assertions, w.LAST_ACTION_A]; assumption)  -- in the mode's `if`s

/-- Alarm_Thread's transitions that stop the pump:  an empty reservoir, the pump overheated, no
usable battery or supply, an occlusion upstream or downstream, air in line, and the third
alert-stop-start sequence in 10 minutes.  Each leaves `normal`, the one state that hears hazards, and
returns to it, so that a further one is heard too (2026-12-29). -/
def stopping : List AT.Trans := [.er, .ph, .np, .uso, .dso, .bub, .ass]

/-- Whenever a transition of `stopping` is taken, its effect sends at `stop_pumping_completely`, with
what that port guarantees true when the send starts. -/
theorem stop_sent {n : ℕ} (r : Run (AT.machine ea) n)
    (hinit : 0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion ea .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i ∈ stopping) :
    ∃ snd : Occurrence, Occurs ea.stop_pumping_completely (effectiveEnd snd) ∧
      AT.«stop_pumping_completely/M» ea (birth snd) := by
  generalize h : r.step i = τ at hτ
  unfold stopping at hτ
  repeat' (rcases List.mem_cons.mp hτ with rfl | hτ; rotate_left)
  · exact absurd hτ List.not_mem_nil
  all_goals first
    | exact AT.«sends:er.2» ea r hinit hi h
    | exact AT.«sends:ph.2» ea r hinit hi h
    | exact AT.«sends:np.2» ea r hinit hi h
    | exact AT.«sends:uso.2» ea r hinit hi h
    | exact AT.«sends:dso.2» ea r hinit hi h
    | exact AT.«sends:bub.2» ea r hinit hi h
    | exact AT.«sends:ass.2» ea r hinit hi h

/-- **A STOP_PUMP condition Alarm_Thread finds reaches the pump.**  In every run of Alarm_Thread
that starts in `powerOn` with its assertion true, whenever a transition of `stopping` is taken, its
effect sends at `stop_pumping_completely`; when the send starts, what the pump's `halt` assumes
(`STOP_PUMP()`, `ha_1`'s target end) holds; and the event arrives at the pump's `halt` no earlier
than it was sent. -/
theorem alarm_thread_halts (w : Wiring ea es) (p : Path ea.stop_pumping_completely) {n : ℕ}
    (r : Run (AT.machine ea) n)
    (hinit : 0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion ea .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i ∈ stopping) :
    ∃ snd : Occurrence, SYS.PCA_Function_i.target es .ha_1 () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p.toPump.pump u := by
  obtain ⟨snd, hev, hM⟩ := stop_sent r hinit hi hτ
  exact ⟨snd, SYS.PCA_Function_i.PCA_Function_i_correct es .ha_1 () _
    (ha_1_source w hM), p.delivers hev⟩

/-- **Rate_Controller and Boss_Thread are told too** (2027-01-01).  Whenever a transition of `stopping`
is taken, the event its effect sends at `stop_pumping_completely` arrives at both, no earlier than it
was sent:  Rate_Controller then commands 0, where it pumps or primes, and Boss_Thread ends the
infusion, each if it is in a state that waits for it. -/
theorem alarm_thread_tells_operation {rc boss : Occurrence}
    (p : ToOperation ea.stop_pumping_completely rc boss) {n : ℕ} (r : Run (AT.machine ea) n)
    (hinit : 0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion ea .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i ∈ stopping) :
    ∃ snd : Occurrence, (∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives rc u) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives boss u :=
  let ⟨snd, hev, _⟩ := stop_sent r hinit hi hτ
  ⟨snd, p.delivers hev⟩

/-- **A failure the Error_Detector finds reaches the pump.**  Whenever the Error_Detector's `halt`
event occurs at `t` with its guaranty true (a CPU, RAM, ROM or timer failure:  a device contract,
relied on), what the pump's `halt` assumes holds at `t` (`ha_2`), and the event arrives at the
pump's `halt` no earlier, through `Safety.i`'s delegation out `stop` (`error_detect.halt` to the
safety subsystem's `halt`) and on to the pump. -/
theorem error_detector_halts {ed ss : Occurrence} (stop : EventConnectionOutSemantics ed ss)
    (q : ToPump ss) {t : Time} (hev : Occurs ed t)
    (hG : SYS.PCA_Function_i.source es .ha_2 () t) :
    SYS.PCA_Function_i.target es .ha_2 () t ∧ ∃ u : Time, t ≤ u ∧ Arrives q.pump u :=
  ⟨SYS.PCA_Function_i.PCA_Function_i_correct es .ha_2 () _ hG,
    eventConnection_delivers stop q.ha q.h hev⟩

end StopPump
