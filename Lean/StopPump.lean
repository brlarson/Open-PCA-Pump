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
a defective battery, a CPU, RAM, ROM or timer failure, air in line, an upstream or downstream
occlusion, an empty reservoir).  Two parts send `halt` to the mechanical pump:

- **Alarm_Thread** (`AT.lean`), whose port `stop_pumping_completely` guarantees `STOP_PUMP()`.
  It sends there on 48 transitions (`stopping`):  `er` (empty reservoir), `ph` (pump
  overheated), `d` (defective battery), `uso` and `dso` (upstream and downstream occlusion) and
  `bub` (air in line) from `normal`, and each of the six from each state whose alarm or warning
  has not stopped the pump (`er_low`, `ph_low`, ...);
- **the Error_Detector** (`Safety.i`'s `error_detect`), a device with no behavior in the model
  whose port `halt` guarantees a CPU, RAM, ROM or timer failure:  a contract relied on, not proved
  ("Not in BLESS", 2026-12-08).

The pump's port `halt` assumes `STOP_PUMP()`.  This file chains the proofs end to end, as PO-SA's
`Alarms.lean` does its alarms:

1. **the send** (`AT.«sends:er.2.3.1»` and the like for the others, written by Correct.py):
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
  priming_failure : es.priming_failure = ea.priming_failure
  PRIME_FAIL : es.PRIME_FAIL = ea.PRIME_FAIL
  cp_reset_alarm : es.cp_reset_alarm = ea.cp_reset_alarm
  NO_ALARM : es.NO_ALARM = ea.NO_ALARM
  NO_WARNING : es.NO_WARNING = ea.NO_WARNING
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
  door_open : es.door_open = ea.door_open
  itm : es.itm = ea.itm
  value : es.value = ea.value
  DOOR_OPEN : es.DOOR_OPEN = ea.DOOR_OPEN
  TM_FAIL : es.TM_FAIL = ea.TM_FAIL
  RAM_FAIL : es.RAM_FAIL = ea.RAM_FAIL
  ROM_FAIL : es.ROM_FAIL = ea.ROM_FAIL
  CPU_FAIL : es.CPU_FAIL = ea.CPU_FAIL
  bubble : es.bubble = ea.bubble
  AIR_IN_LINE : es.AIR_IN_LINE = ea.AIR_IN_LINE
  bolus_withheld : es.bolus_withheld = ea.bolus_withheld
  DRUG_IN_LAST_HOUR : es.DRUG_IN_LAST_HOUR = ea.DRUG_IN_LAST_HOUR
  PRESCRIBED_VTBI : es.PRESCRIBED_VTBI = ea.PRESCRIBED_VTBI
  MAX_DRUG_PER_HOUR : es.MAX_DRUG_PER_HOUR = ea.MAX_DRUG_PER_HOUR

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
  eventConnection_delivers (fun t h => p.ap_halt t (p.spc t h)) p.toPump.ha p.toPump.h h

variable {ea : AT.Env} {es : SYS.PCA_Function_i.Env}

/-- What Alarm_Thread's `stop_pumping_completely` asserts, with its assumptions, is `ha_1`'s source
end's assertion (its assumptions hold at every instant, `AT.Env.assume`). -/
theorem ha_1_source (w : Wiring ea es) {t : Time} (hM : AT.«stop_pumping_completely/M» ea t) :
    SYS.PCA_Function_i.source es .ha_1 () t := by
  have hA := ea.assume t
  simp only [SYS.PCA_Function_i.source, w.max_dose_warning, w.iPCA_Assertions, w.MAX_DOSE_INFUSED, w.hard_limit_violation,
      w.HARD_LIMIT_VIOLATED, w.empty_res, w.EMPTY_RESERVOIR, w.low_res, w.LOW_RESERVOIR,
      w.pump_hpt, w.PUMP_OVERHEATED, w.upstream_occlusion, w.UPSTREAM_OCCLUSION,
      w.downstream_occlusion, w.DOWNSTREAM_OCCLUSION, w.priming_failure, w.PRIME_FAIL,
      w.cp_reset_alarm, w.NO_ALARM, w.NO_WARNING, w.drug_not_in_library, w.DRUG_NOT_IN_LIBRARY,
      w.defective_btty, w.BATTERY_VOLTAGE, w.iPCA_Properties, w.Defective_Battery_Voltage,
      w.low_battery_warning, w.Low_Battery_Voltage, w.voltage_oor, w.POWER_VOLTAGE,
      w.Minimum_Power_Voltage, w.Maximum_Power_Voltage, w.basal_overinfusion,
      w.BASAL_OVER_INFUSION, w.bolus_overinfusion, w.BOLUS_OVER_INFUSION,
      w.square_bolus_overinfusion, w.SQUARE_OVER_INFUSION, w.basal_underinfusion,
      w.BASAL_UNDER_INFUSION, w.bolus_underinfusion, w.BOLUS_UNDER_INFUSION,
      w.square_bolus_underinfusion, w.SQUARE_UNDER_INFUSION, w.door_open, w.itm, w.value,
      w.DOOR_OPEN, w.TM_FAIL, w.RAM_FAIL, w.ROM_FAIL, w.CPU_FAIL, w.bubble,
      w.AIR_IN_LINE, w.bolus_withheld, w.DRUG_IN_LAST_HOUR, w.PRESCRIBED_VTBI,
      w.MAX_DRUG_PER_HOUR]
  simp only [AT.«stop_pumping_completely/M»] at hM
  simp only [PO.dsl_and] at hA ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22⟩ := hA
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, hM⟩

/-- Alarm_Thread's transitions that stop the pump:  each condition that must stop it, from `normal`
and from each state whose alarm or warning has not stopped it (`low`, `max_dose`, `hard_limit`,
`prime_fail`, `btty`, `over_infusing`, `under_infusing`). -/
def stopping : List AT.Trans :=
  [.er, .ph, .d, .uso, .dso, .bub,
    .er_low, .ph_low, .d_low, .uso_low, .dso_low, .bub_low,
    .er_max, .ph_max, .d_max, .uso_max, .dso_max, .bub_max,
    .er_hard, .ph_hard, .d_hard, .uso_hard, .dso_hard, .bub_hard,
    .er_prime, .ph_prime, .d_prime, .uso_prime, .dso_prime, .bub_prime,
    .er_btty, .ph_btty, .d_btty, .uso_btty, .dso_btty, .bub_btty,
    .er_over, .ph_over, .d_over, .uso_over, .dso_over, .bub_over,
    .er_under, .ph_under, .d_under, .uso_under, .dso_under, .bub_under]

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
  obtain ⟨snd, hev, hM⟩ : ∃ snd : Occurrence, Occurs ea.stop_pumping_completely (effectiveEnd snd) ∧
      AT.«stop_pumping_completely/M» ea (birth snd) := by
    generalize h : r.step i = τ at hτ
    unfold stopping at hτ
    repeat' (rcases List.mem_cons.mp hτ with rfl | hτ; rotate_left)
    · exact absurd hτ List.not_mem_nil
    all_goals first
      | exact AT.«sends:er.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph.2.3.1» ea r hinit hi h
      | exact AT.«sends:d.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_low.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_max.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_hard.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_prime.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_btty.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_over.2.3.1» ea r hinit hi h
      | exact AT.«sends:er_under.2.3.1» ea r hinit hi h
      | exact AT.«sends:ph_under.2.3.1» ea r hinit hi h
      | exact AT.«sends:d_under.2.3.1» ea r hinit hi h
      | exact AT.«sends:uso_under.2.3.1» ea r hinit hi h
      | exact AT.«sends:dso_under.2.3.1» ea r hinit hi h
      | exact AT.«sends:bub_under.2.3.1» ea r hinit hi h
  exact ⟨snd, SYS.PCA_Function_i.PCA_Function_i_correct es .ha_1 () _
    (ha_1_source w hM), p.delivers hev⟩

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
