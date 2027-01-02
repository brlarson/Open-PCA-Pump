import PO
import PCA
import FRC
import SYS
import InfusionRate
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FlowCheck:  the rate and mode reach the flow check, and the faults it finds the alarm

Flow_Rate_Checker (`FRC.lean`, 2026-12-29) compares the measured flow with the rate commanded, by
mode.  This file chains what its proof takes on trust to the parts that make it true, and what it
proves to the part that relies on it:

- `rate_reaches_check`, `mode_reaches_check`:  whenever Rate_Controller sets the infusion flow
  rate, it sends it, and then why it pumps so (`Pumping_Mode`);  what the safety subsystem's ports
  assume of each, `PUMP_RATE()` and `PUMPING_MODE()` over the ghost `LAST_ACTION_A`, holds when its
  send starts (`PCA_Function.i`'s connections `o_s_1_value` and `o_s_17_value`);
- `basal_over_reaches` .. `square_bolus_under_reaches`:  whenever Flow_Rate_Checker finds a fault,
  what Alarm_Thread's port assumes, that there is one, holds when it sends, and the event arrives
  there (`PCA_Alarm_Process.i`'s `baso` .. `sbu`).

Between them is Flow_Rate_Checker's assumption that the values at its ports, frozen at each
dispatch, are those then (`FRC.Env.assume`).  They are two sends, so between them the rate may be the
new one and the mode the old;  the checker takes each change as a new setting, and counts again.

The measured flow is the ghost `MEASURED_FLOW_RATE`, the downstream monitor's contract:  that the
sensor is right within its tolerance is not proved, nor is it here (R5.1.0(1), to be tested).
-/

namespace FlowCheck

variable {er : PCA.Env} {es : SYS.PCA_Function_i.Env} {ef : FRC.Env}
  {ea : SYS.PCA_Alarm_Process_i.Env}

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- What Rate_Controller's `infusion_flow_rate` says of the value it puts out, with its assumptions, is
`o_s_1_value`'s source end's assertion of it. -/
theorem rate_source (w : InfusionRate.Wiring er es) {t : Time} (hV : PCA.«infusion_flow_rate/V» er t) :
    SYS.PCA_Function_i.source es .o_s_1_value
      (realOf (GetIn er.infusion_flow_rate er.itm er.value t)) t := by
  have hA := er.assume t
  simp only [SYS.PCA_Function_i.source, w.rate_controller, w.la, w.iPCA_Assertions, w.LAST_ACTION_A, w.begin_infusion, w.RxOKAY,
      w.patient_request_not_too_soon, w.PATIENT_REQUEST_NOT_TOO_SOON, w.at_max_drug_per_hour,
      w.MAX_DRUG_PER_HOUR, w.iPCA_Properties, w.Samples_Per_Hour, w.INFUSION_RATE, w.Period,
      w.PATIENT_BOLUS_RATE, w.patient_bolus_rate, w.itm, w.value, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate, w.BASAL_RATE, w.basal_rate, w.PRESCRIBED_VTBI, w.vtbi,
      w.square_duration, w.SQUARE_BOLUS_DURATION, w.minimum_time_between_bolus,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.Prime_Rate, w.Max_Rate, w.Maximum_Bolus_Duration, w.KVO_Rate]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> assumption

/-- **The rate reaches the safety subsystem.**  In every run of
Rate_Controller that starts in `powerOn` with its assertion true, whenever a transition that sets the infusion flow rate is taken, it sends the rate
at `infusion_flow_rate`, and what the safety subsystem's port assumes of the value holds when the
send starts. -/
theorem rate_reaches_check (w : InfusionRate.Wiring er es) {n : ℕ} (r : Run (PCA.machine er) n)
    (hinit : 0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion er .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PCA.Trans.rxpri ∨
      r.step i = PCA.Trans.prd_end_priming ∨
      r.step i = PCA.Trans.prd_timeout ∨
      r.step i = PCA.Trans.pri ∨
      r.step i = PCA.Trans.sap ∨
      r.step i = PCA.Trans.patient_button ∨
      r.step i = PCA.Trans.vtbi_delivered ∨
      r.step i = PCA.Trans.square_bolus ∨
      r.step i = PCA.Trans.square_delivered ∨
      r.step i = PCA.Trans.pb_square ∨
      r.step i = PCA.Trans.pb_square_delivered ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.alarm_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpBasalRate ∨
      r.step i = PCA.Trans.stop_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpCCBRate ∨
      r.step i = PCA.Trans.stop_ButtonDuringSquare ∨
      r.step i = PCA.Trans.stop_PumpKVORate ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_Priming_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Priming_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_WaitForStart ∨
      r.step i = PCA.Trans.alarm_kvo_Priming ∨
      r.step i = PCA.Trans.network_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.network_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.network_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.network_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.resume_network_kvo ∨
      r.step i = PCA.Trans.alarm_kvo_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.stop_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.flush_WaitForStart ∨
      r.step i = PCA.Trans.flush_PumpingSuspended ∨
      r.step i = PCA.Trans.end_flush ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, SYS.PCA_Function_i.target es .o_s_1_value
      (realOf (GetIn er.infusion_flow_rate er.itm er.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PCA.«infusion_flow_rate/V» er (birth snd) := by
    rcases hτ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact PCA.«sends:rxpri.4» er r hinit hi h
    · exact PCA.«sends:prd_end_priming.4» er r hinit hi h
    · exact PCA.«sends:prd_timeout.3» er r hinit hi h
    · exact PCA.«sends:pri.4» er r hinit hi h
    · exact PCA.«sends:sap.4» er r hinit hi h
    · exact PCA.«sends:patient_button.4» er r hinit hi h
    · exact PCA.«sends:vtbi_delivered.3» er r hinit hi h
    · exact PCA.«sends:square_bolus.5» er r hinit hi h
    · exact PCA.«sends:square_delivered.3» er r hinit hi h
    · exact PCA.«sends:pb_square.5» er r hinit hi h
    · exact PCA.«sends:pb_square_delivered.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:stop_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpKVORate.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_WaitForStart.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_Priming.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:resume_network_kvo.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpNetworkKVORate.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpNetworkKVORate.4» er r hinit hi h
    · exact PCA.«sends:flush_WaitForStart.4» er r hinit hi h
    · exact PCA.«sends:flush_PumpingSuspended.4» er r hinit hi h
    · exact PCA.«sends:end_flush.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_stop_pumping_completely.4» er r hinit hi h
  exact ⟨snd, SYS.PCA_Function_i.PCA_Function_i_correct es .o_s_1_value _ _ (rate_source w hV)⟩

/-- What Rate_Controller's `Pumping_Mode` says of the value it puts out, with its assumptions, is
`o_s_17_value`'s source end's assertion of it. -/
theorem mode_source (w : InfusionRate.Wiring er es) {t : Time} (hV : PCA.«Pumping_Mode/V» er t) :
    SYS.PCA_Function_i.source es .o_s_17_value
      (GetIn er.Pumping_Mode er.itm er.value t) t := by
  have hA := er.assume t
  simp only [SYS.PCA_Function_i.source, w.rate_controller, w.la, w.iPCA_Assertions, w.LAST_ACTION_A, w.begin_infusion, w.RxOKAY,
      w.patient_request_not_too_soon, w.PATIENT_REQUEST_NOT_TOO_SOON, w.at_max_drug_per_hour,
      w.MAX_DRUG_PER_HOUR, w.iPCA_Properties, w.Samples_Per_Hour, w.INFUSION_RATE, w.Period,
      w.PATIENT_BOLUS_RATE, w.patient_bolus_rate, w.itm, w.value, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate, w.BASAL_RATE, w.basal_rate, w.PRESCRIBED_VTBI, w.vtbi,
      w.square_duration, w.SQUARE_BOLUS_DURATION, w.minimum_time_between_bolus,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.Prime_Rate, w.Max_Rate, w.Maximum_Bolus_Duration, w.KVO_Rate]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> assumption

/-- **The mode reaches the safety subsystem.**  In every run of
Rate_Controller that starts in `powerOn` with its assertion true, whenever a transition that sets the infusion flow rate is taken, it sends the mode
at `Pumping_Mode`, and what the safety subsystem's port assumes of the value holds when the
send starts. -/
theorem mode_reaches_check (w : InfusionRate.Wiring er es) {n : ℕ} (r : Run (PCA.machine er) n)
    (hinit : 0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion er .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PCA.Trans.rxpri ∨
      r.step i = PCA.Trans.prd_end_priming ∨
      r.step i = PCA.Trans.prd_timeout ∨
      r.step i = PCA.Trans.pri ∨
      r.step i = PCA.Trans.sap ∨
      r.step i = PCA.Trans.patient_button ∨
      r.step i = PCA.Trans.vtbi_delivered ∨
      r.step i = PCA.Trans.square_bolus ∨
      r.step i = PCA.Trans.square_delivered ∨
      r.step i = PCA.Trans.pb_square ∨
      r.step i = PCA.Trans.pb_square_delivered ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.alarm_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpBasalRate ∨
      r.step i = PCA.Trans.stop_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpCCBRate ∨
      r.step i = PCA.Trans.stop_ButtonDuringSquare ∨
      r.step i = PCA.Trans.stop_PumpKVORate ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_Priming_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Priming_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_WaitForStart ∨
      r.step i = PCA.Trans.alarm_kvo_Priming ∨
      r.step i = PCA.Trans.network_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.network_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.network_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.network_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.resume_network_kvo ∨
      r.step i = PCA.Trans.alarm_kvo_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.stop_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.flush_WaitForStart ∨
      r.step i = PCA.Trans.flush_PumpingSuspended ∨
      r.step i = PCA.Trans.end_flush ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, SYS.PCA_Function_i.target es .o_s_17_value
      (GetIn er.Pumping_Mode er.itm er.value (birth snd)) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PCA.«Pumping_Mode/V» er (birth snd) := by
    rcases hτ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact PCA.«sends:rxpri.6» er r hinit hi h
    · exact PCA.«sends:prd_end_priming.6» er r hinit hi h
    · exact PCA.«sends:prd_timeout.5» er r hinit hi h
    · exact PCA.«sends:pri.6» er r hinit hi h
    · exact PCA.«sends:sap.6» er r hinit hi h
    · exact PCA.«sends:patient_button.6» er r hinit hi h
    · exact PCA.«sends:vtbi_delivered.5» er r hinit hi h
    · exact PCA.«sends:square_bolus.7» er r hinit hi h
    · exact PCA.«sends:square_delivered.5» er r hinit hi h
    · exact PCA.«sends:pb_square.7» er r hinit hi h
    · exact PCA.«sends:pb_square_delivered.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_ButtonDuringSquare.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpCCBRate.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpBasalRate.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpPatientButtonVTBI.6» er r hinit hi h
    · exact PCA.«sends:stop_PumpBasalRate.6» er r hinit hi h
    · exact PCA.«sends:stop_PumpPatientButtonVTBI.6» er r hinit hi h
    · exact PCA.«sends:stop_PumpCCBRate.6» er r hinit hi h
    · exact PCA.«sends:stop_ButtonDuringSquare.6» er r hinit hi h
    · exact PCA.«sends:stop_PumpKVORate.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_WaitForStart.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_Priming.6» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpBasalRate.6» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpPatientButtonVTBI.6» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpCCBRate.6» er r hinit hi h
    · exact PCA.«sends:network_kvo_ButtonDuringSquare.6» er r hinit hi h
    · exact PCA.«sends:resume_network_kvo.6» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpNetworkKVORate.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6» er r hinit hi h
    · exact PCA.«sends:stop_PumpNetworkKVORate.6» er r hinit hi h
    · exact PCA.«sends:flush_WaitForStart.6» er r hinit hi h
    · exact PCA.«sends:flush_PumpingSuspended.6» er r hinit hi h
    · exact PCA.«sends:end_flush.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_hw_detected_failure.6» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_stop_pumping_completely.6» er r hinit hi h
  exact ⟨snd, SYS.PCA_Function_i.PCA_Function_i_correct es .o_s_17_value _ _ (mode_source w hV)⟩

/-- The ghosts `PCA_Alarm_Process.i`'s connections from Flow_Rate_Checker assert at their target ends
are the checker's. -/
structure Wiring (ef : FRC.Env) (ea : SYS.PCA_Alarm_Process_i.Env) : Prop where
  iPCA_Assertions : ea.iPCA_Assertions = ef.iPCA_Assertions
  BASAL_OVER_INFUSION : ea.BASAL_OVER_INFUSION = ef.BASAL_OVER_INFUSION
  BASAL_UNDER_INFUSION : ea.BASAL_UNDER_INFUSION = ef.BASAL_UNDER_INFUSION
  BOLUS_OVER_INFUSION : ea.BOLUS_OVER_INFUSION = ef.BOLUS_OVER_INFUSION
  BOLUS_UNDER_INFUSION : ea.BOLUS_UNDER_INFUSION = ef.BOLUS_UNDER_INFUSION
  SQUARE_OVER_INFUSION : ea.SQUARE_OVER_INFUSION = ef.SQUARE_OVER_INFUSION
  SQUARE_UNDER_INFUSION : ea.SQUARE_UNDER_INFUSION = ef.SQUARE_UNDER_INFUSION

/-- **`basal_overinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `basal_over`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem basal_over_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.basal_overinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.basal_over) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .baso () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:basal_over.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.BASAL_OVER_INFUSION]
  exact hM

/-- **`basal_underinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `basal_under`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem basal_under_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.basal_underinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.basal_under) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .basu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:basal_under.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.BASAL_UNDER_INFUSION]
  exact hM

/-- **`bolus_overinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `bolus_over`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem bolus_over_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.bolus_overinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.bolus_over) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .bolo () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:bolus_over.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.BOLUS_OVER_INFUSION]
  exact hM

/-- **`bolus_underinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `bolus_under`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem bolus_under_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.bolus_underinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.bolus_under) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .bolu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:bolus_under.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.BOLUS_UNDER_INFUSION]
  exact hM

/-- **`square_bolus_overinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `square_bolus_over`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem square_bolus_over_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.square_bolus_overinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.square_bolus_over) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .sbo () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:square_bolus_over.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.SQUARE_OVER_INFUSION]
  exact hM

/-- **`square_bolus_underinfusion` reaches Alarm_Thread.**  In every run of Flow_Rate_Checker that starts in
`powerOn` with its assertion true, whenever it takes `square_bolus_under`, there is
such a fault when it sends, as Alarm_Thread's port assumes, and the event arrives there. -/
theorem square_bolus_under_reaches (w : Wiring ef ea) {p : Occurrence}
    (c : EventConnectionSemantics ef.square_bolus_underinfusion p) {n : ℕ} (r : Run (FRC.machine ef) n)
    (hinit : 0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion ef .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = FRC.Trans.square_bolus_under) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .sbu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ := FRC.«sends:square_bolus_under.1» ef r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.SQUARE_UNDER_INFUSION]
  exact hM

end FlowCheck
