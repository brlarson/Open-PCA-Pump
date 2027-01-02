import PO
import PCA
import SYS
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# InfusionRate:  the rate Rate_Controller puts out reaches the patient

Rate_Controller (`PCA.lean`) puts the infusion flow rate out at its data port
`infusion_flow_rate`:  each of its 50 transitions that set it (`rxpri`, `prd_end_priming`, `prd_timeout`, `pri`, `sap`, `patient_button`, `vtbi_delivered`, `square_bolus`, `square_delivered`, `pb_square`, `pb_square_delivered`, `alarm_halt_ButtonDuringSquare_hw_detected_failure`, `alarm_halt_ButtonDuringSquare_stop_pumping_completely`, `alarm_halt_PumpCCBRate_hw_detected_failure`, `alarm_halt_PumpCCBRate_stop_pumping_completely`, `alarm_halt_PumpBasalRate_hw_detected_failure`, `alarm_halt_PumpBasalRate_stop_pumping_completely`, `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`, `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`, `alarm_kvo_ButtonDuringSquare`, `alarm_kvo_PumpCCBRate`, `alarm_kvo_PumpBasalRate`, `alarm_kvo_PumpPatientButtonVTBI`, `stop_PumpBasalRate`, `stop_PumpPatientButtonVTBI`, `stop_PumpCCBRate`, `stop_ButtonDuringSquare`, `stop_PumpKVORate`, `alarm_halt_WaitForStart_hw_detected_failure`, `alarm_halt_WaitForStart_stop_pumping_completely`, `alarm_halt_Priming_hw_detected_failure`, `alarm_halt_Priming_stop_pumping_completely`, `alarm_halt_PumpKVORate_hw_detected_failure`, `alarm_halt_PumpKVORate_stop_pumping_completely`, `alarm_kvo_WaitForStart`, `alarm_kvo_Priming`, `network_kvo_PumpBasalRate`, `network_kvo_PumpPatientButtonVTBI`, `network_kvo_PumpCCBRate`, `network_kvo_ButtonDuringSquare`, `resume_network_kvo`, `alarm_kvo_PumpNetworkKVORate`, `alarm_halt_PumpNetworkKVORate_hw_detected_failure`, `alarm_halt_PumpNetworkKVORate_stop_pumping_completely`, `stop_PumpNetworkKVORate`, `flush_WaitForStart`, `flush_PumpingSuspended`, `end_flush`, `alarm_halt_Flushing_hw_detected_failure`, `alarm_halt_Flushing_stop_pumping_completely`) sends it, its value
`PUMP_RATE()` when the send starts (`PCA.«sends:...»`, ReduceAtomic's SendDataPort).  This file
chains the proofs on to the patient:

1. **the send** (`PCA.«sends:...»`):  in every run of Rate_Controller that starts in `powerOn` with
   its assertion true, whenever one of those transitions is taken, the value it sends at
   `infusion_flow_rate` is `PUMP_RATE()`, over its `la`;
2. **to the pump** (`SYS.PCA_Function_i`, `o_sa_1_value`, from SYS_0.lean's obligation):  what
   Rate_Controller's port says of the value, with its assumptions (`AXIOM_LA`, `la` is the ghost
   `LAST_ACTION_A`), the pump's `rate` may assume:  `PUMP_RATE()` over the ghost;
3. **the pump** (`Pump`):  the value at its `rate` is the one sent (the connections from
   `infusion_flow_rate` to `pump.rate`, plain connections, whose data the model gives no
   semantics:  stated), and its contract, Mechanical_Pump_func's guaranty (not in BLESS,
   2026-12-08):  it infuses at the rate it is given, `INFUSION_RATE`;
4. **to the patient** (`SYS.Open_PCA_Context_i`, `infusion_set_1_value`):  the pump system's
   `drug_outlet` puts the drug out at `INFUSION_RATE` (a contract, not in BLESS), what the
   patient's `infused_drug` may assume.  All of them are volume flow rates
   (`iPCA_Types::FlowRate`, `Physical_Types::FluidFlow`), read in m³/s (2026-12-28).

So whenever Rate_Controller sets the rate, what the pump assumes of it and what the patient
assumes of the drug infused both hold, the rate the patient receives the rate it sent
(`rate_reaches_patient`).  The components' VCs are proved apart, each over its own `Env`:
`Wiring` and `ContextWiring` state that the features their connections' ends read are
Rate_Controller's (its usage `rate_controller` is `Rate_Controller`) and the package's ghosts.
-/

namespace InfusionRate

/-- The features `PCA_Function.i`'s connection `o_sa_1_value` reads are Rate_Controller's:  its
ports and variables (its usage `rate_controller` its own occurrence), and the package's ghosts
(`iPCA_Assertions`) and properties (`iPCA_Properties`). -/
structure Wiring (er : PCA.Env) (es : SYS.PCA_Function_i.Env) : Prop where
  rate_controller : es.rate_controller = er.Rate_Controller
  la : es.la = er.la
  iPCA_Assertions : es.iPCA_Assertions = er.iPCA_Assertions
  LAST_ACTION_A : es.LAST_ACTION_A = er.LAST_ACTION_A
  square_duration : es.square_duration = er.square_duration
  SQUARE_BOLUS_DURATION : es.SQUARE_BOLUS_DURATION = er.SQUARE_BOLUS_DURATION
  begin_infusion : es.begin_infusion = er.begin_infusion
  RxOKAY : es.RxOKAY = er.RxOKAY
  patient_request_not_too_soon : es.patient_request_not_too_soon = er.patient_request_not_too_soon
  PATIENT_REQUEST_NOT_TOO_SOON : es.PATIENT_REQUEST_NOT_TOO_SOON = er.PATIENT_REQUEST_NOT_TOO_SOON
  at_max_drug_per_hour : es.at_max_drug_per_hour = er.at_max_drug_per_hour
  MAX_DRUG_PER_HOUR : es.MAX_DRUG_PER_HOUR = er.MAX_DRUG_PER_HOUR
  iPCA_Properties : es.iPCA_Properties = er.iPCA_Properties
  Samples_Per_Hour : es.Samples_Per_Hour = er.Samples_Per_Hour
  INFUSION_RATE : es.INFUSION_RATE = er.INFUSION_RATE
  Period : es.Period = er.Period
  PATIENT_BOLUS_RATE : es.PATIENT_BOLUS_RATE = er.PATIENT_BOLUS_RATE
  patient_bolus_rate : es.patient_bolus_rate = er.patient_bolus_rate
  itm : es.itm = er.itm
  value : es.value = er.value
  SQUARE_BOLUS_RATE : es.SQUARE_BOLUS_RATE = er.SQUARE_BOLUS_RATE
  square_bolus_rate : es.square_bolus_rate = er.square_bolus_rate
  BASAL_RATE : es.BASAL_RATE = er.BASAL_RATE
  basal_rate : es.basal_rate = er.basal_rate
  PRESCRIBED_VTBI : es.PRESCRIBED_VTBI = er.PRESCRIBED_VTBI
  vtbi : es.vtbi = er.vtbi
  minimum_time_between_bolus : es.minimum_time_between_bolus = er.minimum_time_between_bolus
  MINIMUM_TIME_BETWEEN_BOLUS : es.MINIMUM_TIME_BETWEEN_BOLUS = er.MINIMUM_TIME_BETWEEN_BOLUS
  Prime_Rate : es.Prime_Rate = er.Prime_Rate
  Max_Rate : es.Max_Rate = er.Max_Rate
  Maximum_Bolus_Duration : es.Maximum_Bolus_Duration = er.Maximum_Bolus_Duration
  KVO_Rate : es.KVO_Rate = er.KVO_Rate

/-- `Open_PCA_Context.i`'s connection `infusion_set_1_value` reads the same ghost `INFUSION_RATE`. -/
structure ContextWiring (es : SYS.PCA_Function_i.Env) (ec : SYS.Open_PCA_Context_i.Env) : Prop where
  iPCA_Assertions : ec.iPCA_Assertions = es.iPCA_Assertions
  INFUSION_RATE : ec.INFUSION_RATE = es.INFUSION_RATE

/-- The pump (`Mechanical_Pump_func`) as the proofs see it:  the value at its `rate`, a real; that
it is what Rate_Controller puts out at `infusion_flow_rate` (the connections along the way are
plain connections, whose data the model gives no semantics); and its contract, its guaranty
(not in BLESS):  it infuses at the rate it is given, the ghost `INFUSION_RATE`. -/
structure Pump (er : PCA.Env) (es : SYS.PCA_Function_i.Env) where
  rate : Time → ℝ
  delivered : ∀ t, rate t = realOf (GetIn er.infusion_flow_rate er.itm er.value t)
  contract : ∀ t, realOf (Get es.iPCA_Assertions es.INFUSION_RATE t) = rate t

variable {er : PCA.Env} {es : SYS.PCA_Function_i.Env} {ec : SYS.Open_PCA_Context_i.Env}

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- What Rate_Controller's `infusion_flow_rate` says of the value it puts out, with its
assumptions (which hold at every instant, `PCA.Env.assume`), is `o_sa_1_value`'s source end's
assertion of it. -/
theorem o_sa_source (w : Wiring er es) {t : Time} (hV : PCA.«infusion_flow_rate/V» er t) :
    SYS.PCA_Function_i.source es .o_sa_1_value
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

/-- **The rate Rate_Controller puts out, when it is `PUMP_RATE()`, reaches the patient.**  At an
instant `t` when the value at `infusion_flow_rate` is what its value assertion says, what the
pump's `rate` assumes of it holds (`o_sa_1_value`'s target end:  `PUMP_RATE()` over the ghost
`LAST_ACTION_A`), and with the pump's contract, what the patient's `infused_drug` assumes of the
drug infused holds of that same value (`infusion_set_1_value`'s target end:  it is
`INFUSION_RATE`). -/
theorem rate_reaches_patient_at (w : Wiring er es) (wc : ContextWiring es ec) (p : Pump er es)
    {t : Time} (hV : PCA.«infusion_flow_rate/V» er t) :
    SYS.PCA_Function_i.target es .o_sa_1_value
        (realOf (GetIn er.infusion_flow_rate er.itm er.value t)) t ∧
      SYS.Open_PCA_Context_i.target ec .infusion_set_1_value
        (realOf (GetIn er.infusion_flow_rate er.itm er.value t)) t := by
  have hs : SYS.Open_PCA_Context_i.source ec .infusion_set_1_value
      (realOf (GetIn er.infusion_flow_rate er.itm er.value t)) t := by
    simp only [SYS.Open_PCA_Context_i.source, wc.iPCA_Assertions, wc.INFUSION_RATE, PO.dsl_eq]
    rw [p.contract t, p.delivered t]
  exact ⟨SYS.PCA_Function_i.PCA_Function_i_correct es .o_sa_1_value _ _ (o_sa_source w hV),
    SYS.Open_PCA_Context_i.Open_PCA_Context_i_correct ec .infusion_set_1_value _ _ hs⟩

/-- **The rate reaches the patient.**  In every run of Rate_Controller that starts in `powerOn`
with its assertion true, whenever a transition that sets the infusion flow rate is taken, it sends
the rate at `infusion_flow_rate`;  when the send starts, what the pump's `rate` assumes of it holds,
and, with the pump's contract, so does what the patient's `infused_drug` assumes of the drug
infused, the rate the patient receives the one sent. -/
theorem rate_reaches_patient (w : Wiring er es) (wc : ContextWiring es ec) (p : Pump er es)
    {n : ℕ} (r : Run (PCA.machine er) n)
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
    ∃ snd : Occurrence,
      SYS.PCA_Function_i.target es .o_sa_1_value
          (realOf (GetIn er.infusion_flow_rate er.itm er.value (birth snd))) (birth snd) ∧
        SYS.Open_PCA_Context_i.target ec .infusion_set_1_value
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
  exact ⟨snd, rate_reaches_patient_at w wc p hV⟩

end InfusionRate
