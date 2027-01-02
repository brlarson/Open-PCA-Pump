import PO
import PCA
import PBC
import PC
import AT
import DL
import EL
import FL
import PWC
import MDW
import RVT
import ReservoirVolume
import CRA
import Inactivity
import FRC
import ASG
import ASW
import CBA
import BT
import SYS
import StopPump
import InfusionRate
import Values
import FlowCheck
import AlertSequence
import PowerOn
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# WholeSystem:  the Open PCA Pump is correct, as far as its model's behavior goes

The Open PCA Pump (`iPCA_*.sysml`, from the Open PCA Pump's AADL and BLESS), as BLESS's
compositional verification has it:  each thread with behavior is correct, each component with
subcomponents is correct, and a STOP_PUMP condition reaches the pump's `halt`.  This file puts
together what the other files prove:

- **the threads** (`PCA.lean`, `PBC.lean`, `PC.lean`, `AT.lean`, `DL.lean`, `EL.lean`, `FL.lean`,
  `PWC.lean`, `MDW.lean`, `FRC.lean`, `ASG.lean`, `ASW.lean`, `CBA.lean`, `RVT.lean`, `CRA.lean`, and `BT.lean`,
  Boss_Thread, written by the SFS Proof Assistant's Correct.py):  every run of each that starts in
  `powerOn` (Boss_Thread, at its power switch) with its assertion true is correct (`PO.Correct`:  each state's assertion holds when it
  is dispatched or left, the invariant at each entry to a complete state, and an execution state is
  never left without an enabled transition);
- **the components with subcomponents** (`SYS.lean`, written by Composite.py):  at every instant,
  what each connection's source end asserts, its target end may rely on
  (`PO.Composite.Correct`);
- **the infusion rate to the patient** (`InfusionRate.lean`):  whenever Rate_Controller sets
  the rate, what the pump's `rate` assumes of it holds when it is sent, and, with the pump's
  contract, what the patient's `infused_drug` assumes of the drug infused, the rate it was sent;
- **the prescription's values and the rate to their receivers** (`Values.lean`):  whenever
  Prescription_Checker sends a rate or limit, or Rate_Controller the infusion rate, what its
  receiver in `Operation_Thread_Group.i` assumes of it holds when it is sent;
- **the hourly limit to Rate_Controller** (`Values.pom_reaches`, 2026-12-28):  whenever
  Max_Drug_Per_Hour_Watcher finds that the drug infused in the last hour has reached
  `MAX_DRUG_PER_HOUR`, what Rate_Controller's `at_max_drug_per_hour` assumes holds when it sends,
  and the event arrives there;
- **the flow check** (`FlowCheck.lean`, 2026-12-29):  whenever Rate_Controller sets the rate, what the
  safety subsystem's ports, for Flow_Rate_Checker, assume of the rate and its mode holds when each
  is sent;  and whenever Flow_Rate_Checker finds over- or under-infusion, what Alarm_Thread's port
  assumes holds when it sends, and the event arrives there;
- **the third alert-stop-start sequence** (`AlertSequence.lean`, 2026-12-29):  whenever
  Alert_Sequence_Watcher finds it, what Alarm_Thread's port assumes holds when it sends, and the
  event arrives there;
- **the clinician's way to infusing** (`PowerOn.lean`, 2026-12-29):  Boss_Thread infuses only by way of
  every step of UC1, and what it tells Rate_Controller, to prime, to infuse, to stop and to flush,
  arrives there, `RxOKAY` true when it says to infuse;
- **an inactive clinician** (`Inactivity.lean`, 2026-12-30):  found so before infusion begins,
  Alarm_Thread and Clinician_Reauthenticator hear of it, and Boss_Thread goes on only once the clinician
  has been authenticated again;
- **a low or an empty reservoir** (`ReservoirVolume.lean`, 2026-12-30):  whenever
  Reservoir_Volume_Tracker finds it, what Alarm_Thread's and Boss_Thread's ports assume holds when it
  sends, and the event arrives at both;
- **STOP_PUMP to the pump's `halt`** (`StopPump.lean`):  whenever Alarm_Thread finds one (its
  transitions `StopPump.stopping`), what the pump's `halt` assumes holds when it sends, and the
  event arrives there, and at Rate_Controller and Boss_Thread (2027-01-01);  likewise the
  Error_Detector's `halt`, on its contract, at the pump.

`Model` is the system as the proofs see it:  each part's features (its `Env`, with its
assumptions), how Alarm_Thread's are wired to `PCA_Function.i`'s, and the `halt` events' paths.

## What it relies on, not proved

- **What Boss_Thread is told.**  Its assumptions (`BT.Env.assume`) say that `RxOKAY` is true when
  Prescription_Checker says `prescription_okay`, as that thread guarantees, and that the value at its
  `log_event` is the new event record.  That the self-test, the scans and the authentications it waits
  for are right is their parts', which have no behavior in the model.
- **The devices' contracts.**  Twelve guaranties and values of parts with no behavior in the model
  ("Not in BLESS", 2026-12-08, the last five 2027-01-01) are the source ends of connections:  what the components'
  correctness gives at their targets holds when they do.  The Error_Detector's `halt`
  (`PCA_Function.i`'s `ha_2`) and `illuminate` (`Safety.i`'s and `iPCA_Safety.i`'s `i`); the patient
  button's `request_bolus` (`sa_o_3`); the GUI's `confirm_soft_limit_exception` and
  `reject_soft_limit_exception` (`g_o_8`, `g_o_10`); the drug library load's value (`mc_f_o_3_value`,
  in `Generic_Medical_Function.i` and `PCA_Function.i`); the pump's `drug_outlet` value
  (`Open_PCA_Context.i`'s `infusion_set_1_value`) and that of the board's tube connector
  (`infusion_set_2_value`);  and what the monitors and the pump report to Alarm_Thread, air in line,
  each occlusion and overheating (`PCA_Function.i`'s `s_p_1`, `s_p_4`, `s_p_5`, `s_p_6`).  And the pump's own (Mechanical_Pump_func's
  guaranty, 2026-12-08):  it infuses at the rate it is given (`Model.pump`, with that the value
  at its `rate` is the one sent:  the connections there are plain connections, whose data the
  model gives no semantics).  So are the battery and power supply (`Power.i`'s values) and
  the downstream monitor (`PCA_Function.i`'s `s_p_3_value`), which the AADL gives no BLESS.  Their evidence is elsewhere:  device
  specifications, the EMV2 analysis, the assurance case (PREMIS GSN 307).
- **What four ghosts are** (2027-01-01).  Alarm_Thread assumes each when told, and its sender says what it
  is, among its assumptions:  `MAX_DOSE_INFUSED`, that the last hour's drug is at its limit (`MDW.Env.assume`);
  `HARD_LIMIT_VIOLATED`, that the prescription is outside one (`PC.Env.assume`);  `DRUG_NOT_IN_LIBRARY`, that
  no record has the drug's code (`DL.Env.assume`);  `PRIME_FAIL`, that priming was not stopped in 6 s
  (`BT.Env.assume`).
- **What Max_Drug_Per_Hour_Watcher samples.**  Its assumptions (`MDW.Env.assume`) say that the rate
  at its `infusion_flow_rate`, frozen at each dispatch, is the pump's `INFUSION_RATE` then, and that
  `MAX_DRUG_PER_HOUR` does not change between dispatches;  its `powerOn`, that nothing was infused
  before operation.  The drug it totals is 3600 samples, one a second, not an integral.
- **What Reservoir_Volume_Tracker samples.**  Its assumptions (`RVT.Env.assume`) say that the flow at its
  port, frozen at each dispatch, is the one measured then, and what `LOW_RESERVOIR` and
  `EMPTY_RESERVOIR` are:  that less than 1 ml and 0.5 ml is left by its reckoning, not in the vial.
- **What Flow_Rate_Checker samples.**  Its assumptions (`FRC.Env.assume`) say that the rate, mode and
  measured flow at its ports, frozen at each dispatch, are those then, and what each of the six
  faults is (`BASAL_OVER_INFUSION` .. `SQUARE_UNDER_INFUSION`, in its samples, one each 5 ms);  and that
  no rate commanded is less than 0;  its
  `powerOn`, that the pump was off and nothing flowed before operation.
- **The infusion rate** reaches the patient (`InfusionRate.lean`) on the pump's contract,
  which idealizes BLESS's "within tolerance of commanded and measured rates" to none.
- **The threads' other outputs:**  each is proved sent with its port's guaranty or value
  (Correct.py's `«sends:...»`, in each thread's file);  chained here through their connections
  are Alarm_Thread's `stop_pumping_completely`, Rate_Controller's `infusion_flow_rate` and
  Prescription_Checker's rates and limits, `minimum_time_between_bolus` among them (2026-12-09).
- **iPCA_Network_Interface_Thread** (2026-12-29) states no assertion, so there is nothing to prove of
  it;  and nothing in the model yet sends it a message from the network.
- **`PATIENT_REQUEST_NOT_TOO_SOON`** is no longer relied on:  its defining equation, a hypothesis in
  the assumptions of Rate_Controller, Patient_Bolus_Checker and the composites that read it, has
  exactly one solution (`NotTooSoon.lean`, 2026-12-09), so those assumptions do not make the
  theorems vacuous, and each part's predicate is that solution.
- **The alarms to the GUI.**  The GUI's alarm ports assume nothing, and the connections to them are
  not IPI's event connections:  nothing is proved of them but that Alarm_Thread sends
  (`AT.«sends:...»`).
-/

namespace WholeSystem

/-- The Open PCA Pump as the proofs see it:  the features each part's VCs read and its
assumptions (`Env`), Alarm_Thread's features those `PCA_Function.i` reads (`StopPump.Wiring`), the
`halt` events' paths as IPI's event connections. -/
structure Model where
  /-- the threads with behavior -/
  pca : PCA.Env
  pbc : PBC.Env
  pc : PC.Env
  alarm : AT.Env
  dl : DL.Env
  el : EL.Env
  fl : FL.Env
  pwc : PWC.Env
  mdw : MDW.Env
  frc : FRC.Env
  asg : ASG.Env
  asw : ASW.Env
  cba : CBA.Env
  boss : BT.Env
  tracker : RVT.Env
  reauth : CRA.Env
  /-- the components with subcomponents -/
  genericMedicalFunction : SYS.Generic_Medical_Function_i.Env
  safety : SYS.Safety_i.Env
  context : SYS.Open_PCA_Context_i.Env
  pcaFunction : SYS.PCA_Function_i.Env
  operationProcess : SYS.Operation_Process_i.Env
  operationThreadGroup : SYS.Operation_Thread_Group_i.Env
  power : SYS.Power_i.Env
  ipcaSafety : SYS.iPCA_Safety_i.Env
  alarmProcess : SYS.PCA_Alarm_Process_i.Env
  /-- Alarm_Thread's features are those `PCA_Function.i`'s `ha_1` reads -/
  stopWiring : StopPump.Wiring alarm pcaFunction
  /-- Alarm_Thread's `stop_pumping_completely` to the pump's `halt` -/
  stopPath : StopPump.Path alarm.stop_pumping_completely
  /-- and to Rate_Controller and Boss_Thread -/
  stopToOperation : StopPump.ToOperation alarm.stop_pumping_completely pca.stop_pumping_completely
    boss.stop_pumping_completely
  /-- the Error_Detector's `halt`, and `Safety.i`'s delegation out `stop` to the safety
  subsystem's `halt` -/
  errorDetect : Occurrence
  errorStop : EventConnectionOutSemantics errorDetect stopPath.ss
  /-- Rate_Controller's features are those `PCA_Function.i`'s `o_sa_1_value` reads, and the
  ghost `INFUSION_RATE` is `Open_PCA_Context.i`'s -/
  rateWiring : InfusionRate.Wiring pca pcaFunction
  contextWiring : InfusionRate.ContextWiring pcaFunction context
  /-- the pump:  the rate at its `rate` is the one Rate_Controller sends, and its contract (not in
  BLESS):  it infuses at that rate -/
  pump : InfusionRate.Pump pca pcaFunction
  /-- the features `Operation_Thread_Group.i`'s connections from Prescription_Checker and
  Rate_Controller read are theirs -/
  pcWiring : Values.PCWiring pc operationThreadGroup
  rcWiring : Values.RCWiring pca operationThreadGroup
  /-- so are those `pom` and `dlh_value` read Max_Drug_Per_Hour_Watcher's, and `pom` is an event connection from
  it to Rate_Controller -/
  mdwWiring : Values.MDWWiring mdw operationThreadGroup
  maxPath : EventConnectionSemantics mdw.at_max_drug_per_hour pca.at_max_drug_per_hour
  /-- the ghosts `PCA_Alarm_Process.i`'s connections from Flow_Rate_Checker read are its own, and
  they are event connections from it to Alarm_Thread -/
  frcWiring : FlowCheck.Wiring frc alarmProcess
  basoPath : EventConnectionSemantics frc.basal_overinfusion alarm.basal_overinfusion
  basuPath : EventConnectionSemantics frc.basal_underinfusion alarm.basal_underinfusion
  boloPath : EventConnectionSemantics frc.bolus_overinfusion alarm.bolus_overinfusion
  boluPath : EventConnectionSemantics frc.bolus_underinfusion alarm.bolus_underinfusion
  sboPath : EventConnectionSemantics frc.square_bolus_overinfusion alarm.square_bolus_overinfusion
  sbuPath : EventConnectionSemantics frc.square_bolus_underinfusion alarm.square_bolus_underinfusion
  /-- so is `sqs`, from Alert_Sequence_Watcher -/
  aswWiring : AlertSequence.Wiring asw alarmProcess
  sqsPath : EventConnectionSemantics asw.alert_stop_start alarm.alert_stop_start
  /-- what Boss_Thread tells Rate_Controller, by event connections, and the ghost `bi` reads -/
  bossPaths : PowerOn.Paths boss pca
  bossWiring : PowerOn.Wiring boss operationThreadGroup
  /-- Reservoir_Volume_Tracker's `low_reservoir` and `empty_reservoir`, to Alarm_Thread and to
  Boss_Thread -/
  trackerWiring : ReservoirVolume.Wiring tracker operationThreadGroup pcaFunction
  lowPath : ReservoirVolume.Path tracker.low_reservoir alarm.low_res
  emptyPath : ReservoirVolume.Path tracker.empty_reservoir alarm.empty_res
  lowToBoss : EventConnectionSemantics tracker.low_reservoir boss.low_reservoir
  emptyToBoss : EventConnectionSemantics tracker.empty_reservoir boss.empty_reservoir
  /-- Boss_Thread's `long_pause`, to Alarm_Thread and to Clinician_Reauthenticator -/
  pauseWiring : Inactivity.Wiring boss operationThreadGroup pcaFunction
  pausePath : ReservoirVolume.Path boss.long_pause alarm.long_pause
  pauseToReauth : EventConnectionSemantics boss.long_pause reauth.long_pause

/-- What it is for the Open PCA Pump to be correct. -/
structure Correct (M : Model) : Prop where
  /-- `Rate_Controller`:  every run starting in `powerOn` with its assertion true -/
  pca : ∀ {n} (r : Run (PCA.machine M.pca) n),
    (0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion M.pca .powerOn (birth (r.perf 0))) →
      PO.Correct (PCA.machine M.pca) r
  /-- `Patient_Bolus_Checker`:  every run starting in `powerOn` with its assertion true -/
  pbc : ∀ {n} (r : Run (PBC.machine M.pbc) n),
    (0 < n → r.state 0 = PBC.State.powerOn ∧ PBC.assertion M.pbc .powerOn (birth (r.perf 0))) →
      PO.Correct (PBC.machine M.pbc) r
  /-- `Prescription_Checker`:  every run starting in `powerOn` with its assertion true -/
  pc : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
      PO.Correct (PC.machine M.pc) r
  /-- `Alarm_Thread`:  every run starting in `powerOn` with its assertion true -/
  alarm : ∀ {n} (r : Run (AT.machine M.alarm) n),
    (0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion M.alarm .powerOn (birth (r.perf 0))) →
      PO.Correct (AT.machine M.alarm) r
  /-- `Drug_Library_Thread`:  every run starting in `powerOn` with its assertion true -/
  dl : ∀ {n} (r : Run (DL.machine M.dl) n),
    (0 < n → r.state 0 = DL.State.powerOn ∧ DL.assertion M.dl .powerOn (birth (r.perf 0))) →
      PO.Correct (DL.machine M.dl) r
  /-- `Event_Logger_Thread`:  every run starting in `powerOn` with its assertion true -/
  el : ∀ {n} (r : Run (EL.machine M.el) n),
    (0 < n → r.state 0 = EL.State.powerOn ∧ EL.assertion M.el .powerOn (birth (r.perf 0))) →
      PO.Correct (EL.machine M.el) r
  /-- `Failure_LED`:  every run starting in `powerOn` with its assertion true -/
  fl : ∀ {n} (r : Run (FL.machine M.fl) n),
    (0 < n → r.state 0 = FL.State.powerOn ∧ FL.assertion M.fl .powerOn (birth (r.perf 0))) →
      PO.Correct (FL.machine M.fl) r
  /-- `Power_Control`:  every run starting in `powerOn` with its assertion true -/
  pwc : ∀ {n} (r : Run (PWC.machine M.pwc) n),
    (0 < n → r.state 0 = PWC.State.powerOn ∧ PWC.assertion M.pwc .powerOn (birth (r.perf 0))) →
      PO.Correct (PWC.machine M.pwc) r
  /-- `Max_Drug_Per_Hour_Watcher`:  every run starting in `powerOn` with its assertion true -/
  mdw : ∀ {n} (r : Run (MDW.machine M.mdw) n),
    (0 < n → r.state 0 = MDW.State.powerOn ∧ MDW.assertion M.mdw .powerOn (birth (r.perf 0))) →
      PO.Correct (MDW.machine M.mdw) r
  /-- `Flow_Rate_Checker`:  every run starting in `powerOn` with its assertion true -/
  frc : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
      PO.Correct (FRC.machine M.frc) r
  /-- `Alarm_Signal_Thread`:  every run starting in `powerOn` with its assertion true -/
  asg : ∀ {n} (r : Run (ASG.machine M.asg) n),
    (0 < n → r.state 0 = ASG.State.powerOn ∧ ASG.assertion M.asg .powerOn (birth (r.perf 0))) →
      PO.Correct (ASG.machine M.asg) r
  /-- `Alert_Sequence_Watcher`:  every run starting in `powerOn` with its assertion true -/
  asw : ∀ {n} (r : Run (ASW.machine M.asw) n),
    (0 < n → r.state 0 = ASW.State.powerOn ∧ ASW.assertion M.asw .powerOn (birth (r.perf 0))) →
      PO.Correct (ASW.machine M.asw) r
  /-- `Clinician_Bolus_Authorizer`:  every run starting in `powerOn` with its assertion true -/
  cba : ∀ {n} (r : Run (CBA.machine M.cba) n),
    (0 < n → r.state 0 = CBA.State.powerOn ∧ CBA.assertion M.cba .powerOn (birth (r.perf 0))) →
      PO.Correct (CBA.machine M.cba) r
  /-- `Boss_Thread`:  every run starting at the power switch with its assertion true -/
  boss : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
      PO.Correct (BT.machine M.boss) r
  /-- `Reservoir_Volume_Tracker`:  every run starting in `powerOn` with its assertion true -/
  tracker : ∀ {n} (r : Run (RVT.machine M.tracker) n),
    (0 < n → r.state 0 = RVT.State.powerOn ∧ RVT.assertion M.tracker .powerOn (birth (r.perf 0))) →
      PO.Correct (RVT.machine M.tracker) r
  /-- `Clinician_Reauthenticator`:  every run starting in `powerOn` with its assertion true -/
  reauth : ∀ {n} (r : Run (CRA.machine M.reauth) n),
    (0 < n → r.state 0 = CRA.State.powerOn ∧ CRA.assertion M.reauth .powerOn (birth (r.perf 0))) →
      PO.Correct (CRA.machine M.reauth) r
  /-- found inactive before infusion begins, the clinician must be authenticated again:  until then
  Boss_Thread does nothing else -/
  authenticatedAgain : ∀ {n} (r : Run (BT.machine M.boss) n) {i}, i < n →
    Inactivity.Locked (r.state i) → ¬ Inactivity.Locked (r.state (i + 1)) →
      PowerOn.Hears M.boss M.boss.authentication_pass (birth (r.perf i))
  /-- and Alarm_Thread and Clinician_Reauthenticator hear of it -/
  pauseReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → Inactivity.Pauses (r.step i) →
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target M.pcaFunction .o_s_36 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.long_pause u) ∧
      (SYS.Operation_Thread_Group_i.target M.operationThreadGroup .relp () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.reauth.long_pause u)
  /-- a low reservoir, by its reckoning, reaches Alarm_Thread, and Boss_Thread -/
  lowReservoirReaches : ∀ {n} (r : Run (RVT.machine M.tracker) n),
    (0 < n → r.state 0 = RVT.State.powerOn ∧ RVT.assertion M.tracker .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = RVT.Trans.is_low →
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target M.pcaFunction .o_s_38 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.low_res u) ∧
      (SYS.Operation_Thread_Group_i.target M.operationThreadGroup .blr () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.boss.low_reservoir u)
  /-- and so does an empty one -/
  emptyReservoirReaches : ∀ {n} (r : Run (RVT.machine M.tracker) n),
    (0 < n → r.state 0 = RVT.State.powerOn ∧ RVT.assertion M.tracker .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = RVT.Trans.is_empty ∨ r.step i = RVT.Trans.low_is_empty) →
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target M.pcaFunction .o_s_40 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.empty_res u) ∧
      (SYS.Operation_Thread_Group_i.target M.operationThreadGroup .ber () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.boss.empty_reservoir u)
  /-- Boss_Thread infuses only by way of every step of UC1, each with what it waits for -/
  onlyWay : ∀ {n} (r : Run (BT.machine M.boss) n), r.state 0 = BT.State.UC1_1_press_power_switch →
    ∀ {i}, i ≤ n → r.state i = BT.State.UC1_15_continue_basal →
    ∃ f : ℕ → ℕ, (∀ k < 16, f k < i ∧ PowerOn.Does k (r.step (f k)) ∧
        PowerOn.needs M.boss (birth (r.perf (f k))) (r.step (f k))) ∧
      ∀ j k, j < k → k < 16 → f j < f k
  /-- told to infuse, for a prescription found okay and on the start button, `RxOKAY` true, it reaches
  Rate_Controller -/
  beginInfusionReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = BT.Trans.UC1_9c ∨
      r.step i = BT.Trans.UC1_15 ∨
      r.step i = BT.Trans.UC7 ∨
      r.step i = BT.Trans.UC5 ∨
      r.step i = BT.Trans.EC24_check_okay) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .bi () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.begin_infusion u
  /-- the stop button, while infusing, reaches Rate_Controller -/
  haltInfusionReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = BT.Trans.UC1_16 →
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.halt_infusion u
  /-- the start button, to prime, reaches Rate_Controller -/
  beginPrimingReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = BT.Trans.UC1_12 →
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.begin_priming u
  /-- the end of priming, on the stop button or a failure, reaches Rate_Controller -/
  endPrimingReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = BT.Trans.UC1_13 ∨
      r.step i = BT.Trans.EC6) →
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.end_priming u
  /-- the flush button reaches Rate_Controller -/
  beginFlushingReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = BT.Trans.UC8_4 →
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.begin_flushing u
  /-- the stop button, while flushing, reaches Rate_Controller -/
  endFlushingReaches : ∀ {n} (r : Run (BT.machine M.boss) n),
    (0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
      BT.assertion M.boss .UC1_1_press_power_switch (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = BT.Trans.UC8_5 →
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.end_flushing u
  /-- `Generic_Medical_Function.i` -/
  genericMedicalFunction : (SYS.Generic_Medical_Function_i.composite M.genericMedicalFunction).Correct
  /-- `Safety.i` -/
  safety : (SYS.Safety_i.composite M.safety).Correct
  /-- `Open_PCA_Context.i` -/
  context : (SYS.Open_PCA_Context_i.composite M.context).Correct
  /-- `PCA_Function.i` -/
  pcaFunction : (SYS.PCA_Function_i.composite M.pcaFunction).Correct
  /-- `Operation_Process.i` -/
  operationProcess : (SYS.Operation_Process_i.composite M.operationProcess).Correct
  /-- `Operation_Thread_Group.i` -/
  operationThreadGroup : (SYS.Operation_Thread_Group_i.composite M.operationThreadGroup).Correct
  /-- `Power.i` -/
  power : (SYS.Power_i.composite M.power).Correct
  /-- `iPCA_Safety.i` -/
  ipcaSafety : (SYS.iPCA_Safety_i.composite M.ipcaSafety).Correct
  /-- `PCA_Alarm_Process.i` -/
  alarmProcess : (SYS.PCA_Alarm_Process_i.composite M.alarmProcess).Correct
  /-- the third alert-stop-start sequence, when Alert_Sequence_Watcher finds it, reaches Alarm_Thread -/
  sequenceReaches : ∀ {n} (r : Run (ASW.machine M.asw) n),
    (0 < n → r.state 0 = ASW.State.powerOn ∧ ASW.assertion M.asw .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = ASW.Trans.third ∨ r.step i = ASW.Trans.third_alerted) →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .sqs () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.alert_stop_start u
  /-- a STOP_PUMP condition Alarm_Thread finds reaches the pump's `halt` -/
  alarmThreadHalts : ∀ {n} (r : Run (AT.machine M.alarm) n),
    (0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion M.alarm .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i ∈ StopPump.stopping →
    ∃ snd : Occurrence, SYS.PCA_Function_i.target M.pcaFunction .ha_1 () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.stopPath.toPump.pump u
  /-- and Rate_Controller and Boss_Thread -/
  alarmThreadTells : ∀ {n} (r : Run (AT.machine M.alarm) n),
    (0 < n → r.state 0 = AT.State.powerOn ∧ AT.assertion M.alarm .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i ∈ StopPump.stopping →
    ∃ snd : Occurrence,
      (∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.stop_pumping_completely u) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.boss.stop_pumping_completely u
  /-- the hourly limit, when Max_Drug_Per_Hour_Watcher finds it reached, reaches Rate_Controller -/
  maxDrugReaches : ∀ {n} (r : Run (MDW.machine M.mdw) n),
    (0 < n → r.state 0 = MDW.State.powerOn ∧ MDW.assertion M.mdw .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = MDW.Trans.at_max →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .pom () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.pca.at_max_drug_per_hour u
  /-- the infusion rate Rate_Controller sets reaches the pump and, on its contract, the patient -/
  rateReachesPatient : ∀ {n} (r : Run (PCA.machine M.pca) n),
    (0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion M.pca .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PCA.Trans.rxpri ∨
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
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) →
    ∃ snd : Occurrence,
      SYS.PCA_Function_i.target M.pcaFunction .o_sa_1_value
          (realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (birth snd))) (birth snd) ∧
        SYS.Open_PCA_Context_i.target M.context .infusion_set_1_value
          (realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (birth snd))) (birth snd)
  /-- PC's value sent across `pbr_value` reaches its receiver -/
  pbrValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .pbr_value (realOf (GetIn M.pc.patient_bolus_rate M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `sbr_value` reaches its receiver -/
  sbrValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .sbr_value (realOf (GetIn M.pc.square_bolus_rate M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `bar_value` reaches its receiver -/
  barValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .bar_value (realOf (GetIn M.pc.basal_rate M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `vtb_value` reaches its receiver -/
  vtbValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .vtb_value (realOf (GetIn M.pc.vtbi M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `mdh_value` reaches its receiver -/
  mdhValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .mdh_value (realOf (GetIn M.pc.max_drug_per_hour M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PCA's value sent across `ifl_value` reaches its receiver -/
  iflValue : ∀ {n} (r : Run (PCA.machine M.pca) n),
    (0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion M.pca .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PCA.Trans.rxpri ∨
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
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .ifl_value (realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (birth snd))) (birth snd)
  /-- PC's value sent across `mtbb_value` reaches its receiver -/
  mtbbValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .mtbb_value (realOf (GetIn M.pc.minimum_time_between_bolus M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `pvt_value` reaches its receiver -/
  pvtValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .pvt_value (realOf (GetIn M.pc.vtbi M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- PC's value sent across `pmd_value` reaches its receiver -/
  pmdValue : ∀ {n} (r : Run (PC.machine M.pc) n),
    (0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion M.pc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) →
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target M.operationThreadGroup .pmd_value (realOf (GetIn M.pc.max_drug_per_hour M.pc.itm M.pc.value (birth snd))) (birth snd)
  /-- the drug infused in the last hour, as Max_Drug_Per_Hour_Watcher totals it at each sample,
  reaches Patient_Bolus_Checker across `dlh_value` -/
  dlhValue : ∀ {n} (r : Run (MDW.machine M.mdw) n),
    (0 < n → r.state 0 = MDW.State.powerOn ∧ MDW.assertion M.mdw .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = MDW.Trans.fill ∨ r.step i = MDW.Trans.slide) →
    ∃ snd : Occurrence, MDW.«drug_in_last_hour/V» M.mdw (birth snd) ∧
      SYS.Operation_Thread_Group_i.target M.operationThreadGroup .dlh_value
        (realOf (GetIn M.mdw.drug_in_last_hour M.mdw.itm M.mdw.value (birth snd))) (birth snd)
  /-- a request Patient_Bolus_Checker passes on fits the hourly limit:  the drug infused in the last
  hour and the bolus together do not pass it -/
  bolusFits : ∀ {n} (r : Run (PBC.machine M.pbc) n),
    (0 < n → r.state 0 = PBC.State.powerOn ∧ PBC.assertion M.pbc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = PBC.Trans.nottoosoon →
    ∃ snd : Occurrence, Occurs M.pbc.patient_request_not_too_soon (effectiveEnd snd) ∧
      realOf (Get M.pbc.iPCA_Assertions M.pbc.DRUG_IN_LAST_HOUR (birth snd)) +
          realOf (Get M.pbc.iPCA_Assertions M.pbc.PRESCRIBED_VTBI (birth snd)) ≤
        realOf (Get M.pbc.iPCA_Assertions M.pbc.MAX_DRUG_PER_HOUR (birth snd))
  /-- the infusion rate Rate_Controller sets reaches the safety subsystem, for Flow_Rate_Checker -/
  rateChecked : ∀ {n} (r : Run (PCA.machine M.pca) n),
    (0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion M.pca .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PCA.Trans.rxpri ∨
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
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) →
    ∃ snd : Occurrence, SYS.PCA_Function_i.target M.pcaFunction .o_s_1_value
      (realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (birth snd))) (birth snd)
  /-- the pumping mode Rate_Controller sets reaches the safety subsystem, for Flow_Rate_Checker -/
  modeChecked : ∀ {n} (r : Run (PCA.machine M.pca) n),
    (0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion M.pca .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → (r.step i = PCA.Trans.rxpri ∨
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
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) →
    ∃ snd : Occurrence, SYS.PCA_Function_i.target M.pcaFunction .o_s_17_value
      (GetIn M.pca.Pumping_Mode M.pca.itm M.pca.value (birth snd)) (birth snd)
  /-- a basal over-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  basoReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.basal_over →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .baso () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.basal_overinfusion u
  /-- a basal under-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  basuReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.basal_under →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .basu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.basal_underinfusion u
  /-- a patient's bolus over-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  boloReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.bolus_over →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .bolo () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.bolus_overinfusion u
  /-- a patient's bolus under-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  boluReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.bolus_under →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .bolu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.bolus_underinfusion u
  /-- a clinician's bolus over-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  sboReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.square_bolus_over →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .sbo () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.square_bolus_overinfusion u
  /-- a clinician's bolus under-infusion Flow_Rate_Checker finds reaches Alarm_Thread -/
  sbuReaches : ∀ {n} (r : Run (FRC.machine M.frc) n),
    (0 < n → r.state 0 = FRC.State.powerOn ∧ FRC.assertion M.frc .powerOn (birth (r.perf 0))) →
    ∀ {i}, i < n → r.step i = FRC.Trans.square_bolus_under →
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target M.alarmProcess .sbu () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives M.alarm.square_bolus_underinfusion u
  /-- a failure the Error_Detector finds (on its contract) reaches the pump's `halt` -/
  errorDetectorHalts : ∀ {t}, Occurs M.errorDetect t →
    SYS.PCA_Function_i.source M.pcaFunction .ha_2 () t →
    SYS.PCA_Function_i.target M.pcaFunction .ha_2 () t ∧
      ∃ u : Time, t ≤ u ∧ Arrives M.stopPath.toPump.pump u

/-- **The Open PCA Pump is correct** (as its model's behavior goes:  see above for what it relies
on).  Its threads with behavior are correct, Boss_Thread infuses only by way of UC1, its components with subcomponents are correct, the rate
it sets reaches the patient, and a STOP_PUMP condition reaches the pump's `halt`, with what the pump assumes of it true when it is
sent. -/
theorem OpenPCA_correct (M : Model) : Correct M where
  pca r hinit := PCA.PCA_correct M.pca r hinit
  pbc r hinit := PBC.PBC_correct M.pbc r hinit
  pc r hinit := PC.PC_correct M.pc r hinit
  alarm r hinit := AT.AT_correct M.alarm r hinit
  dl r hinit := DL.DL_correct M.dl r hinit
  el r hinit := EL.EL_correct M.el r hinit
  fl r hinit := FL.FL_correct M.fl r hinit
  pwc r hinit := PWC.PWC_correct M.pwc r hinit
  mdw r hinit := MDW.MDW_correct M.mdw r hinit
  tracker r hinit := RVT.RVT_correct M.tracker r hinit
  reauth r hinit := CRA.CRA_correct M.reauth r hinit
  authenticatedAgain r _ hi h h' := Inactivity.out_only_by_pass r hi h h'
  pauseReaches _ hinit _ hi h :=
    Inactivity.pause_reaches M.pauseWiring M.pausePath M.pauseToReauth hinit hi h
  lowReservoirReaches _ hinit _ hi h :=
    ReservoirVolume.low_reaches M.trackerWiring M.lowPath M.lowToBoss hinit hi h
  emptyReservoirReaches _ hinit _ hi h :=
    ReservoirVolume.empty_reaches M.trackerWiring M.emptyPath M.emptyToBoss hinit hi h
  frc r hinit := FRC.FRC_correct M.frc r hinit
  asg r hinit := ASG.ASG_correct M.asg r hinit
  asw r hinit := ASW.ASW_correct M.asw r hinit
  cba r hinit := CBA.CBA_correct M.cba r hinit
  boss r hinit := BT.BT_correct M.boss r hinit
  onlyWay r h0 _ hi h := PowerOn.only_way r h0 hi h
  beginInfusionReaches r hinit _ hi h :=
    PowerOn.begin_infusion_reaches M.bossPaths M.bossWiring hinit hi h
  haltInfusionReaches r hinit _ hi h := PowerOn.halt_infusion_reaches M.bossPaths hinit hi h
  beginPrimingReaches r hinit _ hi h := PowerOn.begin_priming_reaches M.bossPaths hinit hi h
  endPrimingReaches r hinit _ hi h := PowerOn.end_priming_reaches M.bossPaths hinit hi h
  beginFlushingReaches r hinit _ hi h := PowerOn.begin_flushing_reaches M.bossPaths hinit hi h
  endFlushingReaches r hinit _ hi h := PowerOn.end_flushing_reaches M.bossPaths hinit hi h
  sequenceReaches r hinit _ hi hτ := AlertSequence.third_reaches M.aswWiring M.sqsPath r hinit hi hτ
  genericMedicalFunction := SYS.Generic_Medical_Function_i.Generic_Medical_Function_i_correct M.genericMedicalFunction
  safety := SYS.Safety_i.Safety_i_correct M.safety
  context := SYS.Open_PCA_Context_i.Open_PCA_Context_i_correct M.context
  pcaFunction := SYS.PCA_Function_i.PCA_Function_i_correct M.pcaFunction
  operationProcess := SYS.Operation_Process_i.Operation_Process_i_correct M.operationProcess
  operationThreadGroup := SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct M.operationThreadGroup
  power := SYS.Power_i.Power_i_correct M.power
  ipcaSafety := SYS.iPCA_Safety_i.iPCA_Safety_i_correct M.ipcaSafety
  alarmProcess := SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct M.alarmProcess
  alarmThreadHalts r hinit _ hi h := StopPump.alarm_thread_halts M.stopWiring M.stopPath r hinit hi h
  alarmThreadTells r hinit _ hi h := StopPump.alarm_thread_tells_operation M.stopToOperation r hinit hi h
  maxDrugReaches r hinit _ hi h := Values.pom_reaches M.mdwWiring M.maxPath r hinit hi h
  rateReachesPatient r hinit _ hi h :=
    InfusionRate.rate_reaches_patient M.rateWiring M.contextWiring M.pump r hinit hi h
  pbrValue r hinit _ hi h := Values.pbr_value_reaches M.pcWiring r hinit hi h
  sbrValue r hinit _ hi h := Values.sbr_value_reaches M.pcWiring r hinit hi h
  barValue r hinit _ hi h := Values.bar_value_reaches M.pcWiring r hinit hi h
  vtbValue r hinit _ hi h := Values.vtb_value_reaches M.pcWiring r hinit hi h
  mdhValue r hinit _ hi h := Values.mdh_value_reaches M.pcWiring r hinit hi h
  iflValue r hinit _ hi h := Values.ifl_value_reaches M.rcWiring r hinit hi h
  mtbbValue r hinit _ hi h := Values.mtbb_value_reaches M.pcWiring r hinit hi h
  pvtValue r hinit _ hi h := Values.pvt_value_reaches M.pcWiring r hinit hi h
  pmdValue r hinit _ hi h := Values.pmd_value_reaches M.pcWiring r hinit hi h
  dlhValue r hinit _ hi h := Values.dlh_value_reaches M.mdwWiring r hinit hi h
  bolusFits r hinit _ hi h := by
    obtain ⟨snd, ho, hM⟩ := PBC.«sends:nottoosoon.2» M.pbc r hinit hi h
    exact ⟨snd, ho, not_lt.mp hM.2⟩
  rateChecked r hinit _ hi h := FlowCheck.rate_reaches_check M.rateWiring r hinit hi h
  modeChecked r hinit _ hi h := FlowCheck.mode_reaches_check M.rateWiring r hinit hi h
  basoReaches r hinit _ hi h := FlowCheck.basal_over_reaches M.frcWiring M.basoPath r hinit hi h
  basuReaches r hinit _ hi h := FlowCheck.basal_under_reaches M.frcWiring M.basuPath r hinit hi h
  boloReaches r hinit _ hi h := FlowCheck.bolus_over_reaches M.frcWiring M.boloPath r hinit hi h
  boluReaches r hinit _ hi h := FlowCheck.bolus_under_reaches M.frcWiring M.boluPath r hinit hi h
  sboReaches r hinit _ hi h := FlowCheck.square_bolus_over_reaches M.frcWiring M.sboPath r hinit hi h
  sbuReaches r hinit _ hi h := FlowCheck.square_bolus_under_reaches M.frcWiring M.sbuPath r hinit hi h
  errorDetectorHalts hev hG := StopPump.error_detector_halts M.errorStop M.stopPath.toPump hev hG

end WholeSystem
