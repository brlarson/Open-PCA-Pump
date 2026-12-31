//iPCA_Error_Model.sysml
//What can fail in the pump, and what comes of it (2026-12-29)
package iPCA_Error_Model {
  doc
  /*
   * The pump's error model:  what can fail or be done wrong (Failure), what follows (Consequence),
   * and the harm to the patient it can end in (Hazard), joined by causations.  AADL++ has no error
   * model annex, so the AADL model's 61 EMV2 annexes were left out when it became SysML.  This
   * takes their place.  It is written with the standard library's causations (CausationConnections), and
   * Hazards/analyze.py derives from it the functional hazard assessment, the failure modes and
   * effects analysis and the fault trees, in Hazards/README.md.
   *
   * It is not a translation of the annexes.  They passed error types from port to port, much of it
   * through names of the AADL model of 2020.  This states each failure once, at the component that
   * fails, and follows it through the design as it is now, with Flow_Rate_Checker,
   * Clinician_Bolus_Authorizer and one listening state in Alarm_Thread.  Its failures are the
   * annexes' error sources, except those whose doc says "Not in EMV2".
   *
   * How to read it:
   *   - Alone:  the cause suffices.  Several causes of one effect are alternatives (an OR gate).
   *   - Together:  both causes are needed (an AND gate).
   *   - A thing that goes wrong is taken to be the worst it could be, so "can cause", not "does".
   *     A failure found by the error detector halts the pump, and still counts as a cause of
   *     under-infusion.
   *
   * What it does not say:
   *   - How likely anything is.  A failure has the rate iPCA_Properties gives it, but those were
   *     chosen arbitrarily and give no unit of time, so nothing is computed from them.
   *   - That the list is complete, or that it is right.  It has not been reviewed by a clinician or
   *     a risk manager.  Not covered:  a malicious network, electrical shock, contamination,
   *     allergy, electromagnetic interference and mechanical injury.
   *   - That a proved thread has no defects of its own.  Its program is taken to be right, as
   *     Lean/ proves of the model;  a thread fails here by stopping.
   */
  private import ScalarValues::*;
  private import CausationConnections::*;

  // ---------------------------------------------------------------------------------------------
  // vocabulary

  enum def Response {
    doc /* what the pump does about a failure it finds */
    enum Stops { doc /* halts the mechanical pump, and sounds an alarm */ }
    enum Slows { doc /* infuses at the KVO rate, with an alarm or warning */ }
    enum Warns { doc /* an alarm or warning;  the rate goes on */ }
    enum Refuses { doc /* does not do what was asked */ }
  }

  abstract occurrence def Error_Event { doc /* something wrong */ }

  occurrence def Failure :> Error_Event {
    doc /* a component fails, or a person errs:  where a chain of causes begins */
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    ref component [1..*] {
      doc /* what fails, or, for a person's error, where it reaches the pump */ }
    attribute rate : Real [0..1] {
      doc /* iPCA_Properties' rate, if it has one:  arbitrary, and used for nothing yet */ }
    ref found_at [0..*] {
      doc /* the ports at which the design is told of it, in the order it is likely told;  none if
           * nothing in the pump finds it */ }
    attribute response : Response [0..1] {
      doc /* the most the pump does then, whether or not it helps */ }
    attribute proof : String [0..*] ordered nonunique {
      doc /* the Lean theorems that it does, once told */ }
  }

  occurrence def Human_Error :> Failure { doc /* a person's error, or misuse */ }

  occurrence def Consequence :> Error_Event { doc /* what failures lead to, within the pump */ }

  enum def Severity {
    doc /* of harm:  those the AADL model's ISO 14971 properties used, but for Unassigned */
    enum Low;
    enum Catastrophic;
    enum Unassigned { doc /* no one has said:  for a clinician and a risk manager to assign */ }
  }

  occurrence def Hazard :> Error_Event {
    doc /* what can harm the patient */
    attribute function : String { doc /* the function that fails */ }
    attribute condition : String { doc /* how it fails */ }
    attribute harm : String;
    attribute severity : Severity;
  }

  connection def Alone :> Causation {
    doc /* cause can bring about effect without another */
    end occurrence cause : Error_Event :>> theCause;
    end occurrence effect : Error_Event :>> theEffect;
  }

  connection def Together :> Multicausation {
    doc /* one and other can bring about effect together, and neither can without the other */
    end occurrence one : Error_Event :> causes;
    end occurrence other : Error_Event :> causes;
    end occurrence effect : Error_Event :> effects;
  }

  // ---------------------------------------------------------------------------------------------
  // the pump's errors

  occurrence def Pump_Errors {
    doc /* what can go wrong with one pump:  its failures, what follows from them, and the harm they can
      * end in, each of which may happen, any number of times or never.  An occurrence def, not usages of
      * the package (2026-12-30), so that they are all one pump's, and a causation joins what goes wrong
      * with the same pump */

    ref part pump : iPCA_Medical_Device::'PCA_Pump_System.i' { doc /* whose errors these are */ }

    // -- hazards.  Harm and severity are the AADL model's (HazardousSituations.aadl, Harms.aadl) for
    // the first three

    occurrence overdose : Hazard {
      doc /* The patient gets more drug than is safe */
      attribute :>> function = "Infuse the drug at the rate in force";
      attribute :>> condition = "Too much drug, or too fast";
      attribute :>> harm = "Patient overdosed: respiratory depression";
      attribute :>> severity = Severity::Catastrophic;
    }
    occurrence under_infusion : Hazard {
      doc /* The patient gets less drug than was prescribed, or none */
      attribute :>> function = "Infuse the drug at the rate in force";
      attribute :>> condition = "Too little drug, or none";
      attribute :>> harm = "Patient in pain";
      attribute :>> severity = Severity::Low;
    }
    occurrence wrong_drug : Hazard {
      doc /* The patient gets a drug or concentration other than the one prescribed */
      attribute :>> function = "Infuse the drug prescribed";
      attribute :>> condition = "Another drug or concentration";
      attribute :>> harm = "Patient in critical condition";
      attribute :>> severity = Severity::Catastrophic;
    }
    occurrence air_infused : Hazard {
      doc /* Air reaches the patient's vein.  EMV2 had the error type (DrugBubble), but the ISO
        * 14971
           * properties have no hazardous situation for it */
      attribute :>> function = "Infuse only drug";
      attribute :>> condition = "Air in the line reaches the patient";
      attribute :>> harm = "Air embolism";
      attribute :>> severity = Severity::Unassigned;
    }
    occurrence unnoticed_under_infusion : Hazard {
      doc /* The patient gets too little drug, or none, and no alarm or warning is heard.  A
        * message on
           * the screen, or a light, is taken to go unnoticed */
      attribute :>> function = "Tell the clinician of a fault";
      attribute :>> condition = "Too little drug, or none, and no alarm or warning heard";
      attribute :>> harm = "Patient in pain until someone looks";
      attribute :>> severity = Severity::Unassigned;
    }

    // -- the mechanical pump

    occurrence pump_runs_fast : Failure {
      doc /* The mechanical pump delivers more than the rate it is given, by more than its
        * tolerance:
           * out of calibration.  A lower rate still lowers the flow, and halt still stops it */
      ref :>> component = pump.board.pump;
      attribute :>> rate = props.PumpFailureRate;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.basal_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.bolus_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.square_bolus_overinfusion);
      attribute :>> response = Response::Slows;
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.basal_over_reaches",
        "FlowCheck.bolus_over_reaches", "FlowCheck.square_bolus_over_reaches",
        "HazardsAnswered.slows_within");
    }
    occurrence pump_runs_slow : Failure {
      doc /* The mechanical pump delivers less than the rate it is given:  out of calibration, or
        * worn */
      ref :>> component = pump.board.pump;
      attribute :>> rate = props.PumpFailureRate;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.basal_underinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.bolus_underinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.square_bolus_underinfusion);
      attribute :>> response = Response::Warns;
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.basal_under_reaches",
        "FlowCheck.bolus_under_reaches", "FlowCheck.square_bolus_under_reaches",
        "HazardsAnswered.every_hazard_answered");
    }
    occurrence pump_stops : Failure {
      doc /* The mechanical pump stops by itself.  Not in EMV2, but for the error type
        * DrugStopped */
      ref :>> component = pump.board.pump;
      attribute :>> rate = props.PumpFailureRate;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.basal_underinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.bolus_underinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.square_bolus_underinfusion);
      attribute :>> response = Response::Warns;
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.basal_under_reaches",
        "FlowCheck.bolus_under_reaches", "FlowCheck.square_bolus_under_reaches",
        "HazardsAnswered.every_hazard_answered");
    }
    occurrence pump_does_not_obey : Failure {
      doc /* The mechanical pump goes on when given a lower rate or told to halt:  its driver or
        * motor
           * control is stuck.  Flow_Rate_Checker finds the flow over the rate, but all the pump
           * can do is ask the same mechanical pump to slow or stop.  At the KVO rate, stopped,
           * priming or flushing it checks no flow, so finds nothing.  Not in EMV2 */
      ref :>> component = pump.board.pump;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.basal_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.bolus_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.square_bolus_overinfusion);
      attribute :>> response = Response::Slows;
      attribute :>> proof = ("FRC.FRC_correct", "HazardsAnswered.every_hazard_answered");
    }
    occurrence free_flow : Failure {
      doc /* Drug runs through the mechanical pump by gravity or pressure, whatever the motor does.
        *  Some
           * mechanisms can't let it, which a mechanical analysis would show (PCAAssurance's Claim
           * 2.2.A.3);  none has been done, and the model doesn't say what the mechanism is.
           * Flow_Rate_Checker reports it at once when it is over twice the rate, but halting the
           * motor does not stop it, and the model has no valve.  At the KVO rate, stopped, priming
           * or flushing it checks no flow, so finds nothing.  Not in EMV2 */
      ref :>> component = pump.board.pump;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.basal_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.bolus_overinfusion,
        pump.func.safety_subsystem.alarm_process.alarm_thr.square_bolus_overinfusion);
      attribute :>> response = Response::Slows;
      attribute :>> proof = ("FRC.FRC_correct", "HazardsAnswered.every_hazard_answered");
    }
    occurrence pump_draws_air : Failure {
      doc /* The mechanical pump, or a loose fitting before it, lets air into the line */
      ref :>> component = pump.board.pump;
      attribute :>> rate = props.PumpEmbolismRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.bubble;
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }
    occurrence pump_overheats : Failure {
      doc /* The mechanical pump gets too hot */
      ref :>> component = pump.board.pump;
      attribute :>> rate = props.PumpFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.pump_hpt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }

    // -- the drug's path

    occurrence drug_runs_out : Failure {
      doc /* The reservoir empties during an infusion.  Not a fault, but it begins one.
           * Reservoir_Volume_Tracker calculates what is left.  Not in EMV2 */
      ref :>> component = pump.board.drug_reservoir;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.low_res,
        pump.func.safety_subsystem.alarm_process.alarm_thr.empty_res);
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("RVT.RVT_correct", "ReservoirVolume.low_reaches",
        "ReservoirVolume.empty_reaches", "StopPump.alarm_thread_halts",
        "HazardsAnswered.stops_within", "HazardsAnswered.slows_within");
    }
    occurrence blocked_before_pump : Failure {
      doc /* The drug's path from the reservoir to the mechanical pump is blocked */
      ref :>> component = pump.board.drug_reservoir;
      attribute :>> rate = props.ReservoirOcclusionRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.upstream_occlusion;
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }
    occurrence blocked_after_pump : Failure {
      doc /* The line to the patient is kinked or clogged */
      ref :>> component = pump.board.tube_connector;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.downstream_occlusion;
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }
    occurrence line_comes_off : Failure {
      doc /* The line parts from the pump or the patient, and the drug runs out elsewhere.  The flow
           * the downstream monitor measures is as it should be.  Not in EMV2 */
      ref :>> component = pump.board.tube_connector;
    }

    // -- sensors

    occurrence downstream_monitor_blind : Failure {
      doc /* The downstream monitor goes on reporting the flow asked for, and no bubble or
        * occlusion,
           * whatever passes.  Nothing compares it with the upstream monitor, whose flow rate
           * Flow_Rate_Checker does not read */
      ref :>> component = pump.board.downstream_monitor;
      attribute :>> rate = props.DownstreamMonitorFailureRate;
    }
    occurrence downstream_monitor_false : Failure {
      doc /* The downstream monitor reports a bubble or an occlusion there is not */
      ref :>> component = pump.board.downstream_monitor;
      attribute :>> rate = props.FalsePositiveRate;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.bubble,
        pump.func.safety_subsystem.alarm_process.alarm_thr.downstream_occlusion);
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }
    occurrence upstream_monitor_blind : Failure {
      doc /* The upstream monitor does not report an occlusion, or reports less flow than there is,
        * by
           * which Reservoir_Volume_Tracker has more drug left than there is */
      ref :>> component = pump.board.upstream_monitor;
      attribute :>> rate = props.UpstreamMonitorFailureRate;
    }
    occurrence upstream_monitor_false : Failure {
      doc /* The upstream monitor reports an occlusion there is not */
      ref :>> component = pump.board.upstream_monitor;
      attribute :>> rate = props.FalsePositiveRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.upstream_occlusion;
      attribute :>> response = Response::Stops;
      attribute :>> proof = ("StopPump.alarm_thread_halts", "HazardsAnswered.stops_within");
    }
    occurrence volume_drifts : Failure {
      doc /* The volume calculated drifts from what is left in the reservoir.  No part fails:  the
           * upstream monitor's tolerance, 1 % of the flow, is 0.3 ml after 30 ml.  Too high, the
           * reservoir runs dry unwarned; too low, the pump slows and stops with drug left.  Not in
           * EMV2 (added 2026-12-30, with Reservoir_Volume_Tracker, in place of the reservoir's
           * sensor, which it never had) */
      ref :>> component = pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
    }
    occurrence patient_button_dead : Failure {
      doc /* The patient's button does nothing when pressed.  Nothing in the pump tests it */
      ref :>> component = pump.board.button;
      attribute :>> rate = props.PatientButtonFailureRate;
    }
    occurrence scanner_misreads : Failure {
      doc /* The scanner reads a label as another */
      ref :>> component = pump.func.operation_subsystem.scanner;
      attribute :>> rate = props.BadDataRate;
      ref :>> found_at =
        pump.func.operation_subsystem.operation_process.operation_threads.boss.authentication_fail;
      attribute :>> response = Response::Refuses;
      attribute :>> proof = ("BT.BT_correct", "PowerOn.only_way");
    }
    occurrence scanner_dead : Failure {
      doc /* The scanner reads nothing:  the infusion can't be started.  Dead when a badge is asked
        * for,
           * the clinician is asked after 1 minute to check it (RA(7));  dying later, after 3
           * minutes
           * (EC24) the long pause warning is issued, and then the same */
      ref :>> component = pump.func.operation_subsystem.scanner;
      attribute :>> rate = props.ScannerFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.long_pause;
      attribute :>> response = Response::Warns;
      attribute :>> proof = "Inactivity.pause_reaches";
    }

    // -- the processor, its memory and bus, and what looks for their faults

    occurrence processor_dead : Failure {
      doc /* The processor stops:  every thread stops with it, Alarm_Thread too */
      ref :>> component = pump.board.cpu;
      attribute :>> rate = props.CPUfailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence memory_dead : Failure {
      doc /* RAM fails */
      ref :>> component = pump.board.cpu.ram;
      attribute :>> rate = props.RAMfailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence program_memory_dead : Failure {
      doc /* ROM (flash) fails */
      ref :>> component = pump.board.cpu.rom;
      attribute :>> rate = props.ROMfailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence bus_dead : Failure {
      doc /* The board's main bus fails, and the processor can't reach its memory.  The error
        * detector
           * has no failure of its own for the bus:  it is taken to find the threads stopped */
      ref :>> component = pump.board.main_bus;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence memory_upset : Failure {
      doc /* A particle changes a value in RAM.  R6.4.0(4):  masked, or detected to fail-stop */
      ref :>> component = pump.board.cpu.ram;
      attribute :>> rate = props.RAMseuRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence error_detector_blind : Failure {
      doc /* The error detector finds nothing:  not a stopped thread, nor bad memory, nor a dead
           * processor.  EMV2 gave each kind of fault its own chance of being missed;  here one
           * failure misses all, as they share the one device.  Nothing in the model tests the
           * detector itself */
      ref :>> component = pump.func.safety_subsystem.error_detect;
      attribute :>> rate = props.HWfailureToDetectRate;
    }
    occurrence failure_light_dead : Failure {
      doc /* The failure light, the one sign of a fault the error detector finds, does not light
           * (R6.4.0(7)).  It adds no hazard here only because the light, at worst, is taken to go
           * unnoticed even when lit.  Not in EMV2 */
      ref :>> component = pump.func.safety_subsystem.led;
      attribute :>> rate = props.LEDfailureRate;
    }

    // -- threads:  each stops, by a fault of the machine it runs on

    occurrence rate_controller_stops : Failure {
      doc /* Rate_Controller stops, and the last rate it gave stays in force:  a bolus would not
        * end */
      ref :>> component =
        pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
      attribute :>> rate = props.ThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence hourly_watcher_stops : Failure {
      doc /* Max_Drug_Per_Hour_Watcher stops */
      ref :>> component =
        pump.func.operation_subsystem.operation_process.operation_threads.max_drug_watcher;
      attribute :>> rate = props.ThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence reservoir_tracker_stops : Failure {
      doc /* Reservoir_Volume_Tracker stops.  Not in EMV2:  added 2026-12-30 */
      ref :>> component =
        pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
      attribute :>> rate = props.ThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence alarm_thread_stops : Failure {
      doc /* Alarm_Thread stops */
      ref :>> component = pump.func.safety_subsystem.alarm_process.alarm_thr;
      attribute :>> rate = props.AlarmThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence flow_checker_stops : Failure {
      doc /* Flow_Rate_Checker stops.  Not in EMV2:  it had no behavior then */
      ref :>> component = pump.func.safety_subsystem.alarm_process.flow_rate;
      attribute :>> rate = props.ThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }
    occurrence user_interface_stops : Failure {
      doc /* The user interface's thread stops */
      ref :>> component = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
      attribute :>> rate = props.ThreadFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.error_detect.halt;
      attribute :>> response = Response::Stops;
      attribute :>> proof = "StopPump.error_detector_halts";
    }

    // -- what the clinician sees and hears

    occurrence speaker_dead : Failure {
      doc /* The speaker makes no sound.  UC1.2's audio check finds it at power on, if the
        * clinician does
           * not press stop on hearing nothing (EC17);  nothing finds it later.  An alarm is then
           * only shown */
      ref :>> component = pump.func.gui_subsystem.control_panel.audible;
      attribute :>> rate = props.SpeakerFailureRate;
    }
    occurrence screen_dead : Failure {
      doc /* The touch screen shows nothing and feels nothing:  the clinician can't press stop, but
           * alarms still sound.  By itself no hazard here */
      ref :>> component = pump.func.gui_subsystem.control_panel.display;
      attribute :>> rate = props.TouchScreenFailureRate;
    }

    // -- power

    occurrence supply_dead : Failure {
      doc /* The mains, or the power supply, fails:  the battery takes over for 10 minutes
        * (R6.3.0(1)).
           * Not in EMV2 for the pump's own supply */
      ref :>> component = pump.func.power_subsystem.vcc;
      ref :>> found_at = (pump.func.safety_subsystem.alarm_process.alarm_thr.supply_failure,
        pump.func.safety_subsystem.alarm_process.alarm_thr.battery_backup,
        pump.func.safety_subsystem.alarm_process.alarm_thr.voltage_oor);
      attribute :>> response = Response::Warns;
      attribute :>> proof = ("PWC.PWC_correct", "HazardsAnswered.every_hazard_answered");
    }
    occurrence battery_dead : Failure {
      doc /* The battery is defective:  the infusion goes on from the mains (R5.4.1(3)) */
      ref :>> component = pump.func.power_subsystem.btty;
      attribute :>> rate = props.BatteryFailureRate;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.defective_btty;
      attribute :>> response = Response::Warns;
      attribute :>> proof = ("PWC.PWC_correct", "HazardsAnswered.every_hazard_answered");
    }

    // -- people

    occurrence another_presses_button : Human_Error {
      doc /* Someone other than the patient presses the patient's button.  The pump can't tell.  The
           * minimum time between boluses and the hourly limit bound the drug, but the patient's
           * drowsiness, which stops a patient from pressing, does not */
      ref :>> component = pump.func.sensors_actuators.button;
      attribute :>> rate = props.ThirdPartyButtonRate;
    }
    occurrence patient_presses_too_soon : Human_Error {
      doc /* The patient presses before the minimum time between boluses:  refused */
      ref :>> component = pump.func.sensors_actuators.button;
      attribute :>> rate = props.TooSoonButtonRate;
      ref :>> found_at = pump.func.operation_subsystem.operation_process.operation_threads
        .patient_bolus_checker.patient_button_request;
      attribute :>> response = Response::Refuses;
      attribute :>> proof = "PBC.PBC_correct";
    }
    occurrence prescription_wrong_within_limits : Human_Error {
      doc /* The prescription on the label is wrong for the patient, but within the drug library's
           * limits, so the pump takes it.  Not in EMV2, but as ValueError */
      ref :>> component =
        pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    }
    occurrence prescription_over_limits : Human_Error {
      doc /* The prescription is over a hard or soft limit of the drug library.  Not in EMV2, but as
           * ValueError */
      ref :>> component =
        pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
      ref :>> found_at = pump.func.safety_subsystem.alarm_process.alarm_thr.hard_limit_violation;
      attribute :>> response = Response::Refuses;
      attribute :>> proof = "PC.PC_correct";
    }
    occurrence clinician_overrides_wrongly : Human_Error {
      doc /* The clinician confirms a prescription over a soft limit that should not be */
      ref :>> component = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
      attribute :>> rate = props.OperatorErrorRate;
    }
    occurrence clinician_sets_wrong_duration : Human_Error {
      doc /* The clinician sets too short a duration for a bolus, and so too high a rate.  One
        * outside
           * the limits is refused */
      ref :>> component = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
      attribute :>> rate = props.OperatorErrorRate;
      ref :>> found_at =
        pump.func.operation_subsystem.operation_process.operation_threads.rate_controller
        .cp_bolus_duration;
      attribute :>> response = Response::Refuses;
      attribute :>> proof = "PCA.PCA_correct";
    }
    occurrence library_wrong : Human_Error {
      doc /* The hospital's drug library has a wrong limit for the drug */
      ref :>> component = pump.func.operation_subsystem.operation_process.drug_library;
      attribute :>> rate = props.DrugLibraryFailureRate;
    }
    occurrence pharmacy_fills_wrong : Human_Error {
      doc /* The drug or concentration in the vial is not what its label says */
      ref :>> component = pump.board.fill_drug;
      attribute :>> rate = props.WrongDrugKindRate;
    }
    occurrence another_vial_inserted : Human_Error {
      doc /* The vial put into the pump (UC1.10) is not the one whose label was scanned (UC1.7).
           * Nothing in the pump compares them.  Not in EMV2 */
      ref :>> component = pump.board.fill_drug;
    }

    occurrence vial_short : Human_Error {
      doc /* The vial holds less than its label says, or one partly used is loaded again.  The pump
        * takes
           * the label's volume.  Not in EMV2 (added 2026-12-30) */
      ref :>> component = pump.board.fill_drug;
    }

    // -- outside the pump

    occurrence label_check_wrong : Failure {
      doc /* The authentication of a scanned label passes one that was misread.  Security's threads
        * have
           * no behavior yet.  Not in EMV2 */
      ref :>> component = pump.func.security_subsystem.security_process;
    }
    occurrence network_slows_or_stops : Failure {
      doc /* The network tells the pump to stop, or to infuse at the KVO rate, when it should not.
        * The
           * screen shows the pump's status, but no alarm sounds.  Not in EMV2 */
      ref :>> component = pump.func.communication_subsystem.network_controller;
    }
    occurrence network_shortens_bolus : Failure {
      doc /* The network sets too short a duration for a clinician's bolus (R5.7.0(3)), and so too
        * high a
           * rate.  One outside the limits is refused.  It is the one way the network can raise a
           * rate: it can start neither a bolus nor an infusion.  Not in EMV2 */
      ref :>> component = pump.func.communication_subsystem.network_controller;
      ref :>> found_at =
        pump.func.operation_subsystem.operation_process.operation_threads.rate_controller
        .cp_bolus_duration;
      attribute :>> response = Response::Refuses;
      attribute :>> proof = "PCA.PCA_correct";
    }

    // -- consequences:  what is lost when a fault goes unfound

    occurrence computer_stops : Consequence { doc /* All threads stop */ }
    connection : Alone connect processor_dead to computer_stops;
    connection : Alone connect memory_dead to computer_stops;
    connection : Alone connect program_memory_dead to computer_stops;
    connection : Alone connect bus_dead to computer_stops;

    occurrence computer_lost : Consequence { doc /* All threads stop, and the pump is not halted */ }
    connection : Together connect (computer_stops, error_detector_blind, computer_lost);

    occurrence rate_control_lost : Consequence {
      doc /* The last rate given stays in force, and the pump is not halted */ }
    connection : Alone connect computer_lost to rate_control_lost;
    connection : Together connect (rate_controller_stops, error_detector_blind, rate_control_lost);

    occurrence hourly_limit_lost : Consequence { doc /* Nothing keeps to the hourly limit */ }
    connection : Alone connect rate_control_lost to hourly_limit_lost;
    connection : Together connect (hourly_watcher_stops, error_detector_blind, hourly_limit_lost);

    occurrence alarms_lost : Consequence {
      doc /* Nothing answers a hazard reported, and the pump is not halted */ }
    connection : Alone connect computer_lost to alarms_lost;
    connection : Together connect (alarm_thread_stops, error_detector_blind, alarms_lost);

    occurrence flow_check_lost : Consequence { doc /* A wrong flow is not found */ }
    connection : Alone connect downstream_monitor_blind to flow_check_lost;
    connection : Alone connect computer_lost to flow_check_lost;
    connection : Together connect (flow_checker_stops, error_detector_blind, flow_check_lost);

    occurrence alarms_unheard : Consequence { doc /* No one hears an alarm */ }
    connection : Alone connect alarms_lost to alarms_unheard;
    connection : Alone connect speaker_dead to alarms_unheard;
    connection : Together connect (user_interface_stops, error_detector_blind, alarms_unheard);

    occurrence undetected_upset : Consequence { doc /* A value in memory is wrong, and used */ }
    connection : Together connect (memory_upset, error_detector_blind, undetected_upset);

    // -- too much drug

    occurrence overrun_not_slowed : Consequence {
      doc /* The mechanical pump runs fast, and is not told to slow */ }
    connection : Alone connect flow_check_lost to overrun_not_slowed;
    connection : Alone connect alarms_lost to overrun_not_slowed;
    connection : Alone connect rate_control_lost to overrun_not_slowed;
    connection : Together connect (pump_runs_fast, overrun_not_slowed, overdose);

    connection : Alone connect pump_does_not_obey to overdose;
    connection : Alone connect free_flow to overdose;

    occurrence rate_too_high : Consequence {
      doc /* The rate commanded is too high:  Flow_Rate_Checker compares the flow with it, so finds
           * nothing wrong.  The hourly limit still bounds the drug, and an infusion within it is
           * taken to be safe */ }
    connection : Alone connect undetected_upset to rate_too_high;
    connection : Alone connect rate_control_lost to rate_too_high;
    connection : Alone connect clinician_sets_wrong_duration to rate_too_high;
    connection : Alone connect network_shortens_bolus to rate_too_high;
    connection : Together connect (rate_too_high, hourly_limit_lost, overdose);

    occurrence limits_do_not_hold : Consequence {
      doc /* A prescription over the limits is accepted */ }
    connection : Alone connect library_wrong to limits_do_not_hold;
    connection : Alone connect clinician_overrides_wrongly to limits_do_not_hold;
    connection : Together connect (prescription_over_limits, limits_do_not_hold, overdose);
    connection : Alone connect prescription_wrong_within_limits to overdose;
    connection : Alone connect another_presses_button to overdose;

    occurrence label_misread : Consequence { doc /* A label is misread, and accepted */ }
    connection : Together connect (scanner_misreads, label_check_wrong, label_misread);
    connection : Alone connect label_misread to overdose;

    // -- too little

    connection : Alone connect pump_runs_slow to under_infusion;
    connection : Alone connect pump_stops to under_infusion;
    connection : Alone connect blocked_before_pump to under_infusion;
    connection : Alone connect blocked_after_pump to under_infusion;
    connection : Alone connect line_comes_off to under_infusion;
    connection : Alone connect patient_button_dead to under_infusion;
    connection : Alone connect scanner_dead to under_infusion;
    connection : Alone connect prescription_wrong_within_limits to under_infusion;
    connection : Alone connect network_slows_or_stops to under_infusion;
    connection : Alone connect label_misread to under_infusion;

    occurrence halted_by_alarm : Consequence {
      doc /* Alarm_Thread halts or slows the pump, for a fault there is or is not */ }
    connection : Alone connect pump_overheats to halted_by_alarm;
    connection : Alone connect drug_runs_out to halted_by_alarm;
    connection : Alone connect downstream_monitor_false to halted_by_alarm;
    connection : Alone connect upstream_monitor_false to halted_by_alarm;
    connection : Alone connect volume_drifts to halted_by_alarm;
    connection : Alone connect halted_by_alarm to under_infusion;

    occurrence halted_by_detector : Consequence {
      doc /* The error detector halts the pump, by hardware alone.  By design no alarm sounds, as no
           * thread can be assumed to be operating:  the failure light tells of it, and the fault
           * log, also hardware, records it (R6.4.0(6)).  The light is taken, at worst, to go
           * unnoticed
           * (decided 2026-12-30) */ }
    connection : Alone connect computer_stops to halted_by_detector;
    connection : Alone connect memory_upset to halted_by_detector;
    connection : Alone connect rate_controller_stops to halted_by_detector;
    connection : Alone connect hourly_watcher_stops to halted_by_detector;
    connection : Alone connect reservoir_tracker_stops to halted_by_detector;
    connection : Alone connect alarm_thread_stops to halted_by_detector;
    connection : Alone connect flow_checker_stops to halted_by_detector;
    connection : Alone connect user_interface_stops to halted_by_detector;
    connection : Alone connect halted_by_detector to under_infusion;

    occurrence power_lost : Consequence { doc /* Neither mains nor battery */ }
    connection : Together connect (supply_dead, battery_dead, power_lost);
    connection : Alone connect power_lost to under_infusion;

    // -- too little, and no one told

    connection : Alone connect line_comes_off to unnoticed_under_infusion;
    connection : Alone connect patient_button_dead to unnoticed_under_infusion;
    connection : Alone connect power_lost to unnoticed_under_infusion;
    connection : Alone connect halted_by_detector to unnoticed_under_infusion;
    connection : Alone connect prescription_wrong_within_limits to unnoticed_under_infusion;
    connection : Alone connect network_slows_or_stops to unnoticed_under_infusion;
    // a rate too low, and nothing left that would find it
    connection : Alone connect undetected_upset to unnoticed_under_infusion;
    connection : Alone connect rate_control_lost to unnoticed_under_infusion;

    occurrence flow_low : Consequence { doc /* The mechanical pump delivers too little */ }
    connection : Alone connect pump_runs_slow to flow_low;
    connection : Alone connect pump_stops to flow_low;
    occurrence low_flow_untold : Consequence { doc /* No warning of a low flow is heard */ }
    connection : Alone connect flow_check_lost to low_flow_untold;
    connection : Alone connect alarms_unheard to low_flow_untold;
    connection : Together connect (flow_low, low_flow_untold, unnoticed_under_infusion);

    occurrence blockage_after_untold : Consequence {
      doc /* No alarm of a blocked line is heard:  the one device finds the occlusion and the
        * flow */ }
    connection : Alone connect downstream_monitor_blind to blockage_after_untold;
    connection : Alone connect alarms_unheard to blockage_after_untold;
    connection : Together
        connect (blocked_after_pump, blockage_after_untold, unnoticed_under_infusion);

    occurrence blockage_before_untold : Consequence {
      doc /* No alarm of a blocked reservoir is heard:  the upstream monitor finds the occlusion,
        * and
           * Flow_Rate_Checker, by the downstream one, that the flow has stopped */ }
    connection : Together connect (upstream_monitor_blind, flow_check_lost, blockage_before_untold);
    connection : Alone connect alarms_unheard to blockage_before_untold;
    connection : Together
        connect (blocked_before_pump, blockage_before_untold, unnoticed_under_infusion);

    connection : Together connect (halted_by_alarm, alarms_unheard, unnoticed_under_infusion);

    // -- another drug

    connection : Alone connect pharmacy_fills_wrong to wrong_drug;
    connection : Alone connect another_vial_inserted to wrong_drug;
    connection : Alone connect label_misread to wrong_drug;

    // -- air

    occurrence empty_not_found : Consequence {
      doc /* Reservoir_Volume_Tracker has more drug left than there is */ }
    connection : Alone connect volume_drifts to empty_not_found;
    connection : Alone connect vial_short to empty_not_found;
    connection : Alone connect upstream_monitor_blind to empty_not_found;
    connection : Together connect (reservoir_tracker_stops, error_detector_blind, empty_not_found);

    occurrence empty_not_answered : Consequence { doc /* The pump goes on with the reservoir empty */ }
    connection : Alone connect empty_not_found to empty_not_answered;
    connection : Alone connect alarms_lost to empty_not_answered;
    connection : Alone connect pump_does_not_obey to empty_not_answered;

    occurrence air_in_line : Consequence { doc /* Air is in the line to the patient */ }
    connection : Alone connect pump_draws_air to air_in_line;
    connection : Together connect (drug_runs_out, empty_not_answered, air_in_line);

    occurrence air_not_stopped : Consequence { doc /* The pump goes on with air in the line */ }
    connection : Alone connect downstream_monitor_blind to air_not_stopped;
    connection : Alone connect alarms_lost to air_not_stopped;
    connection : Alone connect pump_does_not_obey to air_not_stopped;
    connection : Together connect (air_in_line, air_not_stopped, air_infused);
  }
}
