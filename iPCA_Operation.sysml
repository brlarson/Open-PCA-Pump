//iPCA_Operation.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Operation.aadl
package iPCA_Operation {
  private import AADLpp::*;
  private import ScalarValues::*;
  private import SequenceFunctions::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;
  //flag renames data BLESS_Types::Boolean;

  //PCA pump feature groups
  //    iPCA_Control_Panel,
  //platform operation subsystem
  #blackbox part def iPCA_Operation :> Operation::Operation {
    //operation subsystem
    // brl 5/17/2020
    port to_safety : iPCA_Feature_Groups::Operation_Safety_iPCA :>> to_safety {
      doc /* communicate with safety subsystem */
    }
    // brl 5/17/2020
    port to_peripherals : iPCA_Feature_Groups::Operation_Peripherals_iPCA :>> to_peripherals {
      doc /* command sensors/actuators */
    }
    port from_power : iPCA_Feature_Groups::'~Power_to_Operation_iPCA' :>> from_power {
      doc /* communicate with power subsystem */
    }
    // brl 5/16/2020 split Operation_GUI
    port to_user : iPCA_Feature_Groups::User_Interface_iPCA :>> to_user {
      doc /* expose user interface */
    }
    // brl 5/16/2020 split feature group Maintenance_iPCA
    port from_maintenance : iPCA_Feature_Groups::'~Maintenance_iPCA' :>> from_maintenance {
      doc /* only uses a subset of maintenance signals */
    }
    // brl 5/16/2020
    port to_comm : iPCA_Feature_Groups::Network_iPCA :>> to_comm {
      doc /* communicate with network controller */
    }
    port crypto_control : iPCA_Feature_Groups::'~Crypto_Control_iPCA' :>> crypto_control;
    port alarm : iPCA_Feature_Groups::'~Alarm_iPCA' :>> alarm;
    //Classifier_Substitution_Rule => Type_Extension;
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'iPCA_Operation.i' :> iPCA_Operation, Operation::'Operation.i' {
    // process holding thread that controls pump action
    part operation_process : 'Operation_Process.i';
    part scanner : Scanner_Function;
    // brl 5/17/2020
    interface pb : EventConnectionIn
        connect to_peripherals.request_bolus to operation_process.patient_button_request {
      //AADL:  port from_peripherals.Request_Bolus -> operation_process.patient_button_request
    }
    //pump control
    interface pfr : DataConnectionOut
        connect operation_process.infusion_flow_rate to to_peripherals.infusion_flow_rate {
      //AADL:  port operation_process.infusion_flow_rate -> to_peripherals.infusion_flow_rate
    }
    //    ufr: port Upstream_Flow_Rate -> operation_process.Upstream_Flow_Rate;
    //    dfr: port Downstream_Flow_Rate -> operation_process.Downstream_Flow_Rate;
    //reservoir
    interface 'do' : DataConnectionIn
        connect to_peripherals.door_open to operation_process.door_open {
      //AADL:  port from_peripherals.door_open -> operation_process.door_open
    }
    interface dc : EventConnectionIn
        connect to_peripherals.door_closed to operation_process.door_closed {
      //AADL:  port from_peripherals.door_closed -> operation_process.door_closed
    }
    //the volume left in it, 2026-12-30
    interface ufr : DataConnectionIn
        connect to_peripherals.upstream_flow_rate to operation_process.upstream_flow_rate;
    interface lrs : EventConnectionOut
        connect operation_process.low_reservoir to to_safety.low_reservoir;
    interface ers : EventConnectionOut
        connect operation_process.empty_reservoir to to_safety.empty_reservoir;
    //operation to control panel
    interface stat : EventDataConnectionOut
        connect operation_process.system_status to to_user.system_status {
      //AADL:  port operation_process.system_status -> to_user.system_status
    }
    interface hlv : EventConnectionOut
        connect operation_process.hard_limit_violated to to_safety.hard_limit_violated {
      doc /* connection out of operation.i */
      //AADL:  port operation_process.hard_limit_violated -> to_safety.hard_limit_violated
    }
    interface hlvcp : EventConnectionOut
        connect operation_process.hard_limit_violated to to_user.hard_limit_violated {
      doc /* connection to control panel */
      //AADL:  port operation_process.hard_limit_violated -> to_user.hard_limit_violated
    }
    interface csl : EventConnectionIn
        connect to_user.confirm_soft_limit_exception to operation_process.confirm_soft_limit_exception {
      //AADL:  port from_user.confirm_soft_limit_exception ->
      //operation_process.confirm_soft_limit_exception
    }
    interface rrx : EventConnectionIn
        connect to_user.reject_soft_limit_exception to operation_process.reject_soft_limit_exception {
      //AADL:  port from_user.reject_soft_limit_exception ->
      //operation_process.reject_soft_limit_exception
    }
    interface slv : EventConnectionOut
        connect operation_process.soft_limit_warning to to_user.soft_limit_warning {
      //AADL:  port operation_process.soft_limit_warning -> to_user.soft_limit_warning
    }
    interface start_ : EventConnectionIn
        connect to_user.start_button_pressed to operation_process.start_button_pressed {
      //AADL:  port from_user.start_button_pressed -> operation_process.start_button_pressed
    }
    interface flush : EventConnectionIn
        connect to_user.flush_button_pressed to operation_process.flush_button_pressed;
    interface stop : EventConnectionIn
        connect to_user.stop_button_pressed to operation_process.stop_button_pressed {
      //AADL:  port from_user.stop_button_pressed -> operation_process.stop_button_pressed
    }
    interface toff : EventConnectionIn connect to_user.turn_off to operation_process.turn_off {
      //AADL:  port from_user.turn_off -> operation_process.turn_off
    }
    //      ai: port from_user.alarm_inactivation -> operation_process.alarm_inactivation;
    interface crb : EventConnectionIn
        connect to_user.clinician_request_bolus to operation_process.clinician_request_bolus {
      //AADL:  port from_user.clinician_request_bolus -> operation_process.clinician_request_bolus
    }
    interface cbd : EventDataConnectionIn
        connect to_user.clinician_bolus_duration to operation_process.clinician_bolus_duration {
      //AADL:  port from_user.clinician_bolus_duration -> operation_process.clinician_bolus_duration
    }
    interface msg : EventDataConnectionOut
        connect operation_process.display_message to to_user.display_message {
      //AADL:  port operation_process.display_message -> to_user.display_message
    }
    interface soun : EventDataConnectionOut
        connect operation_process.sound_type to to_user.sound_type {
      //AADL:  port operation_process.sound_type -> to_user.sound_type
    }
    interface prnts : EventConnectionOut
        connect operation_process.patient_request_not_too_soon to to_user.patient_request_not_too_soon {
      //AADL:  port operation_process.patient_request_not_too_soon ->
      //to_user.patient_request_not_too_soon
    }
    interface prts : EventConnectionOut
        connect operation_process.patient_request_too_soon to to_user.patient_request_too_soon {
      //AADL:  port operation_process.patient_request_too_soon -> to_user.patient_request_too_soon
    }
    interface brf : EventConnectionOut
        connect operation_process.bolus_refused to to_user.bolus_refused;
    interface cpmdph : EventConnectionOut
        connect operation_process.at_max_drug_per_hour to to_user.at_max_drug_per_hour {
      //AADL:  port operation_process.at_max_drug_per_hour -> to_user.at_max_drug_per_hour
    }
    //warning and alarms from safety
    interface al : EventDataConnectionIn connect alarm.alarm to operation_process.alarm {
      //AADL:  port alarm.alarm -> operation_process.Alarm
    }
    interface wa : EventDataConnectionIn connect alarm.warning to operation_process.warning {
      //AADL:  port alarm.warning -> operation_process.Warning
    }
    //scanner
    //THE FOLLOWING CONNECTION CAUSES AN "incompatible classifiers" ERROR WHEN INSTANTIATED
    //THIS IS AN OSATE ERROR
    //      sd: port scanner.Scan_Data -> crypto_control.Scan_Data;
    interface dos : EventConnection connect operation_process.do_scan to scanner.do_scan;
    interface sdo : EventConnection connect scanner.scan_done to operation_process.scan_done;
    //security
    interface rx : DataConnectionIn
        connect crypto_control.prescription to operation_process.prescription {
      //AADL:  port crypto_response.Prescription -> operation_process.Prescription
    }
    interface sac : EventConnectionOut
        connect operation_process.authenticate_clinician to crypto_control.authenticate_clinician {
      //AADL:  port operation_process.authenticate_clinician ->
      //crypto_control.authenticate_clinician
    }
    //			scn: port security_subsystem.Clinician_Name -> control_panel.Clinician_Name;
    interface sap : EventConnectionOut
        connect operation_process.authenticate_patient to crypto_control.authenticate_patient {
      //AADL:  port operation_process.authenticate_patient -> crypto_control.authenticate_patient
    }
    //			spn: port crypto_response.Patient_Name -> control_panel.Patient_Name;
    interface sarx : EventConnectionOut
        connect operation_process.authenticate_prescription to crypto_control.authenticate_prescription {
      //AADL:  port operation_process.authenticate_prescription ->
      //crypto_control.authenticate_prescription
    }
    interface srx : DataConnectionIn
        connect crypto_control.prescription to operation_process.prescription {
      //AADL:  port crypto_response.Prescription -> operation_process.Prescription
    }
    interface saf : EventConnectionIn
        connect crypto_control.authentication_fail to operation_process.authentication_fail {
      //AADL:  port crypto_response.authentication_fail -> operation_process.authentication_fail
    }
    interface spa : EventConnectionIn
        connect crypto_control.authentication_pass to operation_process.authentication_pass {
      //AADL:  port crypto_response.authentication_pass -> operation_process.authentication_pass
    }
    //    pro: feature group to_maintenance.Security_Provisioning <->
    //security_subsystem.Provisioning;
    //    secf: port security_subsystem.security_fault -> security_fault;
    //hardware detected failure
    // brl 5/17/2020
    interface hdf : EventConnectionIn
        connect to_safety.hw_detected_failure to operation_process.hw_detected_failure {
      //AADL:  port from_safety.hw_detected_failure -> operation_process.hw_detected_failure
    }
    interface stp : EventConnectionIn
        connect to_safety.Halt to operation_process.stop_pumping_completely {
      //AADL:  port from_safety.Halt -> operation_process.stop_pumping_completely
    }
    interface pkr : EventConnectionIn
        connect to_safety.pump_at_KVO_rate to operation_process.pump_at_KVO_rate {
      //AADL:  port from_safety.pump_at_KVO_rate -> operation_process.pump_at_KVO_rate
    }
    //power
    //			rbt: port from_power.Remaining_Battery_Time -> control_panel.Remaining_Battery_Time;
    //			ubp: port from_power.Using_Battery_Power -> control_panel.Using_Battery_Power;
    //			lbw: port from_power.low_battery_warning -> control_panel.low_battery_warning;
    //safety
    //    sf: port security_subsystem.security_fault -> operation_process.security_fault;
    interface pod : EventConnectionIn connect to_safety.post_done to operation_process.post_done {
      //AADL:  port from_safety.POST_Done -> operation_process.POST_Done
    }
    interface pof : EventConnectionIn connect to_safety.post_fail to operation_process.post_fail {
      //AADL:  port from_safety.POST_Fail -> operation_process.POST_Fail
    }
    interface prf : EventConnectionOut
        connect operation_process.priming_failure to to_safety.priming_failure {
      //AADL:  port operation_process.priming_failure -> to_safety.priming_failure
    }
    interface mdw : EventConnectionOut
        connect operation_process.at_max_drug_per_hour to to_safety.at_max_drug_per_hour {
      //AADL:  port operation_process.at_max_drug_per_hour -> to_safety.at_max_drug_per_hour
    }
    interface bwh : EventConnectionOut
        connect operation_process.bolus_withheld to to_safety.bolus_withheld;
    interface lpa : EventConnectionOut
        connect operation_process.long_pause to to_safety.long_pause;
    //event log
    interface gel : EventConnectionIn
        connect from_maintenance.get_event_log to operation_process.get_event_log {
      //AADL:  port from_maintenance.get_event_log -> operation_process.get_event_log
    }
    connection tel connect operation_process.the_event_log to from_maintenance.the_event_log {
      //AADL:  port operation_process.the_event_log -> to_maintenance.the_event_log
    }
    //drug library
    interface ldl : EventDataConnectionIn
        connect from_maintenance.load_drug_library to operation_process.load_drug_library {
      //AADL:  port from_maintenance.load_drug_library -> operation_process.load_drug_library
    }
    interface dnil : EventConnectionOut
        connect operation_process.drug_not_in_library to to_safety.drug_not_in_library {
      //AADL:  port operation_process.drug_not_in_library -> to_safety.drug_not_in_library
    }
    //pump mode
    interface pm : DataConnectionOut
        connect operation_process.pumping_mode to to_safety.Pumping_Mode {
      //AADL:  port operation_process.Pumping_Mode -> to_safety.Pumping_Mode
    }
    //the rate commanded, for Flow_Rate_Checker, which had no source (added 2026-12-29)
    interface sfr : DataConnectionOut
        connect operation_process.infusion_flow_rate to to_safety.infusion_flow_rate;
    //network communication
    // brl 5/16/2020 change to_comm to from_comm
    //     nai: port from_comm.alarm_inactivation -> operation_process.alarm_inactivation;
    interface nstp : EventConnectionIn
        connect to_comm.halt to operation_process.stop_pumping_completely {
      //AADL:  port from_comm.Halt -> operation_process.stop_pumping_completely
    }
    interface npkr : EventConnectionIn
        connect to_comm.pump_at_KVO_rate to operation_process.network_KVO_rate {
      //AADL:  port from_comm.pump_at_KVO_rate -> operation_process.pump_at_KVO_rate, the alarms'
      //(its own port since 2026-12-28:  'start' resumes infusion after it)
    }
    //a clinician's bolus's duration, set at a clinician console (R5.7.0(3);  added 2026-12-29)
    interface ncbd : EventDataConnectionIn
        connect to_comm.clinician_bolus_duration to operation_process.clinician_bolus_duration;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm_alarm : Forward { in :>> port_item = alarm.alarm.itm; }
    action forward_alarm_warning : Forward { in :>> port_item = alarm.warning.itm; }
    action forward_crypto_control_authenticate_clinician : Forward {
      in :>> port_item = crypto_control.authenticate_clinician.itm;
    }
    action forward_crypto_control_authenticate_patient : Forward {
      in :>> port_item = crypto_control.authenticate_patient.itm;
    }
    action forward_crypto_control_authenticate_prescription : Forward {
      in :>> port_item = crypto_control.authenticate_prescription.itm;
    }
    action forward_crypto_control_authentication_fail : Forward {
      in :>> port_item = crypto_control.authentication_fail.itm;
    }
    action forward_crypto_control_authentication_pass : Forward {
      in :>> port_item = crypto_control.authentication_pass.itm;
    }
    action forward_crypto_control_prescription : Forward {
      in :>> port_item = crypto_control.prescription.itm;
    }
    action forward_to_comm_halt : Forward { in :>> port_item = to_comm.halt.itm; }
    action forward_to_comm_pump_at_KVO_rate : Forward {
      in :>> port_item = to_comm.pump_at_KVO_rate.itm;
    }
    action forward_to_comm_clinician_bolus_duration : Forward {
      in :>> port_item = to_comm.clinician_bolus_duration.itm;
    }
    action forward_from_maintenance_get_event_log : Forward {
      in :>> port_item = from_maintenance.get_event_log.itm;
    }
    action forward_from_maintenance_load_drug_library : Forward {
      in :>> port_item = from_maintenance.load_drug_library.itm;
    }
    action forward_to_peripherals_door_closed : Forward {
      in :>> port_item = to_peripherals.door_closed.itm;
    }
    action forward_to_peripherals_door_open : Forward {
      in :>> port_item = to_peripherals.door_open.itm;
    }
    action forward_to_peripherals_request_bolus : Forward {
      in :>> port_item = to_peripherals.request_bolus.itm;
    }
    action forward_to_safety_Halt : Forward { in :>> port_item = to_safety.Halt.itm; }
    action forward_to_safety_hw_detected_failure : Forward {
      in :>> port_item = to_safety.hw_detected_failure.itm;
    }
    action forward_to_safety_post_done : Forward { in :>> port_item = to_safety.post_done.itm; }
    action forward_to_safety_post_fail : Forward { in :>> port_item = to_safety.post_fail.itm; }
    action forward_to_safety_pump_at_KVO_rate : Forward {
      in :>> port_item = to_safety.pump_at_KVO_rate.itm;
    }
    action forward_to_user_bolus_refused : Forward {
      in :>> port_item = to_user.bolus_refused.itm;
    }
    action forward_to_user_clinician_bolus_duration : Forward {
      in :>> port_item = to_user.clinician_bolus_duration.itm;
    }
    action forward_to_user_clinician_request_bolus : Forward {
      in :>> port_item = to_user.clinician_request_bolus.itm;
    }
    action forward_to_user_confirm_soft_limit_exception : Forward {
      in :>> port_item = to_user.confirm_soft_limit_exception.itm;
    }
    action forward_to_user_reject_soft_limit_exception : Forward {
      in :>> port_item = to_user.reject_soft_limit_exception.itm;
    }
    action forward_to_user_start_button_pressed : Forward {
      in :>> port_item = to_user.start_button_pressed.itm;
    }
    action forward_to_user_flush_button_pressed : Forward {
      in :>> port_item = to_user.flush_button_pressed.itm;
    }
    action forward_to_user_stop_button_pressed : Forward {
      in :>> port_item = to_user.stop_button_pressed.itm;
    }
    action forward_to_user_turn_off : Forward { in :>> port_item = to_user.turn_off.itm; }
    action forward_from_maintenance_the_event_log : Forward {
      in :>> port_item = from_maintenance.the_event_log.itm;
    }
    action forward_to_peripherals_infusion_flow_rate : Forward {
      in :>> port_item = to_peripherals.infusion_flow_rate.itm;
    }
    action forward_to_safety_Pumping_Mode : Forward {
      in :>> port_item = to_safety.Pumping_Mode.itm;
    }
    action forward_to_safety_infusion_flow_rate : Forward {
      in :>> port_item = to_safety.infusion_flow_rate.itm;
    }
    action forward_to_safety_at_max_drug_per_hour : Forward {
      in :>> port_item = to_safety.at_max_drug_per_hour.itm;
    }
    action forward_to_safety_bolus_withheld : Forward {
      in :>> port_item = to_safety.bolus_withheld.itm;
    }
    action forward_to_safety_long_pause : Forward {
      in :>> port_item = to_safety.long_pause.itm;
    }
    action forward_to_peripherals_upstream_flow_rate : Forward {
      in :>> port_item = to_peripherals.upstream_flow_rate.itm;
    }
    action forward_to_safety_low_reservoir : Forward {
      in :>> port_item = to_safety.low_reservoir.itm;
    }
    action forward_to_safety_empty_reservoir : Forward {
      in :>> port_item = to_safety.empty_reservoir.itm;
    }
    action forward_to_safety_drug_not_in_library : Forward {
      in :>> port_item = to_safety.drug_not_in_library.itm;
    }
    action forward_to_safety_hard_limit_violated : Forward {
      in :>> port_item = to_safety.hard_limit_violated.itm;
    }
    action forward_to_safety_priming_failure : Forward {
      in :>> port_item = to_safety.priming_failure.itm;
    }
    action forward_to_user_at_max_drug_per_hour : Forward {
      in :>> port_item = to_user.at_max_drug_per_hour.itm;
    }
    action forward_to_user_display_message : Forward {
      in :>> port_item = to_user.display_message.itm;
    }
    action forward_to_user_hard_limit_violated : Forward {
      in :>> port_item = to_user.hard_limit_violated.itm;
    }
    action forward_to_user_patient_request_not_too_soon : Forward {
      in :>> port_item = to_user.patient_request_not_too_soon.itm;
    }
    action forward_to_user_patient_request_too_soon : Forward {
      in :>> port_item = to_user.patient_request_too_soon.itm;
    }
    action forward_to_user_soft_limit_warning : Forward {
      in :>> port_item = to_user.soft_limit_warning.itm;
    }
    action forward_to_user_sound_type : Forward { in :>> port_item = to_user.sound_type.itm; }
    action forward_to_user_system_status : Forward { in :>> port_item = to_user.system_status.itm; }
  }

  #blackbox part def Operation_Process :> Process {
    //patient button
    port infusion_flow_rate : iPCA_Types::FlowRatePort { doc /* rate to pump */ }
    //    Upstream_Flow_Rate: in data port iPCA_Types::Flow_Rate;
    //    Downstream_Flow_Rate: in data port iPCA_Types::Flow_Rate;
    //  --reservoir
    port door_open : BLESS_Types::'~BooleanPort';
    //control panel
    //                        alarm_inactivation: in event data port iPCA_Types::Alarm_Inactivation;
    //--"On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused"
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* extracted prescription from scan data */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    port pumping_mode : iPCA_Types::PumpingModePort { doc /* rate to pump */ }
    port patient_button_request : '~EventPort' { doc /* patient pressed bolus button */ }
    //battery
    //    low_battery_warning: in event port;
    //    Using_Battery_Power: in data port Base_Types::Boolean
    //      {BLESS::Assertion=>"<<Battery_Current>0.0>>";};
    //      --remaining battery time estimated by assuming linear voltage delcine with stored energy
    //    Remaining_Battery_Time: in data port BLESS_Types::Time
    //      {BLESS::Assertion=>"<<RBT: :=(filtered_voltage/#iPCA_Properties::Full_Battery_Voltage)
    //          *#iPCA_Properties::Battery_Power_Duration>>";};
    //drug library
    port drug_not_in_library : EventPort;
    port stop_pumping_completely : '~EventPort';
    port pump_at_KVO_rate : '~EventPort';
    port network_KVO_rate : '~EventPort' { doc /* keep vein open, commanded over the network */ }
    port hw_detected_failure : '~EventPort';
    port hard_limit_violated : EventPort;
    port soft_limit_warning : EventPort;
    //    security_fault: in event port;
    //event log
    port get_event_log : '~EventPort';
    port clinician_request_bolus : '~EventPort' {
      doc /* square bolus request from control panel */
    }
    port clinician_bolus_duration : Physical_Types::'~MinuteEventPort' {
      doc /* set square bolus time from control panel, or from a clinician console over the network */
    }
    port confirm_soft_limit_exception : '~EventPort' { doc /* clinician confirmed prescription */ }
    port reject_soft_limit_exception : '~EventPort' { doc /* clinician rejected prescription */ }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : '~EventPort' { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : '~EventPort' { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port at_max_drug_per_hour : EventPort { doc /* too much juice */ }
    port bolus_withheld : EventPort {
      doc /* a patient's bolus withheld, which would pass the hourly limit (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port patient_request_not_too_soon : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : EventPort {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //security
    port authenticate_clinician : EventPort { doc /* do clinican authentication */ }
    port authenticate_patient : EventPort { doc /* do patient authentication */ }
    port authenticate_prescription : EventPort { doc /* do prescription authentication */ }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    //boss thread
    port do_scan : EventPort { doc /* tell scanner to scan */ }
    port scan_done : '~EventPort' { doc /* scan completed */ }
    port post_done : '~EventPort' { doc /* power-on self-test completed */ }
    port post_fail : '~EventPort' { doc /* power-on self-test failure */ }
    port door_closed : '~EventPort' { doc /* the drug door was closed */ }
    port turn_off : '~EventPort' { doc /* the "off" switch was pressed */ }
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* measured drug flow rate, from the upstream monitor (2026-12-30) */
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
    port low_reservoir : EventPort {
      doc /* little drug left (EC20, 2026-12-30) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : EventPort {
      doc /* (almost) no drug left (EC21, 2026-12-30) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
    port priming_failure : EventPort { doc /* priming time-out */ }
    port long_pause : EventPort {
      doc /* an authenticated clinician has done nothing for too long (RA(4), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    //pump mode
    port load_drug_library : iPCA_Types::'~DrugLibraryEventPort';
    //      {BLESS::Assertion=>"dl=load_drug_library^0";};
    //from safety
    port alarm : iPCA_Types::'~AlarmTypeEventPort' { doc /* alarm indication */ }
    port warning : iPCA_Types::'~WarningTypeEventPort' { doc /* warning indication */ }
    //problems
    //    Near_Max_Drug_Per_Hour: out event port;
    port the_event_log : iPCA_Types::EventLogEventPort;
    //pump control
    port system_status : iPCA_Types::StatusTypeEventPort;
    //    Rx: out event data port iPCA_Types::Prescription;  --prescription to control panel
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel and ICE console */
    }
    port sound_type : iPCA_Types::PcaSoundEventPort;
    //annex EMV2 (error model, 20 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Operation_Process.i' :> Operation_Process {
    part operation_threads : 'Operation_Thread_Group.i';
    part drug_library : iPCA_Drug_Library::'Drug_Library_Thread.i';
    part event_logger : 'Event_Logger_Thread.i';
    //drug library thread
    interface ldl : EventDataConnectionIn
        connect load_drug_library to drug_library.load_drug_library;
    interface gdr : EventDataConnection
        connect operation_threads.get_drug_record to drug_library.get_drug_record;
    interface tdr : EventDataConnection
        connect drug_library.the_drug_record to operation_threads.the_drug_record;
    interface ndf : EventConnection
        connect drug_library.no_drug_found to operation_threads.no_drug_found;
    interface dnil : EventConnectionOut connect drug_library.no_drug_found to drug_not_in_library;
    //    dnil: port operation_threads.drug_not_in_library -> drug_not_in_library;
    //event logger thread
    interface gel : EventConnectionIn connect get_event_log to event_logger.get_event_log;
    interface tel : EventDataConnectionOut connect event_logger.the_event_log to the_event_log;
    interface le : EventDataConnection connect operation_threads.log_event to event_logger.log_event;
    //patient button
    interface pb : EventConnectionIn
        connect patient_button_request to operation_threads.patient_button_request;
    //pump control
    //    ufr: port Upstream_Flow_Rate -> operation_threads.Upstream_Flow_Rate;
    //    dfr: port Downstream_Flow_Rate -> operation_threads.Downstream_Flow_Rate;
    interface 'do' : DataConnectionIn connect door_open to operation_threads.door_open;
    interface pfr : DataConnectionOut
        connect operation_threads.infusion_flow_rate to infusion_flow_rate;
    //control panel
    interface hlv : EventConnectionOut
        connect operation_threads.hard_limit_violated to hard_limit_violated;
    //    ss: port operation_threads.system_status -> system_status;
    interface crb : EventConnectionIn
        connect clinician_request_bolus to operation_threads.cp_clinician_request_bolus;
    interface bd : EventDataConnectionIn
        connect clinician_bolus_duration to operation_threads.cp_bolus_duration;
    //    rxo: port operation_threads.Rx -> Rx;
    interface crx : EventConnectionIn
        connect confirm_soft_limit_exception to operation_threads.confirm_soft_limit_exception;
    interface rrx : EventConnectionIn
        connect reject_soft_limit_exception to operation_threads.reject_soft_limit_exception;
    interface slv : EventConnectionOut
        connect operation_threads.soft_limit_warning to soft_limit_warning;
    interface start_ : EventConnectionIn
        connect start_button_pressed to operation_threads.start_button_pressed;
    interface flush : EventConnectionIn
        connect flush_button_pressed to operation_threads.flush_button_pressed;
    interface stop : EventConnectionIn
        connect stop_button_pressed to operation_threads.stop_button_pressed;
    //			ai: port alarm_inactivation -> operation_threads.alarm_inactivation;
    interface toff : EventConnectionIn connect turn_off to operation_threads.turn_off;
    interface disp : EventDataConnectionOut
        connect operation_threads.display_message to display_message;
    interface soun : EventDataConnectionOut connect operation_threads.sound_type to sound_type;
    interface mdph : EventConnectionOut
        connect operation_threads.at_max_drug_per_hour to at_max_drug_per_hour;
    interface bwh : EventConnectionOut connect operation_threads.bolus_withheld to bolus_withheld;
    interface syst : EventDataConnectionOut connect operation_threads.system_status to system_status;
    interface prnts : EventConnectionOut
        connect operation_threads.patient_request_not_too_soon to patient_request_not_too_soon;
    interface prts : EventConnectionOut
        connect operation_threads.patient_request_too_soon to patient_request_too_soon;
    interface brf : EventConnectionOut
        connect operation_threads.bolus_refused to bolus_refused;
    //electrical
    //    lbw: port low_battery_warning -> operation_threads.low_battery_warning;
    //    ubp: port Using_Battery_Power -> operation_threads.Using_Battery_Power;
    //    rbt: port Remaining_Battery_Time -> operation_threads.Remaining_Battery_Time;
    //fluid
    interface dc : EventConnectionIn connect door_closed to operation_threads.door_closed;
    //power-on selft test
    interface pod : EventConnectionIn connect post_done to operation_threads.post_done;
    interface pof : EventConnectionIn connect post_fail to operation_threads.post_fail;
    //warning and alarms from safety
    interface al : EventDataConnectionIn connect alarm to operation_threads.alarm;
    interface wa : EventDataConnectionIn connect warning to operation_threads.warning;
    //priming failure
    interface pf : EventConnectionOut connect operation_threads.priming_failure to priming_failure;
    interface lpa : EventConnectionOut connect operation_threads.long_pause to long_pause;
    //the volume left in the reservoir
    interface ufr : DataConnectionIn
        connect upstream_flow_rate to operation_threads.upstream_flow_rate;
    interface lrs : EventConnectionOut connect operation_threads.low_reservoir to low_reservoir;
    interface ers : EventConnectionOut connect operation_threads.empty_reservoir to empty_reservoir;
    //max dose
    //    mdw: port operation_threads.Near_Max_Drug_Per_Hour -> Near_Max_Drug_Per_Hour;
    //security
    interface acl : EventConnectionOut
        connect operation_threads.authenticate_clinician to authenticate_clinician;
    interface apa : EventConnectionOut
        connect operation_threads.authenticate_patient to authenticate_patient;
    interface apr : EventConnectionOut
        connect operation_threads.authenticate_prescription to authenticate_prescription;
    interface afl : EventConnectionIn
        connect authentication_fail to operation_threads.authentication_fail;
    interface aps : EventConnectionIn
        connect authentication_pass to operation_threads.authentication_pass;
    interface presc : DataConnectionIn connect prescription to operation_threads.prescription;
    //hardware detected failure
    interface hdf : EventConnectionIn
        connect hw_detected_failure to operation_threads.hw_detected_failure;
    interface stp : EventConnectionIn
        connect stop_pumping_completely to operation_threads.stop_pumping_completely;
    interface pkr : EventConnectionIn connect pump_at_KVO_rate to operation_threads.pump_at_KVO_rate;
    interface nkr : EventConnectionIn connect network_KVO_rate to operation_threads.network_KVO_rate;
    //scanner
    interface dos : EventConnectionOut connect operation_threads.do_scan to do_scan;
    interface sdo : EventConnectionIn connect scan_done to operation_threads.scan_done;
    //pumping mode
    interface pm : DataConnectionOut connect operation_threads.pumping_mode to pumping_mode;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm : Forward { in :>> port_item = alarm.itm; }
    action forward_at_max_drug_per_hour : Forward { in :>> port_item = at_max_drug_per_hour.itm; }
    action forward_bolus_refused : Forward { in :>> port_item = bolus_refused.itm; }
    action forward_bolus_withheld : Forward { in :>> port_item = bolus_withheld.itm; }
    action forward_long_pause : Forward { in :>> port_item = long_pause.itm; }
    action forward_upstream_flow_rate : Forward { in :>> port_item = upstream_flow_rate.itm; }
    action forward_low_reservoir : Forward { in :>> port_item = low_reservoir.itm; }
    action forward_empty_reservoir : Forward { in :>> port_item = empty_reservoir.itm; }
    action forward_authenticate_clinician : Forward {
      in :>> port_item = authenticate_clinician.itm;
    }
    action forward_authenticate_patient : Forward { in :>> port_item = authenticate_patient.itm; }
    action forward_authenticate_prescription : Forward {
      in :>> port_item = authenticate_prescription.itm;
    }
    action forward_authentication_fail : Forward { in :>> port_item = authentication_fail.itm; }
    action forward_authentication_pass : Forward { in :>> port_item = authentication_pass.itm; }
    action forward_clinician_bolus_duration : Forward {
      in :>> port_item = clinician_bolus_duration.itm;
    }
    action forward_clinician_request_bolus : Forward {
      in :>> port_item = clinician_request_bolus.itm;
    }
    action forward_confirm_soft_limit_exception : Forward {
      in :>> port_item = confirm_soft_limit_exception.itm;
    }
    action forward_display_message : Forward { in :>> port_item = display_message.itm; }
    action forward_do_scan : Forward { in :>> port_item = do_scan.itm; }
    action forward_door_closed : Forward { in :>> port_item = door_closed.itm; }
    action forward_door_open : Forward { in :>> port_item = door_open.itm; }
    action forward_drug_not_in_library : Forward { in :>> port_item = drug_not_in_library.itm; }
    action forward_get_event_log : Forward { in :>> port_item = get_event_log.itm; }
    action forward_hard_limit_violated : Forward { in :>> port_item = hard_limit_violated.itm; }
    action forward_hw_detected_failure : Forward { in :>> port_item = hw_detected_failure.itm; }
    action forward_infusion_flow_rate : Forward { in :>> port_item = infusion_flow_rate.itm; }
    action forward_load_drug_library : Forward { in :>> port_item = load_drug_library.itm; }
    action forward_patient_button_request : Forward {
      in :>> port_item = patient_button_request.itm;
    }
    action forward_patient_request_not_too_soon : Forward {
      in :>> port_item = patient_request_not_too_soon.itm;
    }
    action forward_patient_request_too_soon : Forward {
      in :>> port_item = patient_request_too_soon.itm;
    }
    action forward_post_done : Forward { in :>> port_item = post_done.itm; }
    action forward_post_fail : Forward { in :>> port_item = post_fail.itm; }
    action forward_prescription : Forward { in :>> port_item = prescription.itm; }
    action forward_priming_failure : Forward { in :>> port_item = priming_failure.itm; }
    action forward_pump_at_KVO_rate : Forward { in :>> port_item = pump_at_KVO_rate.itm; }
    action forward_network_KVO_rate : Forward { in :>> port_item = network_KVO_rate.itm; }
    action forward_pumping_mode : Forward { in :>> port_item = pumping_mode.itm; }
    action forward_reject_soft_limit_exception : Forward {
      in :>> port_item = reject_soft_limit_exception.itm;
    }
    action forward_scan_done : Forward { in :>> port_item = scan_done.itm; }
    action forward_soft_limit_warning : Forward { in :>> port_item = soft_limit_warning.itm; }
    action forward_sound_type : Forward { in :>> port_item = sound_type.itm; }
    action forward_start_button_pressed : Forward { in :>> port_item = start_button_pressed.itm; }
    action forward_flush_button_pressed : Forward { in :>> port_item = flush_button_pressed.itm; }
    action forward_stop_button_pressed : Forward { in :>> port_item = stop_button_pressed.itm; }
    action forward_stop_pumping_completely : Forward {
      in :>> port_item = stop_pumping_completely.itm;
    }
    action forward_system_status : Forward { in :>> port_item = system_status.itm; }
    action forward_the_event_log : Forward { in :>> port_item = the_event_log.itm; }
    action forward_turn_off : Forward { in :>> port_item = turn_off.itm; }
    action forward_warning : Forward { in :>> port_item = warning.itm; }
  }

  #blackbox part def Operation_Thread_Group :> ThreadGroup {
    //from safety
    //                        alarm_inactivation: in data port iPCA_Types::Alarm_Signal;
    //--"On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused"
    port infusion_flow_rate : iPCA_Types::FlowRatePort { doc /* rate to pump */ }
    //drug library
    port door_open : BLESS_Types::'~BooleanPort';
    //security
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* extracted prescription from scan data */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    //boss thread
    port pumping_mode : iPCA_Types::PumpingModePort;
    port hw_detected_failure : '~EventPort';
    port stop_pumping_completely : '~EventPort' { doc /* stop the pump */ }
    port pump_at_KVO_rate : '~EventPort' { doc /* keep vein open */ }
    port network_KVO_rate : '~EventPort' { doc /* keep vein open, commanded over the network */ }
    port hard_limit_violated : EventPort {
      doc /* prescription exceeds hard limit in drug library */
    }
    //    drug_not_in_library: out event port;  --tell alarm thread null drug record returned
    //patient bolus
    port patient_button_request : '~EventPort' { doc /* patient pressed bolus button */ }
    port patient_request_not_too_soon : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : EventPort {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //control panel
    port cp_clinician_request_bolus : '~EventPort' {
      doc /* square bolus request from control panel */
    }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : '~EventPort' { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : '~EventPort' { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port confirm_soft_limit_exception : '~EventPort' { doc /* clinician confirmed prescription */ }
    port reject_soft_limit_exception : '~EventPort' { doc /* clinician rejected prescription */ }
    port soft_limit_warning : EventPort {
      doc /* prescription exceeds soft limit in drug library */
    }
    port at_max_drug_per_hour : EventPort { doc /* too much juice */ }
    port bolus_withheld : EventPort {
      doc /* a patient's bolus withheld, which would pass the hourly limit (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port no_drug_found : '~EventPort' {
      doc /* no drug found having the given drug code */
      @Assert{k=AssertKind::'assume'; f="<< NDF(DLS()) >>";}
    }
    //battery
    //    Using_Battery_Power: in data port Base_Types::Boolean
    //      {BLESS::Assertion=>"<<Battery_Current>0.0>>";};
    //remaining battery time estimated by assuming linear voltage delcine with stored energy
    //    Remaining_Battery_Time: in data port BLESS_Types::Time
    //      {BLESS::Assertion=>"<<RBT()>>";};
    //    low_battery_warning: in event port;
    //log events
    port do_scan : EventPort { doc /* tell scanner to scan */ }
    port scan_done : '~EventPort' { doc /* scan completed */ }
    //reservoir
    port authenticate_clinician : EventPort { doc /* do clinican authentication */ }
    port authenticate_patient : EventPort { doc /* do patient authentication */ }
    port authenticate_prescription : EventPort { doc /* do prescription authentication */ }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    port post_done : '~EventPort' { doc /* power-on self-test completed */ }
    port post_fail : '~EventPort' { doc /* power-on self-test failure */ }
    port door_closed : '~EventPort' { doc /* the drug door was closed */ }
    port turn_off : '~EventPort' { doc /* the "off" switch was pressed */ }
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* measured drug flow rate, from the upstream monitor (2026-12-30) */
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
    port low_reservoir : EventPort {
      doc /* little drug left (EC20, 2026-12-30) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : EventPort {
      doc /* (almost) no drug left (EC21, 2026-12-30) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
    port priming_failure : EventPort;
    port long_pause : EventPort {
      doc /* an authenticated clinician has done nothing for too long (RA(4), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    //pump mode
    port alarm : iPCA_Types::'~AlarmTypeEventPort' { doc /* alarm indication */ }
    port warning : iPCA_Types::'~WarningTypeEventPort' { doc /* warning indication */ }
    //to safety
    //    Near_Max_Drug_Per_Hour: out event port;  --maximum drug allowed (over time) during bolus
    //infusion
    port cp_bolus_duration : Physical_Types::'~MinuteEventPort' {
      doc /* set square bolus time from control panel, or from a clinician console over the network */
    }
    //    Rx: out event data port iPCA_Types::Prescription;  --prescription read from bar code or
    //RFID
    port system_status : iPCA_Types::StatusTypeEventPort;
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel and ICE console */
    }
    port sound_type : iPCA_Types::PcaSoundEventPort {
      doc /* sound to be made by control panel and ICE console */
    }
    //pump control
    port get_drug_record : iPCA_Types::DrugCodeEventPort {
      doc /* request drug record from library */
    }
    port the_drug_record : iPCA_Types::'~DrugRecordEventPort' {
      doc /* returned drug record, may be null value if drug code not in library */
    }
    //no library entry for given drug code
    port log_event : iPCA_Types::EventRecordEventPort;
    //annex EMV2 (error model, 9 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Operation_Thread_Group.i' :> Operation_Thread_Group {
    //boss thread decides use case 1
    part boss : iPCA_Boss::'Boss_Thread.i';
    //rate controller calculated pump rate
    part rate_controller : iPCA_Operation_Threads::'Rate_Controller.i';
    //prescription checker
    part prescription_checker : iPCA_Operation_Threads::'Prescription_Checker.i';
    //talks to ice_bus_adaptor in PCA_System.aadl
    //			network_thread: thread iPCA_Operation_Threads::Network_Interface_Thread.i;
    //overdose watcher
    part max_drug_watcher : iPCA_Operation_Threads::'Max_Drug_Per_Hour_Watcher.i';
    //checks whether last bolus was before minimum_time_between_bolus
    part patient_bolus_checker : iPCA_Operation_Threads::'Patient_Bolus_Checker.i';
    //authenticates a clinician who requests a bolus (added 2026-12-29)
    part bolus_authorizer : iPCA_Operation_Threads::'Clinician_Bolus_Authorizer.i';
    //authenticates again a clinician inactive during start-up (EC24, added 2026-12-30)
    part reauthenticator : iPCA_Operation_Threads::'Clinician_Reauthenticator.i';
    //calculates the volume left in the reservoir (added 2026-12-30)
    part reservoir_tracker : iPCA_Operation_Threads::'Reservoir_Volume_Tracker.i';
    //			patient_bolus_checker: thread iPCA_Operation_Threads::Patient_Bolus_Checker.no_mitigation;
    //status
    interface stat : EventDataConnectionOut connect rate_controller.system_status to system_status;
    //boss thread inputs
    interface pod : EventConnectionIn connect post_done to boss.post_done;
    interface pof : EventConnectionIn connect post_fail to boss.post_fail;
    interface stb : EventConnectionIn connect start_button_pressed to boss.start_button_pressed;
    interface flb : EventConnectionIn connect flush_button_pressed to boss.flush_button_pressed;
    interface sop : EventConnectionIn connect stop_button_pressed to boss.stop_button_pressed;
    interface scd : EventConnectionIn connect scan_done to boss.scan_done;
    interface baf : EventConnectionIn connect authentication_fail to boss.authentication_fail;
    interface baps : EventConnectionIn connect authentication_pass to boss.authentication_pass;
    interface bnd : EventConnectionIn connect no_drug_found to boss.drug_not_in_library;
    interface bthlv : EventConnection
        connect prescription_checker.hard_limit_violated to boss.hard_limit_violated;
    interface btcrx : EventConnectionIn
        connect confirm_soft_limit_exception to boss.confirm_soft_limit_exception;
    interface btrrx : EventConnectionIn
        connect reject_soft_limit_exception to boss.reject_soft_limit_exception;
    interface dc : EventConnectionIn connect door_closed to boss.door_closed;
    interface off : EventConnectionIn connect turn_off to boss.turn_off;
    //boss thread outputs
    interface ble : EventDataConnectionOut connect boss.log_event to log_event;
    interface btd : EventDataConnectionOut connect boss.display_message to display_message;
    interface bts : EventDataConnectionOut connect boss.sound_type to sound_type;
    interface bds : EventConnectionOut connect boss.do_scan to do_scan;
    interface bac : EventConnectionOut connect boss.authenticate_clinician to authenticate_clinician;
    interface bap : EventConnectionOut connect boss.authenticate_patient to authenticate_patient;
    interface barx : EventConnectionOut
        connect boss.authenticate_prescription to authenticate_prescription;
    interface bpr : EventConnection connect boss.begin_priming to rate_controller.begin_priming;
    interface epr : EventConnection connect boss.end_priming to rate_controller.end_priming;
    interface bfl : EventConnection connect boss.begin_flushing to rate_controller.begin_flushing;
    interface efl : EventConnection connect boss.end_flushing to rate_controller.end_flushing;
    interface pf : EventConnectionOut connect boss.priming_failure to priming_failure;
    interface bi : EventConnection connect boss.begin_infusion to rate_controller.begin_infusion;
    interface hi : EventConnection connect boss.halt_infusion to rate_controller.halt_infusion;
    interface crx : EventConnection
        connect boss.check_prescription to prescription_checker.check_prescription;
    //rate controller output
    interface pfr : DataConnectionOut
        connect rate_controller.infusion_flow_rate to infusion_flow_rate;
    interface pm : DataConnectionOut connect rate_controller.Pumping_Mode to pumping_mode;
    //patient bolus checker
    interface prb : EventConnectionIn
        connect patient_button_request to patient_bolus_checker.patient_button_request;
    interface rcprnts : EventConnection
        connect patient_bolus_checker.patient_request_not_too_soon to rate_controller.patient_request_not_too_soon;
    interface prnts : EventConnectionOut
        connect patient_bolus_checker.patient_request_not_too_soon to patient_request_not_too_soon;
    interface prts : EventConnectionOut
        connect patient_bolus_checker.patient_request_too_soon to patient_request_too_soon;
    //a bolus withheld for the hourly limit:  to the alarm thread, which warns
    interface bwh : EventConnectionOut
        connect patient_bolus_checker.bolus_withheld to bolus_withheld;
    //rate controller inputs
    interface spc : EventConnectionIn
        connect stop_pumping_completely to rate_controller.stop_pumping_completely;
    interface kvo : EventConnectionIn connect pump_at_KVO_rate to rate_controller.pump_at_KVO_rate;
    //the same to the boss (2026-12-31):  the start button does not then resume the infusion
    interface bkvo : EventConnectionIn connect pump_at_KVO_rate to boss.pump_at_KVO_rate;
    interface bspc : EventConnectionIn
        connect stop_pumping_completely to boss.stop_pumping_completely;
    interface nkvo : EventConnectionIn connect network_KVO_rate to rate_controller.network_KVO_rate;
    interface alm : EventDataConnectionIn connect alarm to rate_controller.alarm;
    interface war : EventDataConnectionIn connect warning to rate_controller.warning;
    interface dor : DataConnectionIn connect door_open to rate_controller.door_open;
    //from control panel to rate controller
    //(2026-12-29:  a request through the authorizer)
    interface crb : EventConnectionIn
        connect cp_clinician_request_bolus to bolus_authorizer.cp_clinician_request_bolus;
    interface crr : EventConnection
        connect bolus_authorizer.clinician_request_bolus to rate_controller.cp_clinician_request_bolus;
    interface bast : EventConnectionIn
        connect start_button_pressed to bolus_authorizer.start_button_pressed;
    interface basp : EventConnectionIn
        connect stop_button_pressed to bolus_authorizer.stop_button_pressed;
    interface bapm : DataConnection
        connect rate_controller.Pumping_Mode to bolus_authorizer.pumping_mode;
    interface bads : EventConnectionOut connect bolus_authorizer.do_scan to do_scan;
    interface basd : EventConnectionIn connect scan_done to bolus_authorizer.scan_done;
    interface baac : EventConnectionOut
        connect bolus_authorizer.authenticate_clinician to authenticate_clinician;
    interface baps_ : EventConnectionIn
        connect authentication_pass to bolus_authorizer.authentication_pass;
    interface bafl : EventConnectionIn
        connect authentication_fail to bolus_authorizer.authentication_fail;
    interface badm : EventDataConnectionOut
        connect bolus_authorizer.display_message to display_message;
    interface balp : EventConnectionOut connect bolus_authorizer.long_pause to long_pause;
    //the clinician inactive during start-up (EC24, 2026-12-30)
    interface bolp : EventConnectionOut connect boss.long_pause to long_pause;
    interface relp : EventConnection connect boss.long_pause to reauthenticator.long_pause;
    interface pclp : EventConnection connect boss.long_pause to prescription_checker.long_pause;
    interface reds : EventConnectionOut connect reauthenticator.do_scan to do_scan;
    interface resd : EventConnectionIn connect scan_done to reauthenticator.scan_done;
    interface reac : EventConnectionOut
        connect reauthenticator.authenticate_clinician to authenticate_clinician;
    interface reps : EventConnectionIn
        connect authentication_pass to reauthenticator.authentication_pass;
    interface refl : EventConnectionIn
        connect authentication_fail to reauthenticator.authentication_fail;
    interface redm : EventDataConnectionOut
        connect reauthenticator.display_message to display_message;
    //the volume left in the reservoir (2026-12-30):  low and empty, to the alarm thread and the boss
    interface ufr : DataConnectionIn
        connect upstream_flow_rate to reservoir_tracker.upstream_flow_rate;
    interface trx : DataConnectionIn connect prescription to reservoir_tracker.prescription;
    interface vln : DataConnection connect boss.vial_loaded to reservoir_tracker.vial_loaded;
    interface lrs : EventConnectionOut connect reservoir_tracker.low_reservoir to low_reservoir;
    interface ers : EventConnectionOut connect reservoir_tracker.empty_reservoir to empty_reservoir;
    interface blr : EventConnection connect reservoir_tracker.low_reservoir to boss.low_reservoir;
    interface ber : EventConnection
        connect reservoir_tracker.empty_reservoir to boss.empty_reservoir;
    //the maximum drug per hour (EC13, 2026-12-31), to the boss too
    connection bmx connect max_drug_watcher.at_max_drug_per_hour to boss.at_max_drug_per_hour;
    interface bdr : EventDataConnectionIn
        connect cp_bolus_duration to rate_controller.cp_bolus_duration;
    //a clinician's bolus refused:  to the control panel
    interface brf : EventConnectionOut connect rate_controller.bolus_refused to bolus_refused;
    //from boss thread to rate controller
    //    spf: port CP_Stop_Flow -> rate.CP_Stop_Flow;
    //    stf: port CP_Start_Flow -> rate.CP_Start_Flow;
    //    pri: port CP_Prime -> rate.CP_Prime;
    //to max drug per hour watcher
    //    pnm: port max_drug_watcher.Near_Max_Drug_Per_Hour ->
    //rate_controller.Near_Max_Drug_Per_Hour;
    //    mdw: port max_drug_watcher.Near_Max_Drug_Per_Hour -> Near_Max_Drug_Per_Hour;
    connection pom
        connect max_drug_watcher.at_max_drug_per_hour to rate_controller.at_max_drug_per_hour {
      //AADL:  port max_drug_watcher.at_max_drug_per_hour -> rate_controller.at_max_drug_per_hour
    }
    connection poc connect max_drug_watcher.at_max_drug_per_hour to at_max_drug_per_hour {
      //AADL:  port max_drug_watcher.at_max_drug_per_hour -> at_max_drug_per_hour
    }
    interface ifl : DataConnection
        connect rate_controller.infusion_flow_rate to max_drug_watcher.infusion_flow_rate;
    interface mdh : DataConnection
        connect prescription_checker.max_drug_per_hour to max_drug_watcher.max_drug_per_hour;
    //from prescription checker to rate_controller
    //    rok: port prescription_checker.prescription_okay -> rate_controller.prescription_okay;
    interface pbr : DataConnection
        connect prescription_checker.patient_bolus_rate to rate_controller.patient_bolus_rate;
    interface sbr : DataConnection
        connect prescription_checker.square_bolus_rate to rate_controller.square_bolus_rate;
    interface bar : DataConnection
        connect prescription_checker.basal_rate to rate_controller.basal_rate;
    interface vtb : DataConnection connect prescription_checker.vtbi to rate_controller.vtbi;
    interface mtbr : DataConnection
        connect prescription_checker.minimum_time_between_bolus to rate_controller.minimum_time_between_bolus;
    //from prescription checker to patient bolus checker
    interface mtbb : DataConnection
        connect prescription_checker.minimum_time_between_bolus to patient_bolus_checker.minimum_time_between_bolus;
    interface pvt : DataConnection
        connect prescription_checker.vtbi to patient_bolus_checker.vtbi;
    interface pmd : DataConnection
        connect prescription_checker.max_drug_per_hour to patient_bolus_checker.max_drug_per_hour;
    //from max drug per hour watcher to patient bolus checker
    interface dlh : DataConnection
        connect max_drug_watcher.drug_in_last_hour to patient_bolus_checker.drug_in_last_hour;
    //prescription checker inputs
    interface pcnd : EventConnectionIn
        connect no_drug_found to prescription_checker.drug_not_in_library;
    interface tdr : EventDataConnectionIn
        connect the_drug_record to prescription_checker.the_drug_record;
    interface cfrx : EventConnectionIn
        connect confirm_soft_limit_exception to prescription_checker.confirm_soft_limit_exception;
    interface rrx : EventConnectionIn
        connect reject_soft_limit_exception to prescription_checker.reject_soft_limit_exception;
    interface pcrx : DataConnectionIn connect prescription to prescription_checker.prescription;
    //prescription checker outputs
    interface slw : EventConnectionOut
        connect prescription_checker.soft_limit_warning to soft_limit_warning;
    interface hlv : EventConnectionOut
        connect prescription_checker.hard_limit_violated to hard_limit_violated;
    interface gdr : EventDataConnectionOut
        connect prescription_checker.get_drug_record to get_drug_record;
    interface rxok : EventConnection
        connect prescription_checker.prescription_okay to boss.prescription_okay;
    //					--control panel to network thread
    //			ai: port alarm_inactivation -> network_thread.alarm_inactivation;
    //			icpbd: port cp_bolus_duration -> network_thread.cp_bolus_duration;
    //			icrb: port cp_clinician_request_bolus -> network_thread.cp_clinician_request_bolus;
    //					--patient bolus checker to network thread
    //                        icprnts: port patient_bolus_checker.patient_request_not_too_soon ->
    //network_thread.patient_request_not_too_soon;
    //                        icprts: port patient_bolus_checker.patient_request_too_soon ->
    //network_thread.patient_request_too_soon;
    //					--prescription checker to network thread
    //			srxok: port prescription_checker.prescription_okay -> network_thread.prescription_okay;
    //			ssbr: port prescription_checker.square_bolus_rate -> network_thread.square_bolus_rate;
    //			spbr: port prescription_checker.patient_bolus_rate -> network_thread.patient_bolus_rate;
    //			scbr: port prescription_checker.basal_rate -> network_thread.basal_rate;
    //			svtbi: port prescription_checker.vtbi -> network_thread.vtbi;
    //					--rate controller to network thread
    //			sifr: port rate_controller.infusion_flow_rate -> network_thread.infusion_flow_rate;
    //					--max drug watcher to network thread
    //--    snmax: port max_drug_watcher.Near_Max_Drug_Per_Hour ->
    //network_thread.Near_Max_Drug_Per_Hour;
    //			somax: port max_drug_watcher.at_max_drug_per_hour -> network_thread.at_max_drug_per_hour;
    //					--safety to network thread
    //			ialrm: port Alarm -> network_thread.Alarm;
    //			iwarn: port Warning -> network_thread.Warning;
    //					--boss to network thread
    //			ibi: port boss.begin_infusion -> network_thread.begin_infusion;
    //			ihi: port boss.halt_infusion -> network_thread.halt_infusion;
    //					--fluid to network thread
    //			ido: port door_open -> network_thread.door_open;
    //					--hardware detected failure
    //			hdf: port hw_detected_failure -> rate_controller.hw_detected_failure;
    //			stp: port stop_pumping_completely -> rate_controller.stop_pumping_completely;
    //			ikvo: port pump_at_KVO_rate -> network_thread.pump_at_KVO_rate;
    //			ispc: port stop_pumping_completely -> network_thread.stop_pumping_completely;
    //			ihwdf: port hw_detected_failure -> network_thread.hw_detected_failure;
    //  annex EMV2X
    //  {**
    //  --the ui process is working when the ui thread is
    //  use types ErrorLibrary, iPCA_Error_Model;
    //  --when the ui thread fails, it stops
    //  use behavior iPCA_Error_Model::CompositeFailStop;
    //  --same error propagations as ui thread
    //  error propagations
    //    hw_detected_failure: in propagation {ItemOmission,ItemCommission};
    //    stop_pumping_completely: in propagation {ItemOmission,ItemCommission};
    //    pump_at_KVO_rate: in propagation {ItemOmission,ItemCommission};
    //    Alarm: in propagation {ItemOmission,ItemCommission,ValueError};
    //    Warning: in propagation {ItemOmission,ItemCommission,ValueError};
    //  --to safety
    //    Near_Max_Drug_Per_Hour: out propagation {ItemOmission,ItemCommission};  --maximum drug
    //allowed (over time) during bolus infusion
    //    hard_limit_violated: out propagation {ItemOmission,ItemCommission};  --prescription
    //exceeds hard limit in drug library
    //--    drug_not_in_library: out propagation {ItemOmission,ItemCommission};  --tell alarm thread
    //null drug record returned
    //  --actions
    //    patient_button_request: in propagation {ItemOmission,ItemCommission};  --patient pressed
    //bolus button
    //  --control panel
    //    cp_clinician_request_bolus: in propagation {ItemOmission,ItemCommission};   --square bolus
    //request from control panel
    //    cp_bolus_duration: in propagation {ItemOmission,ItemCommission,ValueError};  --set square
    //bolus time from control panel
    //--    Rx: out propagation {ItemOmission,ItemCommission,ValueError};   --prescription read from
    //bar code or RFID
    //    stop_button_pressed: in propagation {ItemOmission,ItemCommission};  --clinician pressed
    //"stop" button
    //    start_button_pressed: in propagation {ItemOmission,ItemCommission};  --clinician pressed
    //"start" button
    //--    CP_Prime: in propagation {ItemOmission,ItemCommission};  --clinician pressed "prime"
    //button
    //    confirm_soft_limit_exception: in propagation {ItemOmission,ItemCommission};  --clinician
    //confirmed prescription
    //    reject_soft_limit_exception: in propagation {ItemOmission,ItemCommission};   --clinician
    //rejected prescription
    //--    alarm_inactivation: in propagation {ItemOmission,ItemCommission,ValueError};
    //--"On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused"
    //    soft_limit_warning: out propagation {ItemOmission,ItemCommission};  --prescription exceeds
    //soft limit in drug library
    //    system_status: out propagation {ItemOmission,ItemCommission,ValueError};
    //    at_max_drug_per_hour: out propagation {ItemOmission,ItemCommission};  --too much juice
    //  --pump control
    //    infusion_flow_rate:  out propagation {ItemOmission,ItemCommission,ValueError};    --rate
    //to pump
    //--    Upstream_Flow_Rate: in data port iPCA_Types::Flow_Rate;
    //--    Downstream_Flow_Rate: in data port iPCA_Types::Flow_Rate;
    //  --drug library
    //    get_drug_record: not out propagation {CommonErrors};  --request drug record from library
    //    the_drug_record: in propagation {EarlyServiceTermination,ValueError}; --retruned drug
    //record, may be null value if drug code not in library
    //    no_drug_found: in propagation {ItemOmission};
    //  --battery
    //--    Using_Battery_Power: in propagation {ItemOmission,ItemCommission};
    //--      --remaining battery time estimated by assuming linear voltage delcine with stored
    //energy
    //--    Remaining_Battery_Time:  in propagation {ItemOmission,ItemCommission,ValueError};
    //--    low_battery_warning: in propagation {ItemOmission,ItemCommission};
    //  --log events
    //    log_event: out propagation {ItemOmission,ItemCommission,ValueError};
    //  --scanner
    //--    Scan_Data: in propagation {ItemOmission,ItemCommission,ValueError}; --data from scanner
    //  --reservoir
    //    door_open: in propagation {ItemOmission,ItemCommission};
    //  --security
    //--    encrypt : out propagation {ItemOmission,ItemCommission,ValueError};
    //--    decrypt: out propagation {ItemOmission,ItemCommission,ValueError};
    //--    sign: out propagation {ItemOmission,ItemCommission,ValueError};
    //--    verify : out propagation {ItemOmission,ItemCommission,ValueError};
    //--    verified : in propagation {ItemOmission,ItemCommission};
    //--    result :in propagation {ItemOmission,ItemCommission,ValueError};
    //  end propagations;
    //  composite error behavior
    //    states
    //    --any thread failed -> thread group failed
    //     [boss.failed or rate_controller.failed or prescription_checker.failed or
    //ice_thread.failed or max_drug_watcher.failed]->failed;
    //    --all threads working ->  thread group working
    //     [boss.working and rate_controller.working and prescription_checker.working and
    //ice_thread.working and max_drug_watcher.working]->working;
    //  end composite;
    //  **};  --end of EMV2
    interface hwdf : EventConnectionIn
        connect hw_detected_failure to rate_controller.hw_detected_failure;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm : Forward { in :>> port_item = alarm.itm; }
    action forward_at_max_drug_per_hour : Forward { in :>> port_item = at_max_drug_per_hour.itm; }
    action forward_bolus_refused : Forward { in :>> port_item = bolus_refused.itm; }
    action forward_bolus_withheld : Forward { in :>> port_item = bolus_withheld.itm; }
    action forward_long_pause : Forward { in :>> port_item = long_pause.itm; }
    action forward_upstream_flow_rate : Forward { in :>> port_item = upstream_flow_rate.itm; }
    action forward_low_reservoir : Forward { in :>> port_item = low_reservoir.itm; }
    action forward_empty_reservoir : Forward { in :>> port_item = empty_reservoir.itm; }
    action forward_authenticate_clinician : Forward {
      in :>> port_item = authenticate_clinician.itm;
    }
    action forward_authenticate_patient : Forward { in :>> port_item = authenticate_patient.itm; }
    action forward_authenticate_prescription : Forward {
      in :>> port_item = authenticate_prescription.itm;
    }
    action forward_authentication_fail : Forward { in :>> port_item = authentication_fail.itm; }
    action forward_authentication_pass : Forward { in :>> port_item = authentication_pass.itm; }
    action forward_confirm_soft_limit_exception : Forward {
      in :>> port_item = confirm_soft_limit_exception.itm;
    }
    action forward_cp_bolus_duration : Forward { in :>> port_item = cp_bolus_duration.itm; }
    action forward_cp_clinician_request_bolus : Forward {
      in :>> port_item = cp_clinician_request_bolus.itm;
    }
    action forward_display_message : Forward { in :>> port_item = display_message.itm; }
    action forward_do_scan : Forward { in :>> port_item = do_scan.itm; }
    action forward_door_closed : Forward { in :>> port_item = door_closed.itm; }
    action forward_door_open : Forward { in :>> port_item = door_open.itm; }
    action forward_get_drug_record : Forward { in :>> port_item = get_drug_record.itm; }
    action forward_hard_limit_violated : Forward { in :>> port_item = hard_limit_violated.itm; }
    action forward_hw_detected_failure : Forward { in :>> port_item = hw_detected_failure.itm; }
    action forward_infusion_flow_rate : Forward { in :>> port_item = infusion_flow_rate.itm; }
    action forward_log_event : Forward { in :>> port_item = log_event.itm; }
    action forward_no_drug_found : Forward { in :>> port_item = no_drug_found.itm; }
    action forward_patient_button_request : Forward {
      in :>> port_item = patient_button_request.itm;
    }
    action forward_patient_request_not_too_soon : Forward {
      in :>> port_item = patient_request_not_too_soon.itm;
    }
    action forward_patient_request_too_soon : Forward {
      in :>> port_item = patient_request_too_soon.itm;
    }
    action forward_post_done : Forward { in :>> port_item = post_done.itm; }
    action forward_post_fail : Forward { in :>> port_item = post_fail.itm; }
    action forward_prescription : Forward { in :>> port_item = prescription.itm; }
    action forward_priming_failure : Forward { in :>> port_item = priming_failure.itm; }
    action forward_pump_at_KVO_rate : Forward { in :>> port_item = pump_at_KVO_rate.itm; }
    action forward_network_KVO_rate : Forward { in :>> port_item = network_KVO_rate.itm; }
    action forward_pumping_mode : Forward { in :>> port_item = pumping_mode.itm; }
    action forward_reject_soft_limit_exception : Forward {
      in :>> port_item = reject_soft_limit_exception.itm;
    }
    action forward_scan_done : Forward { in :>> port_item = scan_done.itm; }
    action forward_soft_limit_warning : Forward { in :>> port_item = soft_limit_warning.itm; }
    action forward_sound_type : Forward { in :>> port_item = sound_type.itm; }
    action forward_start_button_pressed : Forward { in :>> port_item = start_button_pressed.itm; }
    action forward_flush_button_pressed : Forward { in :>> port_item = flush_button_pressed.itm; }
    action forward_stop_button_pressed : Forward { in :>> port_item = stop_button_pressed.itm; }
    action forward_stop_pumping_completely : Forward {
      in :>> port_item = stop_pumping_completely.itm;
    }
    action forward_system_status : Forward { in :>> port_item = system_status.itm; }
    action forward_the_drug_record : Forward { in :>> port_item = the_drug_record.itm; }
    action forward_turn_off : Forward { in :>> port_item = turn_off.itm; }
    action forward_warning : Forward { in :>> port_item = warning.itm; }
  }

  // stores events
  #blackbox part def Event_Logger_Thread :> Thread {
    //record an event in the log
    port get_event_log : '~EventPort' { doc /* put out event log next period */ }
    //      {BLESS::Assertion=>"<<the_event_log=EVENT_LOG>>";};
    //log output
    port log_event : iPCA_Types::'~EventRecordEventPort' {
      @Assert{k=AssertKind::value; f="<< log_eventValue : := "+
        "I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>";}
    }
    //ask for the whole event log
    port the_event_log : iPCA_Types::EventLogEventPort {
      doc /* output event log */
      @Assert{k=AssertKind::guaranty; f="<< forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are "+
        "I[[the_event_log::itm::value::records,now]]#(k) = "+
        "I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k) >>";
        doc /* the last event_count events received, in order */}
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    @Assert{n="AXIOM_NEXT"; f="<< AXIOM_NEXT : : I[[Event_Logger_Thread::pending,now]] = true implies "+
      "I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + "+
      "valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) "+
        "= I[[Event_Logger_Thread::an_event,now]] >>";}
    @Assert{n="ELT"; f="<< ELT : c~Nat : forall k~Nat in 1 .. c are "+
      "I[[Event_Logger_Thread::log,now]]#(k) = "+
      "I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k) >>";
      doc /* the first c records are the c events received after those overwritten */}
    @Assert{n="ELT_NEXT"; f="<< ELT_NEXT : c~Nat : forall k~Nat in 1 .. c are "+
      "I[[Event_Logger_Thread::log,now]]#(k) = "+
      "I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + 1 + k) >>";
      doc /* so they are, one more being overwritten than overwritten has counted yet */}
    @Assert{k=AssertKind::'assume'; f="<< AXIOM_NEXT() >>";
      doc /* the ghost event log's records are every event received, in order:  one received and not
        * yet added to log is the next after those overwritten and those in log.  (2026-12-29:
        * BLESS's axioms, that the ghost's records are log's at every instant, and its
        * event_count-th the new event record, made ELT true by assumption.) */}
    @Assert{k=AssertKind::invariant; n="INV_ELT"; f="<< INV_ELT : : "+
      "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >>";}

    // BLESS variables
    attribute log : iPCA_Types::EventRecord[0..1500] ordered nonunique {
      doc /* data structure holding event log:  the records of an EventLog */ }
    attribute event_count : Natural := 0 { doc /* count of events in log */ }
    attribute overwritten : Natural := 0 {
      doc /* count of events overwritten, all older than those in log (2026-12-29) */ }
    attribute pending : Boolean := false {
      doc /* an_event was received, and is not in log yet (2026-12-29) */ }
    attribute an_event : iPCA_Types::EventRecord { doc /* event record received */ }
  }

  //this represents the device implementation that stores & retrieves fault indications
  //must add hardware faults
  #whitebox part def 'Event_Logger_Thread.i' :> Event_Logger_Thread {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Event_Logger_Thread_States : StateMachine {
      doc
      /*
       * Changes from Event_Logger_Thread.i's BLESS annex:  the state machine is in the
       * implementation, where the AADL has the annex (2026-12-18), its variables the thread type's
       * attributes;  log is an EventLog's records;  BLESS's log[event_count] := an_event,
       * an_event goes at the end of log (KerML's sequence (log, an_event)), then event_count is
       * incremented;  reading or writing an event data port assigns its item's value;  initial
       * state start is powerOn, done is done_.
       * A full log (Event_Log_Size records) overwrites its oldest (2026-12-29, R5.6.0(6)):  it
       * drops its first record and adds the new one at the end, (tail(log), an_event).  BLESS's
       * went on past the end of its array.
       */
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< "+
          "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
          "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
          "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
          "I[[Event_Logger_Thread::pending,now]] = false >>";} }
      state run : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< "+
          "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
          "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
          "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
          "I[[Event_Logger_Thread::pending,now]] = false >>";} }
      state received : ExecutionState {  /* an event record to add (2026-12-29) */
        @Assert{k=AssertKind::stateAssertion; f="<< "+
          "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
          "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
          "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
          "I[[Event_Logger_Thread::pending,now]] = true >>";} }
      state done_ : FinalState;  /* BLESS done */

      entry; then powerOn;

      transition elt0 : Transition
        first powerOn
        then run;

      transition elt1 : DispatchTransition  // receive an event record
        first run
        if Arrived(log_event)
        do action {
          first start;
          then accept AadlEvent via log_event {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "log_event@now >>";} }
          then assign an_event := log_event.itm.value {
            @Assert{k=AssertKind::pre; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>";}
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::an_event,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>";} }
          then assign pending := true {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = true >>";} }
          then done;
        }
        then received;

      transition append : Transition  // the log has room:  put event record into array, increment count
        first received
        if event_count < props.Event_Log_Size
        do action {
          first start;
          then assign log := (log, an_event) {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>";} }
          then assign pending := false {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";} }
          then assign event_count := event_count + 1 {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";} }
          then done;
        }
        then run;

      transition overwrite : Transition  // the log is full:  drop its oldest record, add the new one
        first received
        if event_count == props.Event_Log_Size
        do action {
          first start;
          then assign log := (tail(log), an_event) {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>";} }
          then assign pending := false {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";} }
          then assign overwritten := overwritten + 1 {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";} }
          then done;
        }
        then run;

      transition elt2 : DispatchTransition  // put out event log
        first run
        if Arrived(get_event_log)
        do action {
          first start;
          then accept AadlEvent via get_event_log {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false and "+
              "get_event_log@now >>";} }
          then assign the_event_log.itm.value := new iPCA_Types::EventLog(log) {
            @Assert{k=AssertKind::pre; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";}
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false and "+
              "(forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are "+
              "I[[the_event_log::itm::value::records,now]]#(k) = "+
              "I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)) >>";} }
          then send the_event_log.itm via the_event_log {
            @Assert{k=AssertKind::post; f="<< "+
              "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
              "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
              "valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and "+
              "I[[Event_Logger_Thread::pending,now]] = false >>";} }
          then done;
        }
        then run;
    }
    //annex EMV2 (error model, 36 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //functional representation of a scannar that will be bound to an actual device:
  //iPCA_Hardware::Scanner.i;
  #blackbox part def Scanner_Function :> Abstract {
    port do_scan : '~EventPort' { doc /* tell scanner to scan */ }
    port scan_done : EventPort { doc /* scan completed */ }
    port scan_data : iPCA_Types::ScanDataEventPort { doc /* data from scanner */ }
    //annex EMV2 (error model, 14 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Scanner_Function.i' :> Scanner_Function;

  //package
}
