//iPCA_Safety.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Safety.aadl
package iPCA_Safety_Subsystem {
  doc
  /*
   * iPCA_Safety_Subsystem.aadl
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;
  //flag renames data BLESS_Types::Boolean;

  //generic safety subsystem
  //error model properties
  //    PCA_Error_Model,
  //    Base_Types,	--predeclared AADL data types
  //BLESS property types
  //platform safety subsystem
  //pca pump properties
  //package holding types used only by this PCA pump model
  //main architecture package
  //  PFT renames data PCA_Types::Pump_Fault_Type;
  #blackbox part def iPCA_Safety :> Safety::Safety {
    // SFS (2026-12-16):  from_power and from_operation conjugated, as Safety::Safety's and
    // PCA_Alarm_Process's are;  AADL (iPCA_Safety.aadl) refines them without inverse of
    port from_power : iPCA_Feature_Groups::'~Power_to_Safety_iPCA' :>> from_power {
      doc /* HT */
    }
    port to_peripherals : iPCA_Feature_Groups::Safety_Peripherals_iPCA :>> to_peripherals {
      doc /* HT */
    }
    //brl 5/17/2020
    port from_operation : iPCA_Feature_Groups::'~Operation_Safety_iPCA' :>> from_operation {
      doc /* HT */
    }
    //Classifier_Substitution_Rule => Type_Extension;  //HT
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port alarm : iPCA_Feature_Groups::Alarm_iPCA :>> alarm;
  }

  #whitebox part def 'iPCA_Safety.i' :> iPCA_Safety, Safety::'Safety.i' {
    //use generic LED, fault logger, and error detector, for now
    part alarm_process : 'PCA_Alarm_Process.i' :>> alarm_process;  // detects hazardous conditions
    part error_detect : iPCA_Hardware::'iPCA_Error_Detector.i' :>> error_detect;
    interface ap_halt : EventConnectionOut connect alarm_process.halt to halt;
    //annex EMV2 (error model, 8 lines) omitted:  AADL++ has no error model annex
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> fo : iPCA_Feature_Groups::'~Operation_Safety_iPCA_ConnectionOut'
        connect alarm_process.from_operation to from_operation;
    interface :>> hwed : iPCA_Feature_Groups::'~Operation_Safety_iPCA_ConnectionOut'
        connect error_detect.to_operation to from_operation;
    interface :>> po : iPCA_Feature_Groups::'~Power_to_Safety_iPCA_ConnectionOut'
        connect alarm_process.from_power to from_power;
    interface :>> sa : iPCA_Feature_Groups::Alarm_iPCA_ConnectionOut
        connect alarm_process.send_alarm to alarm;
    interface :>> tp : iPCA_Feature_Groups::Safety_Peripherals_iPCA_ConnectionOut
        connect alarm_process.to_peripherals to to_peripherals;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_from_operation_Pumping_Mode : Forward {
      in :>> port_item = from_operation.Pumping_Mode.itm;
    }
    action forward_from_operation_at_max_drug_per_hour : Forward {
      in :>> port_item = from_operation.at_max_drug_per_hour.itm;
    }
    action forward_from_operation_bolus_withheld : Forward {
      in :>> port_item = from_operation.bolus_withheld.itm;
    }
    action forward_from_operation_cp_reset_alarm : Forward {
      in :>> port_item = from_operation.cp_reset_alarm.itm;
    }
    action forward_from_operation_drug_not_in_library : Forward {
      in :>> port_item = from_operation.drug_not_in_library.itm;
    }
    action forward_from_operation_hard_limit_violated : Forward {
      in :>> port_item = from_operation.hard_limit_violated.itm;
    }
    action forward_from_operation_infusion_flow_rate : Forward {
      in :>> port_item = from_operation.infusion_flow_rate.itm;
    }
    action forward_from_operation_priming_failure : Forward {
      in :>> port_item = from_operation.priming_failure.itm;
    }
    action forward_from_operation_security_fault : Forward {
      in :>> port_item = from_operation.security_fault.itm;
    }
    action forward_to_peripherals_bubble : Forward {
      in :>> port_item = to_peripherals.bubble.itm;
    }
    action forward_to_peripherals_door_open : Forward {
      in :>> port_item = to_peripherals.door_open.itm;
    }
    action forward_to_peripherals_downstream_flow_rate : Forward {
      in :>> port_item = to_peripherals.downstream_flow_rate.itm;
    }
    action forward_to_peripherals_downstream_occlusion : Forward {
      in :>> port_item = to_peripherals.downstream_occlusion.itm;
    }
    action forward_to_peripherals_empty_reservoir : Forward {
      in :>> port_item = to_peripherals.empty_reservoir.itm;
    }
    action forward_to_peripherals_low_reservoir : Forward {
      in :>> port_item = to_peripherals.low_reservoir.itm;
    }
    action forward_to_peripherals_pump_too_hot : Forward {
      in :>> port_item = to_peripherals.pump_too_hot.itm;
    }
    action forward_to_peripherals_upstream_flow_rate : Forward {
      in :>> port_item = to_peripherals.upstream_flow_rate.itm;
    }
    action forward_to_peripherals_upstream_occlusion : Forward {
      in :>> port_item = to_peripherals.upstream_occlusion.itm;
    }
    action forward_from_power_defective_btty : Forward {
      in :>> port_item = from_power.defective_btty.itm;
    }
    action forward_from_power_low_battery_warning : Forward {
      in :>> port_item = from_power.low_battery_warning.itm;
    }
    action forward_from_power_voltage_oor : Forward {
      in :>> port_item = from_power.voltage_oor.itm;
    }
    action forward_from_operation_Halt : Forward { in :>> port_item = from_operation.Halt.itm; }
    action forward_from_operation_hw_detected_failure : Forward {
      in :>> port_item = from_operation.hw_detected_failure.itm;
    }
    action forward_from_operation_post_done : Forward {
      in :>> port_item = from_operation.post_done.itm;
    }
    action forward_from_operation_post_fail : Forward {
      in :>> port_item = from_operation.post_fail.itm;
    }
    action forward_from_operation_pump_at_KVO_rate : Forward {
      in :>> port_item = from_operation.pump_at_KVO_rate.itm;
    }
  }

  #blackbox part def PCA_Alarm_Process :> Safety::Alarm_Process {
    port halt : EventPort;
    port to_peripherals : iPCA_Feature_Groups::Safety_Peripherals_iPCA :>> to_peripherals;
    //communicate with sensors/actuators
    //brl 5/17/2020
    port from_operation : iPCA_Feature_Groups::'~Operation_Safety_iPCA' :>> from_operation {
      doc /* HT */
    }
    port from_power : iPCA_Feature_Groups::'~Power_to_Safety_iPCA' :>> from_power;
    //communicate with power subsystem
    // use report_hazard without refinement
    //          report_hazard : out event data port Error_Indication.software;       --record hazard
    //detected by software
    port send_alarm : iPCA_Feature_Groups::Alarm_iPCA :>> send_alarm {
      doc /* alarm or warning for clinician */
    }
    port report_hazard : iPCA_Types::FaultRecordEventPort :>> report_hazard;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'PCA_Alarm_Process.i' :> PCA_Alarm_Process {
    part alarm_thr : 'Alarm_Thread.i';
    part flow_rate : 'Flow_Rate_Checker.i';
    //alarms
    interface alr : EventDataConnectionOut connect alarm_thr.alarm to send_alarm.alarm {
      //AADL:  port alarm_thr.alarm -> send_alarm.alarm
    }
    interface war : EventDataConnectionOut connect alarm_thr.warning to send_alarm.warning {
      //AADL:  port alarm_thr.warning -> send_alarm.warning
    }
    interface spc : EventConnectionOut connect alarm_thr.stop_pumping_completely to halt;
    //directives to operation
    //brl 5/17/2020
    interface pkvo : EventConnectionOut
        connect alarm_thr.pump_at_KVO_rate to from_operation.pump_at_KVO_rate {
      //AADL:  port alarm_thr.pump_at_KVO_rate -> to_operation.pump_at_KVO_rate
    }
    //warning from operation
    interface mdw : EventConnectionIn
        connect from_operation.at_max_drug_per_hour to alarm_thr.max_dose_warning {
      //AADL:  port from_operation.at_max_drug_per_hour -> alarm_thr.max_dose_warning
    }
    interface bwh : EventConnectionIn
        connect from_operation.bolus_withheld to alarm_thr.bolus_withheld;
    interface hlv : EventConnectionIn
        connect from_operation.hard_limit_violated to alarm_thr.hard_limit_violation {
      //AADL:  port from_operation.hard_limit_violated -> alarm_thr.hard_limit_violation
    }
    //errors from fluid subsystem
    interface er : EventConnectionIn
        connect to_peripherals.empty_reservoir to alarm_thr.empty_res {
      //AADL:  port from_peripherals.Empty_Reservoir -> alarm_thr.empty_res
    }
    interface lr : EventConnectionIn connect to_peripherals.low_reservoir to alarm_thr.low_res {
      //AADL:  port from_peripherals.Low_Reservoir -> alarm_thr.low_res
    }
    interface ph : EventConnectionIn connect to_peripherals.pump_too_hot to alarm_thr.pump_hpt {
      //AADL:  port from_peripherals.Pump_Too_Hot -> alarm_thr.pump_hpt
    }
    interface uso : EventConnectionIn
        connect to_peripherals.upstream_occlusion to alarm_thr.upstream_occlusion {
      //AADL:  port from_peripherals.upstream_occlusion -> alarm_thr.upstream_occlusion
    }
    interface dso : EventConnectionIn
        connect to_peripherals.downstream_occlusion to alarm_thr.downstream_occlusion {
      //AADL:  port from_peripherals.downstream_occlusion -> alarm_thr.downstream_occlusion
    }
    interface bub : EventConnectionIn connect to_peripherals.bubble to alarm_thr.bubble {
      //AADL:  port from_peripherals.bubble -> alarm_thr.bubble
    }
    //errors from operation
    interface pf : EventConnectionIn
        connect from_operation.priming_failure to alarm_thr.priming_failure {
      //AADL:  port from_operation.priming_failure -> alarm_thr.priming_failure
    }
    interface dnl : EventConnectionIn
        connect from_operation.drug_not_in_library to alarm_thr.drug_not_in_library {
      //AADL:  port from_operation.drug_not_in_library -> alarm_thr.drug_not_in_library
    }
    //electrical
    interface db : EventConnectionIn connect from_power.defective_btty to alarm_thr.defective_btty {
      //AADL:  port from_power.defective_btty -> alarm_thr.defective_btty
    }
    interface lb : EventConnectionIn
        connect from_power.low_battery_warning to alarm_thr.low_battery_warning {
      //AADL:  port from_power.low_battery_warning -> alarm_thr.low_battery_warning
    }
    interface voo : EventConnectionIn connect from_power.voltage_oor to alarm_thr.voltage_oor {
      //AADL:  port from_power.voltage_oor -> alarm_thr.voltage_oor
    }
    //log faults
    interface lf : EventDataConnectionOut connect alarm_thr.log_fault to report_hazard;
    //flow rate check
    interface ifr : DataConnectionIn
        connect from_operation.infusion_flow_rate to flow_rate.infusion_flow_rate {
      //AADL:  port from_operation.infusion_flow_rate -> flow_rate.infusion_flow_rate
    }
    interface ufr : DataConnectionIn
        connect to_peripherals.upstream_flow_rate to flow_rate.upstream_flow_rate {
      //AADL:  port from_peripherals.Upstream_Flow_Rate -> flow_rate.Upstream_Flow_Rate
    }
    interface dfr : DataConnectionIn
        connect to_peripherals.downstream_flow_rate to flow_rate.downstream_flow_rate {
      //AADL:  port from_peripherals.Downstream_Flow_Rate -> flow_rate.Downstream_Flow_Rate
    }
    interface baso : EventConnection
        connect flow_rate.basal_overinfusion to alarm_thr.basal_overinfusion;
    interface bolo : EventConnection
        connect flow_rate.bolus_overinfusion to alarm_thr.bolus_overinfusion;
    interface sbo : EventConnection
        connect flow_rate.square_bolus_overinfusion to alarm_thr.square_bolus_overinfusion;
    interface basu : EventConnection
        connect flow_rate.basal_underinfusion to alarm_thr.basal_underinfusion;
    interface bolu : EventConnection
        connect flow_rate.bolus_underinfusion to alarm_thr.bolus_underinfusion;
    interface sbu : EventConnection
        connect flow_rate.square_bolus_underinfusion to alarm_thr.square_bolus_underinfusion;
    interface pr : DataConnectionIn connect from_operation.Pumping_Mode to flow_rate.pumping_mode {
      //AADL:  port from_operation.Pumping_Mode -> flow_rate.Pumping_Mode
    }
    interface doo : DataConnectionIn connect to_peripherals.door_open to alarm_thr.door_open {
      //AADL:  port from_peripherals.door_open -> alarm_thr.door_open
    }
    //control panel
    interface cpra : EventConnectionIn
        connect from_operation.cp_reset_alarm to alarm_thr.cp_reset_alarm {
      //AADL:  port from_operation.cp_reset_alarm -> alarm_thr.cp_reset_alarm
    }
    //security
    interface secf : EventConnectionIn
        connect from_operation.security_fault to alarm_thr.security_fault {
      //AADL:  port from_operation.security_fault -> alarm_thr.security_fault
    }
    //the alarm process is working if the alarm thread is working
    interface aiat : DataConnectionIn connect alarm_inactivation to alarm_thr.alarm_inactivation;
    interface pmat : DataConnectionIn
        connect peripheral_malfunction to alarm_thr.peripheral_malfunction;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm_inactivation : Forward { in :>> port_item = alarm_inactivation.itm; }
    action forward_from_operation_Pumping_Mode : Forward {
      in :>> port_item = from_operation.Pumping_Mode.itm;
    }
    action forward_from_operation_at_max_drug_per_hour : Forward {
      in :>> port_item = from_operation.at_max_drug_per_hour.itm;
    }
    action forward_from_operation_bolus_withheld : Forward {
      in :>> port_item = from_operation.bolus_withheld.itm;
    }
    action forward_from_operation_cp_reset_alarm : Forward {
      in :>> port_item = from_operation.cp_reset_alarm.itm;
    }
    action forward_from_operation_drug_not_in_library : Forward {
      in :>> port_item = from_operation.drug_not_in_library.itm;
    }
    action forward_from_operation_hard_limit_violated : Forward {
      in :>> port_item = from_operation.hard_limit_violated.itm;
    }
    action forward_from_operation_infusion_flow_rate : Forward {
      in :>> port_item = from_operation.infusion_flow_rate.itm;
    }
    action forward_from_operation_priming_failure : Forward {
      in :>> port_item = from_operation.priming_failure.itm;
    }
    action forward_from_operation_security_fault : Forward {
      in :>> port_item = from_operation.security_fault.itm;
    }
    action forward_to_peripherals_bubble : Forward {
      in :>> port_item = to_peripherals.bubble.itm;
    }
    action forward_to_peripherals_door_open : Forward {
      in :>> port_item = to_peripherals.door_open.itm;
    }
    action forward_to_peripherals_downstream_flow_rate : Forward {
      in :>> port_item = to_peripherals.downstream_flow_rate.itm;
    }
    action forward_to_peripherals_downstream_occlusion : Forward {
      in :>> port_item = to_peripherals.downstream_occlusion.itm;
    }
    action forward_to_peripherals_empty_reservoir : Forward {
      in :>> port_item = to_peripherals.empty_reservoir.itm;
    }
    action forward_to_peripherals_low_reservoir : Forward {
      in :>> port_item = to_peripherals.low_reservoir.itm;
    }
    action forward_to_peripherals_pump_too_hot : Forward {
      in :>> port_item = to_peripherals.pump_too_hot.itm;
    }
    action forward_to_peripherals_upstream_flow_rate : Forward {
      in :>> port_item = to_peripherals.upstream_flow_rate.itm;
    }
    action forward_to_peripherals_upstream_occlusion : Forward {
      in :>> port_item = to_peripherals.upstream_occlusion.itm;
    }
    action forward_from_power_defective_btty : Forward {
      in :>> port_item = from_power.defective_btty.itm;
    }
    action forward_from_power_low_battery_warning : Forward {
      in :>> port_item = from_power.low_battery_warning.itm;
    }
    action forward_from_power_voltage_oor : Forward {
      in :>> port_item = from_power.voltage_oor.itm;
    }
    action forward_halt : Forward { in :>> port_item = halt.itm; }
    action forward_peripheral_malfunction : Forward {
      in :>> port_item = peripheral_malfunction.itm;
    }
    action forward_report_hazard : Forward { in :>> port_item = report_hazard.itm; }
    action forward_send_alarm_alarm : Forward { in :>> port_item = send_alarm.alarm.itm; }
    action forward_send_alarm_warning : Forward { in :>> port_item = send_alarm.warning.itm; }
    action forward_from_operation_pump_at_KVO_rate : Forward {
      in :>> port_item = from_operation.pump_at_KVO_rate.itm;
    }
  }

  //R5.4.0(1) issue alarms and warnings
  //R5.4.0(8) pump overheated alarm
  //R5.4.1(1) priority
  //R5.4.1(2) alarm pump rate
  //R6.2.0(3) air-in-line alarm
  //R6.2.0(4) upstream occlusion alarm
  //R6.2.0(5) downstream occlusion alarm
  //R6.2.0(6) occlusion alarm
  //R6.2.0(7) empty-reservoir alarm
  //R6.4.0(6) unmasked faults
  #blackbox part def Alarm_Thread :> Thread {
    //alarms to control panel
    port alarm : iPCA_Types::AlarmTypeEventPort {
      doc /* alarm to control panel */
      @Assert{k=AssertKind::value; f="<< alarmValue : := ALARM_TYPE() >>";}
    }
    //reference Assertion enumeration
    port warning : iPCA_Types::WarningTypeEventPort {
      doc /* warning to control panel */
      @Assert{k=AssertKind::value; f="<< warningValue : := WARNING_TYPE() >>";}
    }
    //reference Assertion enumeration
    //directives to Rate_Controller
    port stop_pumping_completely : EventPort {
      doc /* tell infusion thread to stop the pump */
      @Assert{k=AssertKind::guaranty; f="<< STOP_PUMP() >>";}
    }
    //conditions to stop pumping
    port pump_at_KVO_rate : EventPort {
      doc /* tell infusion thread to keep vein open */
      @Assert{k=AssertKind::guaranty; f="<< PUMP_KVO() >>";}
    }
    //conditions to pump at KVO rate
    //from Max_Drug_Per_Hour_Watcher
    port max_dose_warning : '~EventPort' {
      doc /* maximum drug allowed (over time) during bolus infusion */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true >>";}
    }
    //from Prescription_Checker
    port hard_limit_violation : '~EventPort' {
      doc /* prescription exceeds hard limit in drug library */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true "+
        ">>";}
    }
    //from Fluid
    port empty_res : '~EventPort' {
      doc /* no drug left */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
    port low_res : '~EventPort' {
      doc /* little drug left */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port pump_hpt : '~EventPort' {
      doc /* pump over temperature */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true >>";}
    }
    port upstream_occlusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true >>";}
    }
    port downstream_occlusion : '~EventPort' {
      doc /* blockage between pump and patient */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true "+
        ">>";}
    }
    port bubble : '~EventPort' {
      doc /* air in line */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::AIR_IN_LINE,now]] = true >>";
        doc /* not in BLESS, whose Alarm_Thread.i does not read the port */}
    }
    port alarm_inactivation : BLESS_Types::'~BooleanPort' { doc /* user suspends alarms */ }
    port peripheral_malfunction : BLESS_Types::'~BooleanPort' {
      doc /* peripheral detected malfunction */
    }
    //NEED TO ADD door_open TO BLESS STATE MACHINE
    port door_open : BLESS_Types::'~BooleanPort' {
      doc /* reservoir door is open */
      @Assert{k=AssertKind::value; f="<< door_openValue : := I[[iPCA_Assertions::DOOR_OPEN,now]] >>";
        doc /* BLESS <<DOOR_OPEN>> on a data port:  its value is DOOR_OPEN (not that the door
          * is open) */}
    }
    //from Boss
    port priming_failure : '~EventPort' {
      doc /* priming failure indication */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";}
    }
    port cp_reset_alarm : '~EventPort' {
      doc /* control panel reset alarm(s) */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::NO_ALARM,now]] = true and "+
        "I[[iPCA_Assertions::NO_WARNING,now]] = true >>";}
    }
    //from Drug_Library
    port drug_not_in_library : '~EventPort' {
      doc /* null drug record returned from drug library */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true "+
        ">>";}
    }
    //from power_control
    port defective_btty : '~EventPort' {
      doc /* dead battery */
      @Assert{k=AssertKind::'assume'; f="<< BTTY_FAIL() >>";}
    }
    port low_battery_warning : '~EventPort' {
      doc /* little battery energy left */
      @Assert{k=AssertKind::'assume'; f="<< LOW_BATTERY() >>";}
    }
    port voltage_oor : '~EventPort' {
      doc /* power supply voltage out-of-range */
      @Assert{k=AssertKind::'assume'; f="<< VOLTAGE_OOR() >>";}
    }
    //from flow rate checker
    port basal_overinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port bolus_overinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port square_bolus_overinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port basal_underinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true "+
        ">>";}
    }
    port bolus_underinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true "+
        ">>";}
    }
    port square_bolus_underinfusion : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = "+
        "true >>";}
    }
    //from Patient_Bolus_Checker
    port bolus_withheld : '~EventPort' {
      doc /* a patient's bolus withheld, which would pass the hourly limit (2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    //from security
    port security_fault : '~EventPort';
    //from control_panel
    //    Input_Needed: in event port
    //       {BLESS::Assertion=>"<<INPUT_NEEDED>>";};
    //    Long_Pause: in event port
    //       {BLESS::Assertion=>"<<LONG_PAUSE>>";};
    //log faults
    port log_fault : iPCA_Types::FaultRecordEventPort {
      //BLESS::Value => "<< returns fault_record := [fault_record : alarm=>currentAlarm
      //warning=>currentWarning occurrence_time=>now] >>"
    }
    port quit : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    // BLESS variables
    attribute currentAlarm : iPCA_Types::AlarmType := iPCA_Types::AlarmType::No_Alarm;
    attribute currentWarning : iPCA_Types::WarningType := iPCA_Types::WarningType::No_Warning;
    attribute faultRecord : iPCA_Types::FaultRecord;
  }

  #whitebox part def 'Alarm_Thread.i' :> Alarm_Thread {
    state Alarm_Thread_States : StateMachine {
      doc
      /*
       * Changes from Alarm_Thread.i's BLESS annex:  the state machine is in the implementation,
       * where the AADL has the annex (2026-12-18), its variables the thread type's attributes;  an
       * output to an event data port (alarm!(alarms'No_Alarm)) assigns its item's value, then
       * sends it;  BLESS's concurrent outputs (&) are sequential;  reset, from seven states, is
       * one transition from each, reset_<state>;  quit is quit_normal, as the port it dispatches
       * on is named quit;  initial state start is powerOn, done is done_;  the outlines' <<true>>
       * are left out (there is no formula true), as are the log_fault! outputs BLESS commented
       * out.  A formula writes an enumeration literal as SysML names it, AlarmType::No_Alarm (Lean
       * SFS.enumItem).
       *
       * Added, not in BLESS (2026-12-28):  what the ports for occlusions, air in line, over- and
       * under-infusion call for (R5.4.1(2)'s pump rates), which no BLESS transition reads:  uso,
       * dso and bub stop the pump, baso, bolo and sbo infuse at the KVO rate, basu, bolu and sbu
       * warn, with the states they lead to and their resets.  And from each state whose alarm or
       * warning has not stopped the pump (low, max_dose, hard_limit, prime_fail, btty,
       * over_infusing, under_infusing), each condition that must stop it does:  er_, ph_, d_, uso_,
       * dso_ and bub_ low, max, hard, prime, btty, over, under (er_low:  EC20, then EC21).
       *
       * Added (2026-12-29, R4.2.0(5)):  bw, the maximum dose warning of a patient's bolus withheld,
       * which the pump goes on infusing after at its rate:  it does not ask for the KVO rate, and
       * the thread stays in normal, for in a state of its own it would hear neither the limit
       * reached (md) nor an over-infusion.  currentWarning stays No_Warning:  a bolus withheld is
       * an event, not a condition that goes on.  reset_normal clears the warning.
       */
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true and "+
          "I[[iPCA_Assertions::NO_WARNING,now]] = true >>";} }
      state normal : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::No_Warning >>";} }
      state max_dose : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::at_max_drug_per_hour >>";} }
      state hard_limit : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::hard_limit_violated >>";} }
      state empty : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::Empty_Reservoir >>";} }
      state low : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::Low_Reservoir >>";} }
      state prime_fail : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::Priming_Failure >>";} }
      state pump_hot : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::Pump_Overheated >>";} }
      state btty : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::Low_Battery >>";} }
      state occluded : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::upstream_occlusion or I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::downstream_occlusion >>";} }
      state air : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::Air_In_Line >>";} }
      state over_infusing : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::square_bolus_overinfusion >>";} }
      state under_infusing : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::square_bolus_underinfusion >>";} }
      state done_ : FinalState;  /* BLESS done */

      entry; then powerOn;

      transition go : Transition  // initial transition
        first powerOn
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then fork concurrently;
            then alarm_out;
            then warning_out;
          action alarm_out {
            first start;
            then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
              @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                "AlarmType::No_Alarm >>";} }
            then send alarm.itm via alarm;
            then done;
          }
          action warning_out {
            first start;
            then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
              @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                "WarningType::No_Warning >>";} }
            then send warning.itm via warning;
            then done;
          }
          first alarm_out then joined;
          first warning_out then joined;
          join joined;
          then done;
        }
        then normal;

      transition md : DispatchTransition  // maximum dose warning; stop infusion
        first normal
        if Arrived(max_dose_warning)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via max_dose_warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and max_dose_warning@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then kvo;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::at_max_drug_per_hour >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::at_max_drug_per_hour >>";} }
              then send warning.itm via warning;
              then done;
            }
            action kvo {
              first start;
              then send new AadlEvent() via pump_at_KVO_rate;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first kvo then joined;
            join joined;
            then done;
          }
          then done;
        }
        then max_dose;

      transition bw : DispatchTransition  // bolus withheld; warn, at the current rate (added)
        first normal
        if Arrived(bolus_withheld)
        do action {
          first start;
          then accept AadlEvent via bolus_withheld {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and bolus_withheld@now >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and I[[warning::itm::value,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then send warning.itm via warning;
          then done;
        }
        then normal;

      transition reset_normal : DispatchTransition  // clear the warning of a bolus withheld (added)
        first normal
        if Arrived(cp_reset_alarm)
        do action {
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and cp_reset_alarm@now >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and I[[warning::itm::value,now]] = "+
              "WarningType::No_Warning >>";} }
          then send warning.itm via warning;
          then done;
        }
        then normal;

      transition hlv : DispatchTransition  // hard limit violated; prevent infusion
        first normal
        if Arrived(hard_limit_violation)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via hard_limit_violation {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and hard_limit_violation@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::hard_limit_violated >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::hard_limit_violated;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::hard_limit_violated >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then hard_limit;

      transition er : DispatchTransition  // empty reservoir; stop infusion
        first normal
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition er_low : DispatchTransition  // empty reservoir, in low; stop (added)
        first low
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition lr : DispatchTransition  // low reservoir; just warning
        first normal
        if Arrived(low_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via low_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and low_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::Low_Reservoir >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::Low_Reservoir;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::Low_Reservoir >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then low;

      transition pf : DispatchTransition  // priming failure
        first normal
        if Arrived(priming_failure)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via priming_failure {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and priming_failure@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::Priming_Failure >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::Priming_Failure;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::Priming_Failure >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then prime_fail;

      transition ph : DispatchTransition  // pump too hot
        first normal
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d : DispatchTransition  // battery problem
        first normal
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition btlo : DispatchTransition  // battery low
        first normal
        if Arrived(low_battery_warning)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via low_battery_warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and low_battery_warning@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then kvo;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Low_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Low_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Low_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action kvo {
              first start;
              then send new AadlEvent() via pump_at_KVO_rate;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first kvo then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso : DispatchTransition  // upstream occlusion; stop infusion (added)
        first normal
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso : DispatchTransition  // downstream occlusion; stop infusion (added)
        first normal
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub : DispatchTransition  // air in line; stop infusion (added)
        first normal
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition baso : DispatchTransition  // basal over-infusion; infuse at KVO rate (added)
        first normal
        if Arrived(basal_overinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via basal_overinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and basal_overinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then kvo;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::basal_overinfusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::basal_overinfusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action kvo {
              first start;
              then send new AadlEvent() via pump_at_KVO_rate;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first kvo then joined;
            join joined;
            then done;
          }
          then done;
        }
        then over_infusing;

      transition bolo : DispatchTransition  // bolus over-infusion; infuse at KVO rate (added)
        first normal
        if Arrived(bolus_overinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bolus_overinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and bolus_overinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then kvo;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::bolus_overinfusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::bolus_overinfusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action kvo {
              first start;
              then send new AadlEvent() via pump_at_KVO_rate;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first kvo then joined;
            join joined;
            then done;
          }
          then done;
        }
        then over_infusing;

      transition sbo : DispatchTransition  // square bolus over-infusion; infuse at KVO rate (added)
        first normal
        if Arrived(square_bolus_overinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via square_bolus_overinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and square_bolus_overinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then kvo;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::square_bolus_overinfusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::square_bolus_overinfusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action kvo {
              first start;
              then send new AadlEvent() via pump_at_KVO_rate;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first kvo then joined;
            join joined;
            then done;
          }
          then done;
        }
        then over_infusing;

      transition basu : DispatchTransition  // basal under-infusion; just warning (added)
        first normal
        if Arrived(basal_underinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via basal_underinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and basal_underinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::basal_underinfusion >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::basal_underinfusion;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::basal_underinfusion >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then under_infusing;

      transition bolu : DispatchTransition  // bolus under-infusion; just warning (added)
        first normal
        if Arrived(bolus_underinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bolus_underinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and bolus_underinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::bolus_underinfusion >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::bolus_underinfusion >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then under_infusing;

      transition sbu : DispatchTransition  // square bolus under-infusion; just warning (added)
        first normal
        if Arrived(square_bolus_underinfusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via square_bolus_underinfusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and square_bolus_underinfusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::square_bolus_underinfusion >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::square_bolus_underinfusion >>";} }
              then send warning.itm via warning;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then under_infusing;

      transition ph_low : DispatchTransition  // pump too hot, in low; stop (added)
        first low
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_low : DispatchTransition  // defective battery, in low; stop (added)
        first low
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_low : DispatchTransition  // upstream occlusion, in low; stop (added)
        first low
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_low : DispatchTransition  // downstream occlusion, in low; stop (added)
        first low
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_low : DispatchTransition  // air in line, in low; stop (added)
        first low
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_max : DispatchTransition  // empty reservoir, in max_dose; stop (added)
        first max_dose
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_max : DispatchTransition  // pump too hot, in max_dose; stop (added)
        first max_dose
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_max : DispatchTransition  // defective battery, in max_dose; stop (added)
        first max_dose
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_max : DispatchTransition  // upstream occlusion, in max_dose; stop (added)
        first max_dose
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_max : DispatchTransition  // downstream occlusion, in max_dose; stop (added)
        first max_dose
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_max : DispatchTransition  // air in line, in max_dose; stop (added)
        first max_dose
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_hard : DispatchTransition  // empty reservoir, in hard_limit; stop (added)
        first hard_limit
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_hard : DispatchTransition  // pump too hot, in hard_limit; stop (added)
        first hard_limit
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_hard : DispatchTransition  // defective battery, in hard_limit; stop (added)
        first hard_limit
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_hard : DispatchTransition  // upstream occlusion, in hard_limit; stop (added)
        first hard_limit
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_hard : DispatchTransition  // downstream occlusion, in hard_limit; stop (added)
        first hard_limit
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_hard : DispatchTransition  // air in line, in hard_limit; stop (added)
        first hard_limit
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_prime : DispatchTransition  // empty reservoir, in prime_fail; stop (added)
        first prime_fail
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_prime : DispatchTransition  // pump too hot, in prime_fail; stop (added)
        first prime_fail
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_prime : DispatchTransition  // defective battery, in prime_fail; stop (added)
        first prime_fail
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_prime : DispatchTransition  // upstream occlusion, in prime_fail; stop (added)
        first prime_fail
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_prime : DispatchTransition  // downstream occlusion, in prime_fail; stop (added)
        first prime_fail
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_prime : DispatchTransition  // air in line, in prime_fail; stop (added)
        first prime_fail
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_btty : DispatchTransition  // empty reservoir, in btty; stop (added)
        first btty
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_btty : DispatchTransition  // pump too hot, in btty; stop (added)
        first btty
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_btty : DispatchTransition  // defective battery, in btty; stop (added)
        first btty
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_btty : DispatchTransition  // upstream occlusion, in btty; stop (added)
        first btty
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_btty : DispatchTransition  // downstream occlusion, in btty; stop (added)
        first btty
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_btty : DispatchTransition  // air in line, in btty; stop (added)
        first btty
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_over : DispatchTransition  // empty reservoir, in over_infusing; stop (added)
        first over_infusing
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_over : DispatchTransition  // pump too hot, in over_infusing; stop (added)
        first over_infusing
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_over : DispatchTransition  // defective battery, in over_infusing; stop (added)
        first over_infusing
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_over : DispatchTransition  // upstream occlusion, in over_infusing; stop (added)
        first over_infusing
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_over : DispatchTransition  // downstream occlusion, in over_infusing; stop (added)
        first over_infusing
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_over : DispatchTransition  // air in line, in over_infusing; stop (added)
        first over_infusing
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition er_under : DispatchTransition  // empty reservoir, in under_infusing; stop (added)
        first under_infusing
        if Arrived(empty_res)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and empty_res@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Empty_Reservoir >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Empty_Reservoir >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then empty;

      transition ph_under : DispatchTransition  // pump too hot, in under_infusing; stop (added)
        first under_infusing
        if Arrived(pump_hpt)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and pump_hpt@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Pump_Overheated >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Pump_Overheated >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then pump_hot;

      transition d_under : DispatchTransition  // defective battery, in under_infusing; stop (added)
        first under_infusing
        if Arrived(defective_btty)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and defective_btty@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Defective_Battery >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then btty;

      transition uso_under : DispatchTransition  // upstream occlusion, in under_infusing; stop (added)
        first under_infusing
        if Arrived(upstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and upstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::upstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::upstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition dso_under : DispatchTransition  // downstream occlusion, in under_infusing; stop (added)
        first under_infusing
        if Arrived(downstream_occlusion)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and downstream_occlusion@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::downstream_occlusion >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::downstream_occlusion >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then occluded;

      transition bub_under : DispatchTransition  // air in line, in under_infusing; stop (added)
        first under_infusing
        if Arrived(bubble)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and bubble@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then alarm_var;
              then alarm_out;
              then stop;
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Air_In_Line >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::Air_In_Line >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            action stop {
              first start;
              then send new AadlEvent() via stop_pumping_completely;
              then done;
            }
            first alarm_var then joined;
            first alarm_out then joined;
            first stop then joined;
            join joined;
            then done;
          }
          then done;
        }
        then air;

      transition reset_max_dose : DispatchTransition  // clear alarm and warning (BLESS reset)
        first max_dose
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_hard_limit : DispatchTransition  // clear alarm and warning (BLESS reset)
        first hard_limit
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_empty : DispatchTransition  // clear alarm and warning (BLESS reset)
        first empty
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Empty_Reservoir and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_low : DispatchTransition  // clear alarm and warning (BLESS reset)
        first low
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_prime_fail : DispatchTransition  // clear alarm and warning (BLESS reset)
        first prime_fail
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_pump_hot : DispatchTransition  // clear alarm and warning (BLESS reset)
        first pump_hot
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Pump_Overheated and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_btty : DispatchTransition  // clear alarm and warning (BLESS reset)
        first btty
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery) and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_occluded : DispatchTransition  // clear alarm and warning
        first occluded
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::upstream_occlusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::downstream_occlusion) and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_air : DispatchTransition  // clear alarm and warning
        first air
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Air_In_Line and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_over_infusing : DispatchTransition  // clear alarm and warning
        first over_infusing
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::square_bolus_overinfusion) and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition reset_under_infusing : DispatchTransition  // clear alarm and warning
        first under_infusing
        if Arrived(cp_reset_alarm)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via cp_reset_alarm {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::square_bolus_underinfusion) and cp_reset_alarm@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then warning_var;
              then warning_out;
              then alarm_var;
              then alarm_out;
            action warning_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::No_Warning >>";}
              first start;
              then assign currentWarning := iPCA_Types::WarningType::No_Warning;
              then done;
            }
            action warning_out {
              first start;
              then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                  "WarningType::No_Warning >>";} }
              then send warning.itm via warning;
              then done;
            }
            action alarm_var {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::No_Alarm >>";}
              first start;
              then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
              then done;
            }
            action alarm_out {
              first start;
              then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                  "AlarmType::No_Alarm >>";} }
              then send alarm.itm via alarm;
              then done;
            }
            first warning_var then joined;
            first warning_out then joined;
            first alarm_var then joined;
            first alarm_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then normal;

      transition quit_normal : DispatchTransition  // BLESS quit
        first normal
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning and quit@now >>";} }
          then done;
        }
        then done_;
    }
    //annex EMV2 (error model, 104 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //R5.4.0(2) basal over-infusion alarm
  //R5.4.0(3) basal under-infusion warning
  //R5.4.0(4) bolus over-infusion alarm
  //R5.4.0(5) bolus under-infusion warning
  //R5.4.0(6) square bolus over-infusion alarm
  //R5.4.0(7) square bolus under-infusion warning
  //check for flow rate errors
  #blackbox part def Flow_Rate_Checker :> Thread {
    //flow information
    port infusion_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* intended */
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
    }
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort' { doc /* measured */ }
    port downstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* measured */
      @Assert{k=AssertKind::value; f="<< downstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>";}
    }
    port pumping_mode : iPCA_Types::'~PumpingModePort' {
      doc /* off,KVO,patient-bolus,priming,clinician-bolus */
      @Assert{k=AssertKind::value; f="<< pumping_modeValue : := PUMPING_MODE() >>";}
    }
    //errors detected
    port basal_overinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port bolus_overinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port square_bolus_overinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true "+
        ">>";}
    }
    port basal_underinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true "+
        ">>";}
    }
    port bolus_underinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true "+
        ">>";}
    }
    port square_bolus_underinfusion : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = "+
        "true >>";}
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Periodic);
    attribute :>> Period = iPCA_Properties::PCA_Period;
    attribute period_s : Domain::DurationInSeconds = iPCA_Properties::PCA_Period_s { doc /* Period, in seconds */ }
  }

  #whitebox part def 'Flow_Rate_Checker.i' :> Flow_Rate_Checker {
    doc
    /*
     * The checker compares the flow measured downstream of the pump, to the patient, with the rate
     * commanded, every PCA_Period (5 ms), and tells Alarm_Thread of over- and under-infusion
     * (R5.4.0(2) .. (7), EC7, EC8).  The AADL has no BLESS annex for it (a good opportunity to
     * write and prove one);  this one is SFS's (2026-12-29), after Max_Drug_Per_Hour_Watcher's:
     *   - it is out of tolerance when it differs from the setting by more than
     *     Commanded_Drug_Flow_Rate_Tolerance, 0.5 ml/hr;  the sensors' own tolerance, 0.1, is not
     *     added, so a flow just within its tolerance may be taken for one just out of it;
     *   - it counts for how many samples on end the flow has been over tolerance (num_over), or
     *     under it (num_under), and the mode and setting have been the same (num_settled);  a
     *     sample back in tolerance, or a change of mode or setting, starts the count again;
     *   - it reports a flow out of tolerance for more than 5 minutes (basal), 10 s (a patient's
     *     bolus) or 1 minute (a clinician's bolus):  a count of n samples spans n - 1 periods;
     *   - it reports at once a free flow, over twice the setting and over tolerance, and a stopped
     *     flow, one the sensor can't tell from none, when the setting is one it can (over 0.2 ml/hr);
     *     but not within Flow_Settling_Periods, 1 s, of a change of mode or setting, for the flow
     *     takes time to follow:  from a bolus to the basal rate it would look like free flow;
     *     (Its guards compare a difference with 0 because PO.lean takes a constant alone on one
     *     side, printed 1 / 36000000000, for a natural number, 0);
     *   - it reports at each period the fault lasts, not only the first:  Alarm_Thread takes it
     *     up when it is back in normal;
     *   - it checks the flow only in the three modes the Requirements name, not at the KVO rate,
     *     priming or stopped;  it does not read upstream_flow_rate.
     * d in its assertions is how many periods ago the latest sample was taken:  1 from the dispatch
     * until this period's is counted, 0 after.
     */
    #Ghost attribute MEASURED : iPCA_Types::FlowRate = downstream_flow_rate.itm.value;
    #Ghost attribute SETTING : iPCA_Types::FlowRate = infusion_flow_rate.itm.value;
    #Ghost attribute MODE : iPCA_Types::PumpingMode = pumping_mode.itm.value;

    @Assert{n="SAME"; f="<< SAME : k,d~Nat : forall s~Nat are s < k implies "+
      "((I[[Flow_Rate_Checker::MODE,now]])^(-(s + d)) = I[[Flow_Rate_Checker::last_mode,now]] "+
      "and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + d)) = "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]])) >>";
      doc /* the k latest samples have the same mode and setting, last_mode and last_setting */}
    @Assert{n="OVER"; f="<< OVER : k,d~Nat : SAME(k, d) and (forall s~Nat are s < k implies "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + d)) > "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
      "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>";
      doc /* and the flow is over tolerance in each */}
    @Assert{n="UNDER"; f="<< UNDER : k,d~Nat : SAME(k, d) and (forall s~Nat are s < k implies "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + d)) < "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
      "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>";
      doc /* and the flow is under tolerance in each */}
    @Assert{n="SETTLED"; f="<< SETTLED : d~Nat : "+
      "SAME(valNat(I[[Flow_Rate_Checker::num_settled,now]]), d) and "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off or not "+
      "SAME(valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1, d)) >>";
      doc /* num_settled counts all the latest samples of the same mode and setting, but for Off, for which
        * there may be more (before the first) */}
    @Assert{n="OVERS"; f="<< OVERS : d~Nat : OVER(valNat(I[[Flow_Rate_Checker::num_over,now]]), d) "+
      "and not OVER(valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1, d) >>";
      doc /* num_over counts all the latest samples over tolerance */}
    @Assert{n="UNDERS"; f="<< UNDERS : d~Nat : "+
      "UNDER(valNat(I[[Flow_Rate_Checker::num_under,now]]), d) and not "+
      "UNDER(valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1, d) >>";
      doc /* num_under counts all the latest samples under tolerance */}
    @Assert{n="COUNTS"; f="<< COUNTS : d~Nat : SETTLED(d) and OVERS(d) and UNDERS(d) >>";
      doc /* the three counts are right, the latest sample d periods ago */}
    @Assert{n="CURRENT"; f="<< CURRENT : : I[[Flow_Rate_Checker::MODE,now]] = "+
      "I[[Flow_Rate_Checker::last_mode,now]] and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) >>";
      doc /* last_mode and last_setting are those at this dispatch */}
    @Assert{n="CHANGED"; f="<< CHANGED : : not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = "+
      "I[[Flow_Rate_Checker::MODE,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) "+
      "= realOf(I[[Flow_Rate_Checker::SETTING,now]])) >>";
      doc /* the mode or the setting is not that of a period ago */}
    @Assert{n="STEADY"; f="<< STEADY : : "+
      "SAME(valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1, 0) >>";
      doc /* the mode and setting have been the same for the settling time */}
    @Assert{n="OVER_FLOW"; f="<< OVER_FLOW : n~Nat : OVER(n + 2, 0) or (STEADY() and "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
      "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) and "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
      "valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])) >>";
      doc /* over tolerance for more than n periods (n + 2 samples span n + 1), or in free flow */}
    @Assert{n="UNDER_FLOW"; f="<< UNDER_FLOW : n~Nat : UNDER(n + 2, 0) or (STEADY() and "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= "+
      "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) and "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) > "+
      "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2) >>";
      doc /* under tolerance for more than n periods, or stopped */}
    @Assert{k=AssertKind::'assume'; n="BASAL_OVER"; f="<< BASAL_OVER : : "+
      "(I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal and "+
      "OVER_FLOW(valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]))) >>";
      doc /* what the ghost BASAL_OVER_INFUSION is */}
    @Assert{k=AssertKind::'assume'; n="BASAL_UNDER"; f="<< BASAL_UNDER : : "+
      "(I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal and "+
      "UNDER_FLOW(valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]))) >>";
      doc /* what the ghost BASAL_UNDER_INFUSION is */}
    @Assert{k=AssertKind::'assume'; n="BOLUS_OVER"; f="<< BOLUS_OVER : : "+
      "(I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus and "+
      "OVER_FLOW(valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))) >>";
      doc /* what the ghost BOLUS_OVER_INFUSION is */}
    @Assert{k=AssertKind::'assume'; n="BOLUS_UNDER"; f="<< BOLUS_UNDER : : "+
      "(I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus and "+
      "UNDER_FLOW(valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))) >>";
      doc /* what the ghost BOLUS_UNDER_INFUSION is */}
    @Assert{k=AssertKind::'assume'; n="SQUARE_OVER"; f="<< SQUARE_OVER : : "+
      "(I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus and "+
      "OVER_FLOW(valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))) >>";
      doc /* what the ghost SQUARE_OVER_INFUSION is */}
    @Assert{k=AssertKind::'assume'; n="SQUARE_UNDER"; f="<< SQUARE_UNDER : : "+
      "(I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true) iff "+
      "(I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus and "+
      "UNDER_FLOW(valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))) >>";
      doc /* what the ghost SQUARE_UNDER_INFUSION is */}
    @Assert{n="NO_FAULT"; f="<< NO_FAULT : : not "+
      "(I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) and not "+
      "(I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) and not "+
      "(I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true) and not "+
      "(I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) and not "+
      "(I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true) and not "+
      "(I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true) >>";
      doc /* there is no over- or under-infusion to report */}

    attribute last_mode : iPCA_Types::PumpingMode := iPCA_Types::PumpingMode::Off {
      doc /* the latest sample's mode */ }
    attribute last_setting : iPCA_Types::FlowRate := 0.0 [SI::mL/SI::h] {
      doc /* the latest sample's setting */ }
    attribute num_settled : Natural := 1 { doc /* how many samples on end had that mode and setting */ }
    attribute num_over : Natural := 0 { doc /* how many of them on end were over tolerance */ }
    attribute num_under : Natural := 0 { doc /* how many of them on end were under tolerance */ }

    state Flow_Rate_CheckerStates : StateMachine {
      state powerOn : InitialState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Flow_Rate_Checker::last_mode,now]] = "+
          "PumpingMode::Off and realOf(I[[Flow_Rate_Checker::last_setting,now]]) = 0 and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 1 and "+
          "valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and "+
          "valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and "+
          "(I[[Flow_Rate_Checker::MODE,now]])^0 = PumpingMode::Off and "+
          "(realOf(I[[Flow_Rate_Checker::SETTING,now]]))^0 = 0 and "+
          "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 = 0 >>";
          doc /* before operation starts, the pump is off and nothing flows */} }
      state checking : CompleteState {  /* wait for the next period */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>";} }
      state compare : ExecutionState {  /* the mode and setting, with the last sample's */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(1) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>";} }
      state count : ExecutionState {  /* the flow, with its setting */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(1) and CURRENT() >>";} }
      state judge : ExecutionState {  /* by mode */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>";} }
      state judge_basal : ExecutionState {  /* too long out of tolerance, free or stopped? */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and "+
          "I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal >>";} }
      state judge_bolus : ExecutionState {  /* too long out of tolerance, free or stopped? */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and "+
          "I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus >>";} }
      state judge_square_bolus : ExecutionState {  /* too long out of tolerance, free or stopped? */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and "+
          "I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus >>";} }
      state no_fault : ExecutionState {  /* nothing to report */
        @Assert{k=AssertKind::stateAssertion; f="<< COUNTS(0) and "+
          "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>";} }

      entry; then powerOn;

      transition begin : Transition
        first powerOn
        then checking;

      transition each_period : DispatchTransition
        first checking
        if Elapsed(transitionLinkSource, period_s)
        then compare;

      transition same : Transition
        first compare
        if pumping_mode.itm.value == last_mode and infusion_flow_rate.itm.value == last_setting
        then count;

      transition changed : Transition  // a new mode or setting:  count again from this sample
        first compare
        if pumping_mode.itm.value != last_mode or infusion_flow_rate.itm.value != last_setting
        do action {
          first start;
          then assign num_settled := 0 {
            @Assert{k=AssertKind::post; f="<< CHANGED() and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 >>";} }
          then assign num_over := 0 {
            @Assert{k=AssertKind::post; f="<< CHANGED() and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and "+
              "valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 >>";} }
          then assign num_under := 0 {
            @Assert{k=AssertKind::post; f="<< CHANGED() and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and "+
              "valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and "+
              "valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 >>";} }
          then assign last_mode := pumping_mode.itm.value {
            @Assert{k=AssertKind::post; f="<< CHANGED() and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and "+
              "valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and "+
              "valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and "+
              "I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]] >>";} }
          then assign last_setting := infusion_flow_rate.itm.value;
          then done;
        }
        then count;

      transition too_much : Transition  // the flow is over tolerance
        first count
        if downstream_flow_rate.itm.value >
          last_setting + iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>";} }
          then assign num_over := num_over + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>";} }
          then assign num_under := 0;
          then done;
        }
        then judge;

      transition too_little : Transition  // the flow is under tolerance
        first count
        if downstream_flow_rate.itm.value <
          last_setting - iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>";} }
          then assign num_over := 0 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>";} }
          then assign num_under := num_under + 1;
          then done;
        }
        then judge;

      transition in_tolerance : Transition  // the flow is in tolerance
        first count
        if downstream_flow_rate.itm.value <=
          last_setting + iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance and
          downstream_flow_rate.itm.value >=
          last_setting - iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) and not "+
              "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_over := 0 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) and not "+
              "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_under := 0;
          then done;
        }
        then judge;

      transition is_basal : Transition
        first judge
        if last_mode == iPCA_Types::PumpingMode::Basal
        then judge_basal;

      transition is_bolus : Transition
        first judge
        if last_mode == iPCA_Types::PumpingMode::Patient_Bolus
        then judge_bolus;

      transition is_square_bolus : Transition
        first judge
        if last_mode == iPCA_Types::PumpingMode::Clinician_Bolus
        then judge_square_bolus;

      transition unchecked : Transition  // off, KVO or priming
        first judge
        if last_mode != iPCA_Types::PumpingMode::Basal and
          last_mode != iPCA_Types::PumpingMode::Patient_Bolus and
          last_mode != iPCA_Types::PumpingMode::Clinician_Bolus
        then no_fault;

      transition basal_over : Transition
        first judge_basal
        if num_over > iPCA_Properties::Basal_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and num_over > 0 and
          downstream_flow_rate.itm.value > last_setting * iPCA_Properties::Free_Flow_Factor)
        do action {
          first start;
          then send new AadlEvent() via basal_overinfusion;
          then done;
        }
        then checking;

      transition basal_under : Transition
        first judge_basal
        if num_under > iPCA_Properties::Basal_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and downstream_flow_rate.itm.value -
            iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 >
            0.0 [SI::mL/SI::h])
        do action {
          first start;
          then send new AadlEvent() via basal_underinfusion;
          then done;
        }
        then checking;

      transition basal_well : Transition
        first judge_basal
        if num_over <= iPCA_Properties::Basal_Flow_Periods + 1 and
          num_under <= iPCA_Properties::Basal_Flow_Periods + 1 and
          (num_settled <= iPCA_Properties::Flow_Settling_Periods or
            ((num_over == 0 or downstream_flow_rate.itm.value <= last_setting * iPCA_Properties::Free_Flow_Factor) and
              (downstream_flow_rate.itm.value -
                  iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 <=
                  0.0 [SI::mL/SI::h])))
        then no_fault;

      transition bolus_over : Transition
        first judge_bolus
        if num_over > iPCA_Properties::Patient_Bolus_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and num_over > 0 and
          downstream_flow_rate.itm.value > last_setting * iPCA_Properties::Free_Flow_Factor)
        do action {
          first start;
          then send new AadlEvent() via bolus_overinfusion;
          then done;
        }
        then checking;

      transition bolus_under : Transition
        first judge_bolus
        if num_under > iPCA_Properties::Patient_Bolus_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and downstream_flow_rate.itm.value -
            iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 >
            0.0 [SI::mL/SI::h])
        do action {
          first start;
          then send new AadlEvent() via bolus_underinfusion;
          then done;
        }
        then checking;

      transition bolus_well : Transition
        first judge_bolus
        if num_over <= iPCA_Properties::Patient_Bolus_Flow_Periods + 1 and
          num_under <= iPCA_Properties::Patient_Bolus_Flow_Periods + 1 and
          (num_settled <= iPCA_Properties::Flow_Settling_Periods or
            ((num_over == 0 or downstream_flow_rate.itm.value <= last_setting * iPCA_Properties::Free_Flow_Factor) and
              (downstream_flow_rate.itm.value -
                  iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 <=
                  0.0 [SI::mL/SI::h])))
        then no_fault;

      transition square_bolus_over : Transition
        first judge_square_bolus
        if num_over > iPCA_Properties::Clinician_Bolus_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and num_over > 0 and
          downstream_flow_rate.itm.value > last_setting * iPCA_Properties::Free_Flow_Factor)
        do action {
          first start;
          then send new AadlEvent() via square_bolus_overinfusion;
          then done;
        }
        then checking;

      transition square_bolus_under : Transition
        first judge_square_bolus
        if num_under > iPCA_Properties::Clinician_Bolus_Flow_Periods + 1 or
          (num_settled > iPCA_Properties::Flow_Settling_Periods and downstream_flow_rate.itm.value -
            iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 >
            0.0 [SI::mL/SI::h])
        do action {
          first start;
          then send new AadlEvent() via square_bolus_underinfusion;
          then done;
        }
        then checking;

      transition square_bolus_well : Transition
        first judge_square_bolus
        if num_over <= iPCA_Properties::Clinician_Bolus_Flow_Periods + 1 and
          num_under <= iPCA_Properties::Clinician_Bolus_Flow_Periods + 1 and
          (num_settled <= iPCA_Properties::Flow_Settling_Periods or
            ((num_over == 0 or downstream_flow_rate.itm.value <= last_setting * iPCA_Properties::Free_Flow_Factor) and
              (downstream_flow_rate.itm.value -
                  iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance * 2 <=
                  0.0 [SI::mL/SI::h])))
        then no_fault;

      transition checked : Transition
        first no_fault
        then checking;
    }
  }
}
