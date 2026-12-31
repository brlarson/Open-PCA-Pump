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
    port from_panel : iPCA_Feature_Groups::'~Alarm_Control_iPCA' {
      doc /* from the control panel (2026-12-29) */ }
    port from_network : iPCA_Feature_Groups::'~Network_Alarm_Control_iPCA' {
      doc /* from the network interface (2026-12-29) */ }
    port security_fault : '~EventPort' { doc /* error during a security operation (2026-12-29) */ }
  }

  #whitebox part def 'iPCA_Safety.i' :> iPCA_Safety, Safety::'Safety.i' {
    //use generic LED, fault logger, and error detector, for now
    part alarm_process : 'PCA_Alarm_Process.i' :>> alarm_process;  // detects hazardous conditions
    part error_detect : iPCA_Hardware::'iPCA_Error_Detector.i' :>> error_detect;
    interface ap_halt : EventConnectionOut connect alarm_process.halt to halt;
    //added 2026-12-29
    interface f_p : iPCA_Feature_Groups::'~Alarm_Control_iPCA_ConnectionIn'
        connect from_panel to alarm_process.from_panel;
    interface f_n : iPCA_Feature_Groups::'~Network_Alarm_Control_iPCA_ConnectionIn'
        connect from_network to alarm_process.from_network;
    interface sec : EventConnectionIn connect security_fault to alarm_process.security_fault;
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
    action forward_from_operation_empty_reservoir : Forward {
      in :>> port_item = from_operation.empty_reservoir.itm;
    }
    action forward_from_operation_low_reservoir : Forward {
      in :>> port_item = from_operation.low_reservoir.itm;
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
    action forward_from_power_supply_failure : Forward {
      in :>> port_item = from_power.supply_failure.itm;
    }
    action forward_from_power_battery_backup : Forward {
      in :>> port_item = from_power.battery_backup.itm;
    }
    action forward_from_power_no_power : Forward {
      in :>> port_item = from_power.no_power.itm;
    }
    action forward_from_operation_long_pause : Forward {
      in :>> port_item = from_operation.long_pause.itm;
    }
    action forward_to_peripherals_door_opened : Forward {
      in :>> port_item = to_peripherals.door_opened.itm;
    }
    action forward_from_panel_cp_reset_alarm : Forward {
      in :>> port_item = from_panel.cp_reset_alarm.itm;
    }
    action forward_from_panel_stop_button_pressed : Forward {
      in :>> port_item = from_panel.stop_button_pressed.itm;
    }
    action forward_from_panel_start_button_pressed : Forward {
      in :>> port_item = from_panel.start_button_pressed.itm;
    }
    action forward_from_panel_alarm_inactivation : Forward {
      in :>> port_item = from_panel.alarm_inactivation.itm;
    }
    action forward_from_network_alarm_inactivation : Forward {
      in :>> port_item = from_network.alarm_inactivation.itm;
    }
    action forward_from_network_network_lost : Forward {
      in :>> port_item = from_network.network_lost.itm;
    }
    action forward_security_fault : Forward {
      in :>> port_item = security_fault.itm;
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
    port from_panel : iPCA_Feature_Groups::'~Alarm_Control_iPCA' {
      doc /* from the control panel (2026-12-29) */ }
    port from_network : iPCA_Feature_Groups::'~Network_Alarm_Control_iPCA' {
      doc /* from the network interface (2026-12-29) */ }
    port security_fault : '~EventPort' { doc /* error during a security operation (2026-12-29) */ }
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'PCA_Alarm_Process.i' :> PCA_Alarm_Process {
    part alarm_thr : 'Alarm_Thread.i';
    part flow_rate : 'Flow_Rate_Checker.i';
    part signals : 'Alarm_Signal_Thread.i';  // added 2026-12-29, as the next
    part sequences : 'Alert_Sequence_Watcher.i';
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
        connect from_operation.empty_reservoir to alarm_thr.empty_res {
      //AADL:  port from_peripherals.Empty_Reservoir -> alarm_thr.empty_res
    }
    interface lr : EventConnectionIn connect from_operation.low_reservoir to alarm_thr.low_res {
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
    interface dop : EventConnectionIn
        connect to_peripherals.door_opened to alarm_thr.door_opened;  //2026-12-29
    interface pmd : DataConnectionIn
        connect from_operation.Pumping_Mode to alarm_thr.pumping_mode;
    //control panel (2026-12-29:  from it, not through the operation subsystem, whose
    //cp_reset_alarm nothing sent)
    interface cpra : EventConnectionIn
        connect from_panel.cp_reset_alarm to alarm_thr.cp_reset_alarm;
    interface cpst : EventConnectionIn
        connect from_panel.stop_button_pressed to alarm_thr.stop_button_pressed;
    //security (2026-12-29:  from it, as the operation subsystem's security_fault nothing sent)
    interface secf : EventConnectionIn connect security_fault to alarm_thr.security_fault;
    //the clinician's inactivity
    interface lpa : EventConnectionIn connect from_operation.long_pause to alarm_thr.long_pause;
    //power, added 2026-12-29
    interface psf : EventConnectionIn connect from_power.supply_failure to alarm_thr.supply_failure;
    interface bbu : EventConnectionIn connect from_power.battery_backup to alarm_thr.battery_backup;
    interface npw : EventConnectionIn connect from_power.no_power to alarm_thr.no_power;
    //alarm signals
    interface cpin : EventDataConnectionIn
        connect from_panel.alarm_inactivation to signals.cp_inactivation;
    interface nin : EventDataConnectionIn
        connect from_network.alarm_inactivation to signals.network_inactivation;
    interface nlo : EventConnectionIn connect from_network.network_lost to signals.network_lost;
    interface sst : EventConnectionIn
        connect from_panel.stop_button_pressed to signals.stop_button_pressed;
    interface sig : EventDataConnectionOut
        connect signals.alarm_signals to send_alarm.alarm_signals;
    //alert-stop-start sequences
    interface sqa : EventDataConnection connect alarm_thr.alarm to sequences.alarm;
    interface sqw : EventDataConnection connect alarm_thr.warning to sequences.warning;
    interface sqp : EventConnectionIn
        connect from_panel.stop_button_pressed to sequences.stop_button_pressed;
    interface sqt : EventConnectionIn
        connect from_panel.start_button_pressed to sequences.start_button_pressed;
    interface sqs : EventConnection
        connect sequences.alert_stop_start to alarm_thr.alert_stop_start;
    //the alarm process is working if the alarm thread is working
    interface pmat : DataConnectionIn
        connect peripheral_malfunction to alarm_thr.peripheral_malfunction;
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
    action forward_from_operation_empty_reservoir : Forward {
      in :>> port_item = from_operation.empty_reservoir.itm;
    }
    action forward_from_operation_low_reservoir : Forward {
      in :>> port_item = from_operation.low_reservoir.itm;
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
    action forward_from_power_supply_failure : Forward {
      in :>> port_item = from_power.supply_failure.itm;
    }
    action forward_from_power_battery_backup : Forward {
      in :>> port_item = from_power.battery_backup.itm;
    }
    action forward_from_power_no_power : Forward {
      in :>> port_item = from_power.no_power.itm;
    }
    action forward_from_operation_long_pause : Forward {
      in :>> port_item = from_operation.long_pause.itm;
    }
    action forward_to_peripherals_door_opened : Forward {
      in :>> port_item = to_peripherals.door_opened.itm;
    }
    action forward_from_panel_cp_reset_alarm : Forward {
      in :>> port_item = from_panel.cp_reset_alarm.itm;
    }
    action forward_from_panel_stop_button_pressed : Forward {
      in :>> port_item = from_panel.stop_button_pressed.itm;
    }
    action forward_from_panel_start_button_pressed : Forward {
      in :>> port_item = from_panel.start_button_pressed.itm;
    }
    action forward_from_panel_alarm_inactivation : Forward {
      in :>> port_item = from_panel.alarm_inactivation.itm;
    }
    action forward_from_network_alarm_inactivation : Forward {
      in :>> port_item = from_network.alarm_inactivation.itm;
    }
    action forward_from_network_network_lost : Forward {
      in :>> port_item = from_network.network_lost.itm;
    }
    action forward_security_fault : Forward {
      in :>> port_item = security_fault.itm;
    }
    action forward_send_alarm_alarm_signals : Forward {
      in :>> port_item = send_alarm.alarm_signals.itm;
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
  //R5.4.1(3) defective battery
  //R5.4.4(1) detect multiple alarms
  //R5.5.0(13) stop button cancels alarms
  //R5.5.0(18) alert-stop-start sequence
  //R5.6.0(2) fault log
  //R5.9.0(4) unknown drug warning
  //R6.2.0(3) air-in-line alarm
  //R6.2.0(4) upstream occlusion alarm
  //R6.2.0(5) downstream occlusion alarm
  //R6.2.0(6) occlusion alarm
  //R6.2.0(7) empty-reservoir alarm
  //R6.2.0(8) reservoir door open alarm
  //R6.3.0(6) voltage out-of-range warning
  //not R6.4.0(6), hardware-detected faults:  threads can't be assumed to be operating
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
      doc /* no drug left (since 2026-12-30, as the next, from Reservoir_Volume_Tracker) */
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
    port peripheral_malfunction : BLESS_Types::'~BooleanPort' {
      doc /* peripheral detected malfunction */
    }
    port door_opened : '~EventPort' {
      doc /* the reservoir door was opened (R6.2.0(8), 2026-12-29;  in place of the data port
        * door_open, which no transition read:  this thread is dispatched by events) */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::DOOR_OPEN,now]] = true >>";}
    }
    port pumping_mode : iPCA_Types::'~PumpingModePort' {
      doc /* what Rate_Controller infuses:  an open door is an alarm unless the pump is off */
      @Assert{k=AssertKind::value; f="<< pumping_modeValue : := PUMPING_MODE() >>";}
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
    port stop_button_pressed : '~EventPort' {
      doc /* the clinician pressed "stop", which cancels all alarms and warnings (R5.5.0(13), UC6;
        * 2026-12-29) */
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
    port supply_failure : '~EventPort' {
      doc /* the power supply failed (RA(5), 2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< PS_FAIL() >>";}
    }
    port battery_backup : '~EventPort' {
      doc /* the battery supplies the pump (RA(6), 2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< BTTY_BACKUP() >>";}
    }
    port no_power : '~EventPort' {
      doc /* the battery is defective, and the supply's voltage out of range (R5.4.1(3),
        * 2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< BTTY_FAIL() and VOLTAGE_OOR() >>";}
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
    port security_fault : '~EventPort' {
      doc /* error during a security operation */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::SECURITY_FAULT,now]] = true >>";}
    }
    //from Clinician_Bolus_Authorizer, and during start-up Boss_Thread (2026-12-30)
    port long_pause : '~EventPort' {
      doc /* an authenticated clinician has done nothing for Inactivity_Timeout_s (RA(4),
        * 2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    //from Alert_Sequence_Watcher
    port alert_stop_start : '~EventPort' {
      doc /* an alert-stop-start sequence repeated too often (R5.5.0(18), 2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< ALERT_STOP_START() >>";}
    }
    //log faults
    port log_fault : iPCA_Types::FaultRecordEventPort {
      doc /* a record of each alarm and warning issued:  currentAlarm, currentWarning and now, as
        * BLESS's commented-out value (R5.6.0(2), 2026-12-29) */
    }
    port quit : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    // BLESS variables
    attribute currentAlarm : iPCA_Types::AlarmType := iPCA_Types::AlarmType::No_Alarm;
    attribute currentWarning : iPCA_Types::WarningType := iPCA_Types::WarningType::No_Warning;
    // Added (2026-12-29):  a condition reported again and again, while it lasts, is alarmed or warned
    // of, and logged, once, until the clinician resets the alarms or presses stop
    attribute issued_max_dose : Boolean := false { doc /* the maximum dose warning was issued */ }
    attribute issued_defective_battery : Boolean := false {
      doc /* the battery failure alarm was issued */ }
    attribute issued_low_battery : Boolean := false { doc /* the low battery alarm was issued */ }
    attribute issued_voltage_oor : Boolean := false {
      doc /* the voltage out-of-range warning was issued */ }
    attribute issued_supply_failure : Boolean := false {
      doc /* the power supply failure alarm was issued */ }
    attribute issued_battery_backup : Boolean := false {
      doc /* the battery backup warning was issued */ }
    attribute issued_basal_over : Boolean := false {
      doc /* the basal over-infusion alarm was issued */ }
    attribute issued_bolus_over : Boolean := false {
      doc /* the bolus over-infusion alarm was issued */ }
    attribute issued_square_bolus_over : Boolean := false {
      doc /* the square bolus over-infusion alarm was issued */ }
    attribute issued_basal_under : Boolean := false {
      doc /* the basal under-infusion warning was issued */ }
    attribute issued_bolus_under : Boolean := false {
      doc /* the bolus under-infusion warning was issued */ }
    attribute issued_square_bolus_under : Boolean := false {
      doc /* the square bolus under-infusion warning was issued */ }
  }

  #whitebox part def 'Alarm_Thread.i' :> Alarm_Thread {
    state Alarm_Thread_States : StateMachine {
      doc
      /*
       * Changes from Alarm_Thread.i's BLESS annex:  the state machine is in the implementation,
       * where the AADL has the annex (2026-12-18), its variables the thread type's attributes;  an
       * output to an event data port (alarm!(alarms'No_Alarm)) assigns its item's value, then
       * sends it;  quit is quit_normal, as the port it dispatches on is named quit;  initial state
       * start is powerOn, done is done_.  A formula writes an enumeration literal as SysML names
       * it, AlarmType::No_Alarm (Lean SFS.enumItem).
       *
       * One listening state (decided 2026-12-29, R5.4.4(1)).  BLESS has a state for each alarm and
       * warning, in which it hears no other, though later ones may be worse;  here the thread is
       * back in normal, hearing every port, as soon as it has issued one.  So it issues each as it
       * occurs, in order;  currentAlarm and currentWarning are the last issued.  A condition its
       * sender reports for as long as it lasts (issued_...) is issued, and logged, once, though
       * the rate it calls for is asked for each time.  Alarms and warnings are cleared, and those
       * conditions may be issued again, when the clinician resets them (reset) or presses stop
       * (stop;  R5.5.0(13)).
       *
       * What each calls for is Table PCA Pump Alarm Priority and Alarm Pump Rate's (R5.4.1(2)),
       * but that an alert-stop-start sequence stops the pump, as R5.5.0(18) says, not KVO;  a
       * bolus withheld (R4.2.0(5)) and an open door, which the table did not have, leave the rate
       * as it is (decided 2026-12-29).  A defective battery alone does not stop the pump:
       * no_power, a supply out of range too, does (R5.4.1(3)).  Each alarm and warning is sent to
       * the fault log with its time (R5.6.0(2)), the log_fault! outputs BLESS commented out.
       */
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
          "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
          "WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true and "+
          "I[[iPCA_Assertions::NO_WARNING,now]] = true >>";} }
      state normal : CompleteState;  /* hear every alarm and warning */
      state clearing : ExecutionState;  /* clear them all */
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

      transition md : DispatchTransition  // maximum dose:  warn;  KVO rate
        first normal
        if Arrived(max_dose_warning)
        do action {
          first start;
          then accept AadlEvent via max_dose_warning {
            @Assert{k=AssertKind::post; f="<< max_dose_warning@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< max_dose_warning@now >>";} }
          then if not issued_max_dose {
            assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::at_max_drug_per_hour >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::at_max_drug_per_hour and "+
                "I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::at_max_drug_per_hour >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::at_max_drug_per_hour >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::at_max_drug_per_hour >>";} }
            then assign issued_max_dose := true;
          }
          then done;
        }
        then normal;

      transition bw : DispatchTransition  // a patient's bolus withheld:  warn;  the rate goes on
        first normal
        if Arrived(bolus_withheld)
        do action {
          first start;
          then accept AadlEvent via bolus_withheld {
            @Assert{k=AssertKind::post; f="<< bolus_withheld@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and "+
              "I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition hlv : DispatchTransition  // hard limit violated:  warn
        first normal
        if Arrived(hard_limit_violation)
        do action {
          first start;
          then accept AadlEvent via hard_limit_violation {
            @Assert{k=AssertKind::post; f="<< hard_limit_violation@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::hard_limit_violated {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated and "+
              "I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::hard_limit_violated >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::hard_limit_violated >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition dnl : DispatchTransition  // unknown drug:  warn (R5.9.0(4))
        first normal
        if Arrived(drug_not_in_library)
        do action {
          first start;
          then accept AadlEvent via drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::drug_not_in_library >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::drug_not_in_library and "+
              "I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::drug_not_in_library >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::drug_not_in_library >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition sec : DispatchTransition  // security fault:  warn
        first normal
        if Arrived(security_fault)
        do action {
          first start;
          then accept AadlEvent via security_fault {
            @Assert{k=AssertKind::post; f="<< security_fault@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::Security_Fault {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Security_Fault >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::Security_Fault {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Security_Fault and "+
              "I[[warning::itm::value,now]] = WarningType::Security_Fault >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Security_Fault >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::Security_Fault >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition er : DispatchTransition  // empty reservoir:  stop
        first normal
        if Arrived(empty_res)
        do action {
          first start;
          then accept AadlEvent via empty_res {
            @Assert{k=AssertKind::post; f="<< empty_res@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< empty_res@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Empty_Reservoir >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Empty_Reservoir and "+
              "I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Empty_Reservoir >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Empty_Reservoir >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition lr : DispatchTransition  // low reservoir:  warn;  KVO rate (decided 2026-12-29)
        first normal
        if Arrived(low_res)
        do action {
          first start;
          then accept AadlEvent via low_res {
            @Assert{k=AssertKind::post; f="<< low_res@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< low_res@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::Low_Reservoir {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir and "+
              "I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Low_Reservoir >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::Low_Reservoir >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition pf : DispatchTransition  // priming failure:  warn
        first normal
        if Arrived(priming_failure)
        do action {
          first start;
          then accept AadlEvent via priming_failure {
            @Assert{k=AssertKind::post; f="<< priming_failure@now >>";} }
          then assign currentWarning := iPCA_Types::WarningType::Priming_Failure {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure and "+
              "I[[warning::itm::value,now]] = WarningType::Priming_Failure >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Priming_Failure >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::Priming_Failure >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition ph : DispatchTransition  // pump too hot:  stop
        first normal
        if Arrived(pump_hpt)
        do action {
          first start;
          then accept AadlEvent via pump_hpt {
            @Assert{k=AssertKind::post; f="<< pump_hpt@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< pump_hpt@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Pump_Overheated >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Pump_Overheated and "+
              "I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Pump_Overheated >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Pump_Overheated >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition d : DispatchTransition  // defective battery:  the rate goes on (R5.4.1(3))
        first normal
        if Arrived(defective_btty)
        do action {
          first start;
          then accept AadlEvent via defective_btty {
            @Assert{k=AssertKind::post; f="<< defective_btty@now >>";} }
          then if not issued_defective_battery {
            assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery and "+
                "I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Defective_Battery >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Defective_Battery >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Defective_Battery >>";} }
            then assign issued_defective_battery := true;
          }
          then done;
        }
        then normal;

      transition btlo : DispatchTransition  // battery low:  KVO rate
        first normal
        if Arrived(low_battery_warning)
        do action {
          first start;
          then accept AadlEvent via low_battery_warning {
            @Assert{k=AssertKind::post; f="<< low_battery_warning@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< low_battery_warning@now >>";} }
          then if not issued_low_battery {
            assign currentAlarm := iPCA_Types::AlarmType::Low_Battery {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Low_Battery >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Low_Battery and "+
                "I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Low_Battery >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Low_Battery >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Low_Battery >>";} }
            then assign issued_low_battery := true;
          }
          then done;
        }
        then normal;

      transition voo : DispatchTransition  // supply voltage out of range:  warn (R6.3.0(6))
        first normal
        if Arrived(voltage_oor)
        do action {
          first start;
          then accept AadlEvent via voltage_oor {
            @Assert{k=AssertKind::post; f="<< voltage_oor@now >>";} }
          then if not issued_voltage_oor {
            assign currentWarning := iPCA_Types::WarningType::voltage_oor {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::voltage_oor >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::voltage_oor {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::voltage_oor and "+
                "I[[warning::itm::value,now]] = WarningType::voltage_oor >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::voltage_oor >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::voltage_oor >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::voltage_oor >>";} }
            then assign issued_voltage_oor := true;
          }
          then done;
        }
        then normal;

      transition psf : DispatchTransition  // power supply failure (RA(5))
        first normal
        if Arrived(supply_failure)
        do action {
          first start;
          then accept AadlEvent via supply_failure {
            @Assert{k=AssertKind::post; f="<< supply_failure@now >>";} }
          then if not issued_supply_failure {
            assign currentAlarm := iPCA_Types::AlarmType::Power_Supply_Failure {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Power_Supply_Failure >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::Power_Supply_Failure {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Power_Supply_Failure and "+
                "I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Power_Supply_Failure >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Power_Supply_Failure >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Power_Supply_Failure >>";} }
            then assign issued_supply_failure := true;
          }
          then done;
        }
        then normal;

      transition bbu : DispatchTransition  // on battery backup:  warn;  the rate goes on (RA(6))
        first normal
        if Arrived(battery_backup)
        do action {
          first start;
          then accept AadlEvent via battery_backup {
            @Assert{k=AssertKind::post; f="<< battery_backup@now >>";} }
          then if not issued_battery_backup {
            assign currentWarning := iPCA_Types::WarningType::Battery_Backup {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::Battery_Backup >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::Battery_Backup {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::Battery_Backup and "+
                "I[[warning::itm::value,now]] = WarningType::Battery_Backup >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::Battery_Backup >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::Battery_Backup >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::Battery_Backup >>";} }
            then assign issued_battery_backup := true;
          }
          then done;
        }
        then normal;

      transition np : DispatchTransition  // no battery, no supply:  stop (R5.4.1(3))
        first normal
        if Arrived(no_power)
        do action {
          first start;
          then accept AadlEvent via no_power {
            @Assert{k=AssertKind::post; f="<< no_power@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< no_power@now >>";} }
          then done;
        }
        then normal;

      transition uso : DispatchTransition  // upstream occlusion:  stop
        first normal
        if Arrived(upstream_occlusion)
        do action {
          first start;
          then accept AadlEvent via upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< upstream_occlusion@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< upstream_occlusion@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::upstream_occlusion >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::upstream_occlusion and "+
              "I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::upstream_occlusion >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::upstream_occlusion >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition dso : DispatchTransition  // downstream occlusion:  stop
        first normal
        if Arrived(downstream_occlusion)
        do action {
          first start;
          then accept AadlEvent via downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< downstream_occlusion@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< downstream_occlusion@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::downstream_occlusion >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::downstream_occlusion and "+
              "I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::downstream_occlusion >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::downstream_occlusion >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition bub : DispatchTransition  // air in line:  stop
        first normal
        if Arrived(bubble)
        do action {
          first start;
          then accept AadlEvent via bubble {
            @Assert{k=AssertKind::post; f="<< bubble@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< bubble@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Air_In_Line >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Air_In_Line and "+
              "I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Air_In_Line >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Air_In_Line >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition door : DispatchTransition  // reservoir door opened, pump not off (R6.2.0(8))
        first normal
        if Arrived(door_opened)
        do action {
          first start;
          then accept AadlEvent via door_opened {
            @Assert{k=AssertKind::post; f="<< door_opened@now >>";} }
          then if pumping_mode.itm.value != iPCA_Types::PumpingMode::Off {
            assign currentAlarm := iPCA_Types::AlarmType::Open_Door {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Open_Door >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::Open_Door {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Open_Door and "+
                "I[[alarm::itm::value,now]] = AlarmType::Open_Door >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::Open_Door >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::Open_Door >>";} }
            then send log_fault.itm via log_fault;
          }
          then done;
        }
        then normal;

      transition ass : DispatchTransition  // alert-stop-start sequence repeated:  stop (R5.5.0(18))
        first normal
        if Arrived(alert_stop_start)
        do action {
          first start;
          then accept AadlEvent via alert_stop_start {
            @Assert{k=AssertKind::post; f="<< alert_stop_start@now >>";} }
          then send new AadlEvent() via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< alert_stop_start@now >>";} }
          then assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Alert_Stop_Start >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Alert_Stop_Start and "+
              "I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Alert_Stop_Start >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Alert_Stop_Start >>";} }
          then send log_fault.itm via log_fault;
          then done;
        }
        then normal;

      transition lp : DispatchTransition  // clinician inactive:  warn;  KVO rate, unless not pumping (RA(4))
        first normal
        if Arrived(long_pause)
        do action {
          first start;
          then accept AadlEvent via long_pause {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then assign currentWarning := iPCA_Types::WarningType::Long_Pause {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::Long_Pause {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Long_Pause and "+
              "I[[warning::itm::value,now]] = WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send log_fault.itm via log_fault {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then if pumping_mode.itm.value != iPCA_Types::PumpingMode::Off { send new AadlEvent() via pump_at_KVO_rate; }
          then done;
        }
        then normal;

      transition baso : DispatchTransition  // basal over-infusion:  KVO rate
        first normal
        if Arrived(basal_overinfusion)
        do action {
          first start;
          then accept AadlEvent via basal_overinfusion {
            @Assert{k=AssertKind::post; f="<< basal_overinfusion@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< basal_overinfusion@now >>";} }
          then if not issued_basal_over {
            assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::basal_overinfusion >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::basal_overinfusion and "+
                "I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::basal_overinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::basal_overinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::basal_overinfusion >>";} }
            then assign issued_basal_over := true;
          }
          then done;
        }
        then normal;

      transition bolo : DispatchTransition  // bolus over-infusion:  KVO rate
        first normal
        if Arrived(bolus_overinfusion)
        do action {
          first start;
          then accept AadlEvent via bolus_overinfusion {
            @Assert{k=AssertKind::post; f="<< bolus_overinfusion@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< bolus_overinfusion@now >>";} }
          then if not issued_bolus_over {
            assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::bolus_overinfusion >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::bolus_overinfusion and "+
                "I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::bolus_overinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::bolus_overinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::bolus_overinfusion >>";} }
            then assign issued_bolus_over := true;
          }
          then done;
        }
        then normal;

      transition sbo : DispatchTransition  // square bolus over-infusion:  KVO rate
        first normal
        if Arrived(square_bolus_overinfusion)
        do action {
          first start;
          then accept AadlEvent via square_bolus_overinfusion {
            @Assert{k=AssertKind::post; f="<< square_bolus_overinfusion@now >>";} }
          then send new AadlEvent() via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< square_bolus_overinfusion@now >>";} }
          then if not issued_square_bolus_over {
            assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::square_bolus_overinfusion >>";} }
            then assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::square_bolus_overinfusion and "+
                "I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>";} }
            then send alarm.itm via alarm {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                "AlarmType::square_bolus_overinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::square_bolus_overinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
                "AlarmType::square_bolus_overinfusion >>";} }
            then assign issued_square_bolus_over := true;
          }
          then done;
        }
        then normal;

      transition basu : DispatchTransition  // basal under-infusion:  warn
        first normal
        if Arrived(basal_underinfusion)
        do action {
          first start;
          then accept AadlEvent via basal_underinfusion {
            @Assert{k=AssertKind::post; f="<< basal_underinfusion@now >>";} }
          then if not issued_basal_under {
            assign currentWarning := iPCA_Types::WarningType::basal_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::basal_underinfusion >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::basal_underinfusion and "+
                "I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::basal_underinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::basal_underinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::basal_underinfusion >>";} }
            then assign issued_basal_under := true;
          }
          then done;
        }
        then normal;

      transition bolu : DispatchTransition  // bolus under-infusion:  warn
        first normal
        if Arrived(bolus_underinfusion)
        do action {
          first start;
          then accept AadlEvent via bolus_underinfusion {
            @Assert{k=AssertKind::post; f="<< bolus_underinfusion@now >>";} }
          then if not issued_bolus_under {
            assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::bolus_underinfusion >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::bolus_underinfusion and "+
                "I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::bolus_underinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::bolus_underinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::bolus_underinfusion >>";} }
            then assign issued_bolus_under := true;
          }
          then done;
        }
        then normal;

      transition sbu : DispatchTransition  // square bolus under-infusion:  warn
        first normal
        if Arrived(square_bolus_underinfusion)
        do action {
          first start;
          then accept AadlEvent via square_bolus_underinfusion {
            @Assert{k=AssertKind::post; f="<< square_bolus_underinfusion@now >>";} }
          then if not issued_square_bolus_under {
            assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::square_bolus_underinfusion >>";} }
            then assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::square_bolus_underinfusion and "+
                "I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>";} }
            then send warning.itm via warning {
              @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                "WarningType::square_bolus_underinfusion >>";} }
            then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
              currentAlarm, currentWarning, seconds(localClock.currentTime)) {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::square_bolus_underinfusion >>";} }
            then send log_fault.itm via log_fault {
              @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
                "WarningType::square_bolus_underinfusion >>";} }
            then assign issued_square_bolus_under := true;
          }
          then done;
        }
        then normal;

      transition reset : DispatchTransition  // the clinician resets the alarms and warnings
        first normal
        if Arrived(cp_reset_alarm)
        do action {
          first start;
          then accept AadlEvent via cp_reset_alarm;
          then done;
        }
        then clearing;

      transition stop : DispatchTransition  // stop cancels them (R5.5.0(13))
        first normal
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed;
          then done;
        }
        then clearing;

      transition clear : Transition  // no alarm, no warning, and none issued
        first clearing
        do action {
          first start;
          then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::No_Alarm >>";} }
          then assign currentWarning := iPCA_Types::WarningType::No_Warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::No_Warning >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
            @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
              "AlarmType::No_Alarm >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
              "AlarmType::No_Alarm >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
            @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
              "WarningType::No_Warning >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
              "WarningType::No_Warning >>";} }
          then assign issued_max_dose := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_max_dose,now]] = false >>";} }
          then assign issued_defective_battery := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_defective_battery,now]] = "+
              "false >>";} }
          then assign issued_low_battery := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_low_battery,now]] = "+
              "false >>";} }
          then assign issued_voltage_oor := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_voltage_oor,now]] = "+
              "false >>";} }
          then assign issued_supply_failure := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_supply_failure,now]] = "+
              "false >>";} }
          then assign issued_battery_backup := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_battery_backup,now]] = "+
              "false >>";} }
          then assign issued_basal_over := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_basal_over,now]] = "+
              "false >>";} }
          then assign issued_bolus_over := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_bolus_over,now]] = "+
              "false >>";} }
          then assign issued_square_bolus_over := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_square_bolus_over,now]] = "+
              "false >>";} }
          then assign issued_basal_under := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_basal_under,now]] = "+
              "false >>";} }
          then assign issued_bolus_under := false {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_bolus_under,now]] = "+
              "false >>";} }
          then assign issued_square_bolus_under := false;
          then done;
        }
        then normal;

      transition quit_normal : DispatchTransition  // BLESS quit
        first normal
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< quit@now >>";} }
          then done;
        }
        then done_;
    }
    //annex EMV2 (error model, 104 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //R5.4.3(5) paused alarms reactivate
  //R5.4.4(2) network loss reactivates alarms
  //R5.5.0(13) stop button ends alarm signal inactivation
  //R5.5.0(14) inactivate audible alarms indefinitely
  //R5.5.0(15) inactivate audible alarms temporarily
  //R5.5.0(16) cancel alarm signal inactivation
  #blackbox part def Alarm_Signal_Thread :> Thread {
    doc
    /*
     * Whether alarm signals sound (added 2026-12-29).  The clinician pauses them, turns them off or
     * turns them on again, at the control panel or over the network;  a pause ends after
     * Alarm_Pause_Duration_s;  what was chosen over the network ends when its connection is lost;
     * and the stop button ends either (R5.5.0(13)).
     * It tells the control panel, which shows each alarm and warning whether or not it sounds
     * (R5.5.0(17)).  In a thread of its own, so that Alarm_Thread's one listening state need not
     * be repeated for each of these.
     */
    port cp_inactivation : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* what the clinician chose at the control panel */ }
    port network_inactivation : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* what the clinician chose at a clinician console */ }
    port network_lost : '~EventPort' { doc /* the connection to the network is lost */ }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port alarm_signals : iPCA_Types::AlarmInactivationEventPort {
      doc /* to the control panel:  whether alarm signals sound */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    attribute choice : iPCA_Types::AlarmInactivation := iPCA_Types::AlarmInactivation::On {
      doc /* what the clinician chose, On after a pause or the network's loss */ }
    attribute by_network : Boolean := false { doc /* it was chosen over the network */ }
  }

  #whitebox part def 'Alarm_Signal_Thread.i' :> Alarm_Signal_Thread {
    state Alarm_Signal_Thread_States : StateMachine {
      state powerOn : InitialState;
      state sounding : CompleteState {  /* alarm signals sound */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
          "AlarmInactivation::On >>";} }
      state paused : CompleteState {  /* silent until the pause ends */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
          "AlarmInactivation::Alarm_Paused or "+
          "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";} }
      state silenced : CompleteState {  /* silent until the clinician turns them on */
        @Assert{k=AssertKind::stateAssertion; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
          "AlarmInactivation::On) >>";} }
      state chosen : ExecutionState;  /* the clinician chose:  what? */
      state lost_paused : ExecutionState {  /* the network's loss:  was it chosen over it? */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
          "AlarmInactivation::Alarm_Paused or "+
          "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";} }
      state lost_silenced : ExecutionState {
        @Assert{k=AssertKind::stateAssertion; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
          "AlarmInactivation::On) >>";} }

      entry; then powerOn;

      transition go : Transition
        first powerOn
        do action {
          first start;
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition cp_sounding : DispatchTransition  // chosen at the control panel
        first sounding
        if Arrived(cp_inactivation)
        do action {
          first start;
          then accept AadlEvent via cp_inactivation {
            @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
          then assign choice := cp_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[cp_inactivation::itm::value,now]] >>";} }
          then assign by_network := false;
          then done;
        }
        then chosen;

      transition net_sounding : DispatchTransition  // chosen over the network
        first sounding
        if Arrived(network_inactivation)
        do action {
          first start;
          then accept AadlEvent via network_inactivation {
            @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
          then assign choice := network_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[network_inactivation::itm::value,now]] >>";} }
          then assign by_network := true;
          then done;
        }
        then chosen;

      transition cp_paused : DispatchTransition  // chosen at the control panel
        first paused
        if Arrived(cp_inactivation)
        do action {
          first start;
          then accept AadlEvent via cp_inactivation {
            @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
          then assign choice := cp_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[cp_inactivation::itm::value,now]] >>";} }
          then assign by_network := false;
          then done;
        }
        then chosen;

      transition net_paused : DispatchTransition  // chosen over the network
        first paused
        if Arrived(network_inactivation)
        do action {
          first start;
          then accept AadlEvent via network_inactivation {
            @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
          then assign choice := network_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[network_inactivation::itm::value,now]] >>";} }
          then assign by_network := true;
          then done;
        }
        then chosen;

      transition cp_silenced : DispatchTransition  // chosen at the control panel
        first silenced
        if Arrived(cp_inactivation)
        do action {
          first start;
          then accept AadlEvent via cp_inactivation {
            @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
          then assign choice := cp_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[cp_inactivation::itm::value,now]] >>";} }
          then assign by_network := false;
          then done;
        }
        then chosen;

      transition net_silenced : DispatchTransition  // chosen over the network
        first silenced
        if Arrived(network_inactivation)
        do action {
          first start;
          then accept AadlEvent via network_inactivation {
            @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
          then assign choice := network_inactivation.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "I[[network_inactivation::itm::value,now]] >>";} }
          then assign by_network := true;
          then done;
        }
        then chosen;

      transition turn_on : Transition  // sound again (R5.5.0(16))
        first chosen
        if choice == iPCA_Types::AlarmInactivation::On
        do action {
          first start;
          then assign alarm_signals.itm.value := choice {
            @Assert{k=AssertKind::pre; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";}
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition pause : Transition  // for Alarm_Pause_Duration_s (R5.5.0(15))
        first chosen
        if choice == iPCA_Types::AlarmInactivation::Alarm_Paused or
          choice == iPCA_Types::AlarmInactivation::Audio_Paused
        do action {
          first start;
          then assign alarm_signals.itm.value := choice {
            @Assert{k=AssertKind::pre; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::Alarm_Paused or "+
              "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";}
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::Alarm_Paused or "+
              "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then paused;

      transition turn_off : Transition  // until turned on (R5.5.0(14))
        first chosen
        if choice != iPCA_Types::AlarmInactivation::On and
          choice != iPCA_Types::AlarmInactivation::Alarm_Paused and
          choice != iPCA_Types::AlarmInactivation::Audio_Paused
        do action {
          first start;
          then assign alarm_signals.itm.value := choice {
            @Assert{k=AssertKind::pre; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On) >>";}
            @Assert{k=AssertKind::post; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On) >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then silenced;

      transition pause_ends : DispatchTransition  // the pause ends (R5.4.3(5))
        first paused
        if Timeout(alarm_signals, iPCA_Properties::Alarm_Pause_Duration_s)
        do action {
          first start;
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition stop_paused : DispatchTransition  // (R5.5.0(13))
        first paused
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition stop_silenced : DispatchTransition  // (R5.5.0(13))
        first silenced
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition network_lost_paused : DispatchTransition  // (R5.4.4(2))
        first paused
        if Arrived(network_lost)
        do action {
          first start;
          then accept AadlEvent via network_lost {
            @Assert{k=AssertKind::post; f="<< (I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::Alarm_Paused or "+
              "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and "+
              "network_lost@now >>";} }
          then done;
        }
        then lost_paused;

      transition reactivate_paused : Transition  // it was chosen over the network
        first lost_paused
        if by_network
        do action {
          first start;
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition keep_paused : Transition  // it was chosen at the control panel:  it stands
        first lost_paused
        if not by_network
        then paused;

      transition network_lost_silenced : DispatchTransition  // (R5.4.4(2))
        first silenced
        if Arrived(network_lost)
        do action {
          first start;
          then accept AadlEvent via network_lost {
            @Assert{k=AssertKind::post; f="<< (not (I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On)) and "+
              "network_lost@now >>";} }
          then done;
        }
        then lost_silenced;

      transition reactivate_silenced : Transition  // it was chosen over the network
        first lost_silenced
        if by_network
        do action {
          first start;
          then assign choice := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On >>";} }
          then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
              "AlarmInactivation::On and "+
              "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
          then send alarm_signals.itm via alarm_signals;
          then done;
        }
        then sounding;

      transition keep_silenced : Transition  // it was chosen at the control panel:  it stands
        first lost_silenced
        if not by_network
        then silenced;
    }
  }

  //R5.5.0(18) alert-stop-start sequence
  #blackbox part def Alert_Sequence_Watcher :> Thread {
    doc
    /*
     * Counts alert-stop-start sequences (added 2026-12-29, R5.5.0(18), EC23):  an alarm or a
     * warning, then the clinician's stop, then start.  The third in Alert_Sequence_Period_s makes
     * Alarm_Thread stop the pump and sound an alarm.
     *
     * R5.5.0(18) is about the same sequence, that is, of the same alarm or warning.  This counts
     * them whichever it was, so it stops the pump whenever R5.5.0(18) has it stop, and also after
     * three of different ones.  An alarm or a warning issued between stop and start begins the next
     * sequence.
     */
    port alarm : iPCA_Types::'~AlarmTypeEventPort' { doc /* from Alarm_Thread */ }
    port warning : iPCA_Types::'~WarningTypeEventPort' { doc /* from Alarm_Thread */ }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : '~EventPort' { doc /* clinician pressed "start" button */ }
    port alert_stop_start : EventPort {
      doc /* the third sequence in the period has ended */
      @Assert{k=AssertKind::guaranty; f="<< ALERT_STOP_START() >>";}
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    attribute latest : Real := -10000.0 {
      doc /* when, in seconds, the last sequence ended;  before power-on, that there was none */ }
    @Assert{k=AssertKind::'assume'; f="<< realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = "+
      "realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) >>";
      doc /* the ghost is one_before (as iPCA_Power's AXIOM_RBT):  that one_before is when the last
        * sequence but one ended is by inspection */}
    attribute one_before : Real := -10000.0 { doc /* when the one before it ended */ }
  }

  #whitebox part def 'Alert_Sequence_Watcher.i' :> Alert_Sequence_Watcher {
    state Alert_Sequence_Watcher_States : StateMachine {
      state powerOn : InitialState;
      state watching : CompleteState;  /* for an alarm or a warning */
      state heard_alarm : ExecutionState;  /* or was it cleared? */
      state heard_warning : ExecutionState;
      state alerted : CompleteState;  /* wait for stop */
      state stopped : CompleteState;  /* wait for start */
      state stopped_alarm : ExecutionState;  /* another alarm, or was it cleared? */
      state stopped_warning : ExecutionState;
      state stopped_alerted : CompleteState;  /* as stopped, the next sequence's alert heard */
      state ended : ExecutionState;  /* a sequence has ended */
      state ended_alerted : ExecutionState;  /* a sequence has ended, and the next begun */

      entry; then powerOn;

      transition begin : Transition
        first powerOn
        then watching;

      transition hear_alarm : DispatchTransition
        first watching
        if Arrived(alarm)
        do action {
          first start;
          then accept AadlEvent via alarm;
          then done;
        }
        then heard_alarm;

      transition alarm_issued : Transition
        first heard_alarm
        if alarm.itm.value != iPCA_Types::AlarmType::No_Alarm
        then alerted;

      transition alarm_cleared : Transition
        first heard_alarm
        if alarm.itm.value == iPCA_Types::AlarmType::No_Alarm
        then watching;

      transition hear_warning : DispatchTransition
        first watching
        if Arrived(warning)
        do action {
          first start;
          then accept AadlEvent via warning;
          then done;
        }
        then heard_warning;

      transition warning_issued : Transition
        first heard_warning
        if warning.itm.value != iPCA_Types::WarningType::No_Warning
        then alerted;

      transition warning_cleared : Transition
        first heard_warning
        if warning.itm.value == iPCA_Types::WarningType::No_Warning
        then watching;

      transition stop : DispatchTransition
        first alerted
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed;
          then done;
        }
        then stopped;

      transition hear_alarm_stopped : DispatchTransition
        first stopped
        if Arrived(alarm)
        do action {
          first start;
          then accept AadlEvent via alarm;
          then done;
        }
        then stopped_alarm;

      transition alarm_issued_stopped : Transition
        first stopped_alarm
        if alarm.itm.value != iPCA_Types::AlarmType::No_Alarm
        then stopped_alerted;

      transition alarm_cleared_stopped : Transition
        first stopped_alarm
        if alarm.itm.value == iPCA_Types::AlarmType::No_Alarm
        then stopped;

      transition hear_warning_stopped : DispatchTransition
        first stopped
        if Arrived(warning)
        do action {
          first start;
          then accept AadlEvent via warning;
          then done;
        }
        then stopped_warning;

      transition warning_issued_stopped : Transition
        first stopped_warning
        if warning.itm.value != iPCA_Types::WarningType::No_Warning
        then stopped_alerted;

      transition warning_cleared_stopped : Transition
        first stopped_warning
        if warning.itm.value == iPCA_Types::WarningType::No_Warning
        then stopped;

      transition start_ : DispatchTransition
        first stopped
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed;
          then done;
        }
        then ended;

      transition third : Transition  // the third in the period:  stop the pump
        first ended
        if seconds(localClock.currentTime) - one_before <= iPCA_Properties::Alert_Sequence_Period_s
        do action {
          first start;
          then send new AadlEvent() via alert_stop_start {
            @Assert{k=AssertKind::post; f="<< ALERT_STOP_START() >>";} }
          then assign one_before := latest {
            @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
              "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
          then assign latest := seconds(localClock.currentTime);
          then done;
        }
        then watching;

      transition fewer : Transition
        first ended
        if seconds(localClock.currentTime) - one_before > iPCA_Properties::Alert_Sequence_Period_s
        do action {
          first start;
          then assign one_before := latest {
            @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
              "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
          then assign latest := seconds(localClock.currentTime);
          then done;
        }
        then watching;

      transition start_alerted : DispatchTransition
        first stopped_alerted
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed;
          then done;
        }
        then ended_alerted;

      transition third_alerted : Transition  // the third in the period:  stop the pump
        first ended_alerted
        if seconds(localClock.currentTime) - one_before <= iPCA_Properties::Alert_Sequence_Period_s
        do action {
          first start;
          then send new AadlEvent() via alert_stop_start {
            @Assert{k=AssertKind::post; f="<< ALERT_STOP_START() >>";} }
          then assign one_before := latest {
            @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
              "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
          then assign latest := seconds(localClock.currentTime);
          then done;
        }
        then alerted;

      transition fewer_alerted : Transition
        first ended_alerted
        if seconds(localClock.currentTime) - one_before > iPCA_Properties::Alert_Sequence_Period_s
        do action {
          first start;
          then assign one_before := latest {
            @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
              "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
          then assign latest := seconds(localClock.currentTime);
          then done;
        }
        then alerted;
    }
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
     *     Commanded_Drug_Flow_Rate_Tolerance, 0.5 ml/hr, and the sensors' own, 1 % of the setting,
     *     together (decided 2026-12-30), so that a flow the pump keeps to is not taken for one out of
     *     tolerance by the sensor's error (but for 1 % of the 0.5, 0.005 ml/hr);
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
      "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
      "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>";
      doc /* and the flow is over tolerance in each */}
    @Assert{n="UNDER"; f="<< UNDER : k,d~Nat : SAME(k, d) and (forall s~Nat are s < k implies "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + d)) < "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
      "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
      "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>";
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
      "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
      "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) and "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
      "valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])) >>";
      doc /* over tolerance for more than n periods (n + 2 samples span n + 1), or in free flow */}
    @Assert{n="UNDER_FLOW"; f="<< UNDER_FLOW : n~Nat : UNDER(n + 2, 0) or (STEADY() and "+
      "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= "+
      "realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) and "+
      "realOf(I[[Flow_Rate_Checker::last_setting,now]]) > "+
      "realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2) >>";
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
    @Assert{k=AssertKind::'assume'; n="FORWARD"; f="<< FORWARD : : "+
      "0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]) >>";
      doc /* no rate commanded is less than 0, so its 1 % only widens the tolerance (2026-12-30) */}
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
          last_setting + (iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance +
            last_setting * iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance)
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_over := num_over + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_under := 0;
          then done;
        }
        then judge;

      transition too_little : Transition  // the flow is under tolerance
        first count
        if downstream_flow_rate.itm.value <
          last_setting - (iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance +
            last_setting * iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance)
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_over := 0 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>";} }
          then assign num_under := num_under + 1;
          then done;
        }
        then judge;

      transition in_tolerance : Transition  // the flow is in tolerance
        first count
        if downstream_flow_rate.itm.value <=
          last_setting + (iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance +
            last_setting * iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance) and
          downstream_flow_rate.itm.value >=
          last_setting - (iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance +
            last_setting * iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance)
        do action {
          first start;
          then assign num_settled := num_settled + 1 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(1) and "+
              "UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) and not "+
              "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>";} }
          then assign num_over := 0 {
            @Assert{k=AssertKind::post; f="<< SETTLED(0) and "+
              "valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() and OVERS(0) and "+
              "UNDERS(1) and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) + "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) and not "+
              "(realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) - "+
              "(realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + "+
              "realOf(I[[Flow_Rate_Checker::last_setting,now]]) * "+
              "realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>";} }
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
            iPCA_Properties::Least_Measured_Flow_Rate <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 >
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
                  iPCA_Properties::Least_Measured_Flow_Rate > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 <=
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
            iPCA_Properties::Least_Measured_Flow_Rate <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 >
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
                  iPCA_Properties::Least_Measured_Flow_Rate > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 <=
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
            iPCA_Properties::Least_Measured_Flow_Rate <= 0.0 [SI::mL/SI::h] and
          last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 >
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
                  iPCA_Properties::Least_Measured_Flow_Rate > 0.0 [SI::mL/SI::h] or
                last_setting - iPCA_Properties::Least_Measured_Flow_Rate * 2 <=
                  0.0 [SI::mL/SI::h])))
        then no_fault;

      transition checked : Transition
        first no_fault
        then checking;
    }
  }
}
