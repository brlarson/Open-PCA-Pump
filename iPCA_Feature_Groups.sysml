//iPCA_Feature_Groups.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Feature_Groups.aadl
package iPCA_Feature_Groups {
  doc
  /*
   * iPCA_Feature_Groups.aadl
   * refinement of feature groups in FG for Platform PCA pump
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  //flag renames data BLESS_Types::Boolean;

  //generic feature groups
  //types specific to PCA pump
  //physical quantities
  //AADL data model
  port def Sensing_iPCA :> FG::Sensing {
    port patient_button_press : '~EventPort' {
      doc /* patient presses button indicating desire for more painkiller */
    }
    port barcode_signal : BLESS_Types::'~UntypedPort' {
      doc /* light from label(s) bar code (or QR or whatever) */
    }
  }
  port def '~Sensing_iPCA' :> FG::'~Sensing' {
    port patient_button_press : EventPort;
    port barcode_signal : BLESS_Types::UntypedPort;
  }
  interface def Sensing_iPCA_ConnectionIn :> FG::Sensing_ConnectionIn {
    doc /* delegates a container's Sensing_iPCA to a contained part's:  in members down, out
      * members up */
    end port :>> source : Sensing_iPCA;
    end port :>> target : Sensing_iPCA;
    interface patient_button_press : EventConnectionIn
      connect source.patient_button_press to target.patient_button_press;
    interface barcode_signal : DataConnectionIn
      connect source.barcode_signal to target.barcode_signal;
  }

  port def Actuation_iPCA :> FG::Actuation {
    port drug_outlet : Physical_Types::FluidFlowEventPort {
      doc /* drug infused into patient */
      @Assert{k=AssertKind::value; f="<< drug_outletValue : := "+
        "realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) >>";
        doc /* Not in BLESS (the pump's physical outlet has no BLESS annex):  the drug flows out at
          * the infusion rate, what the patient's infused_drug assumes (2026-12-08) */}
    }
    port barcode_illumination : BLESS_Types::UntypedPort { doc /* laser light on barcode */ }
    //fill_reservoir : in data port Physical_Types::Fluid_Volume;  --put drug in reservoir
  }
  port def '~Actuation_iPCA' :> FG::'~Actuation' {
    port drug_outlet : Physical_Types::'~FluidFlowEventPort' {
      doc /* drug infused into patient */
      @Assert{k=AssertKind::value; f="<< drug_outletValue : := "+
        "realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) >>";
        doc /* Not in BLESS (the pump's physical outlet has no BLESS annex):  the drug flows out at
          * the infusion rate, what the patient's infused_drug assumes (2026-12-08) */}
    }
    port barcode_illumination : BLESS_Types::'~UntypedPort' { doc /* laser light on barcode */ }
  }
  interface def Actuation_iPCA_ConnectionOut :> FG::Actuation_ConnectionOut {
    doc /* delegates a contained part's Actuation_iPCA to its container's:  out members up, in
      * members down */
    end port :>> source : Actuation_iPCA;
    end port :>> target : Actuation_iPCA;
    interface drug_outlet : EventDataConnectionOut connect source.drug_outlet to target.drug_outlet;
    interface barcode_illumination : DataConnectionOut
      connect source.barcode_illumination to target.barcode_illumination;
  }

  port def Alarm_iPCA :> FG::Alarm_Indication {
    //alarm and warning signals from the safety subsystem that need to be communicated to the
    //clinician
    port alarm : iPCA_Types::AlarmTypeEventPort :>> alarm {
      doc /* alarm to control panel */
      @Assert{k=AssertKind::value; f="<< alarmValue : := ALARM_TYPE() >>";}
    }
    //reference Assertion enumeration
    port warning : iPCA_Types::WarningTypeEventPort :>> warning {
      doc /* warning to control panel */
      @Assert{k=AssertKind::value; f="<< warningValue : := WARNING_TYPE() >>";}
    }
    //reference Assertion enumeration
    port alarm_signals : iPCA_Types::AlarmInactivationEventPort {
      doc /* whether alarm signals sound, are paused or are off (R5.5.0(15), (17), 2026-12-29) */
    }
  }
  port def '~Alarm_iPCA' :> FG::'~Alarm_Indication' {
    port alarm : iPCA_Types::'~AlarmTypeEventPort' :>> alarm {
      doc /* alarm to control panel */
      @Assert{k=AssertKind::value; f="<< alarmValue : := ALARM_TYPE() >>";}
    }
    port warning : iPCA_Types::'~WarningTypeEventPort' :>> warning {
      doc /* warning to control panel */
      @Assert{k=AssertKind::value; f="<< warningValue : := WARNING_TYPE() >>";}
    }
    port alarm_signals : iPCA_Types::'~AlarmInactivationEventPort';
  }
  interface def Alarm_iPCA_Connection :> FG::Alarm_Indication_Connection {
    doc /* connects an Alarm_iPCA to a '~Alarm_iPCA', each member by its own connection in its own
      * direction */
    end port :>> source : Alarm_iPCA;
    end port :>> target : '~Alarm_iPCA';
    interface alarm_signals : EventDataConnection
        connect source.alarm_signals to target.alarm_signals;
  }
  interface def Alarm_iPCA_ConnectionOut :> FG::Alarm_Indication_ConnectionOut {
    doc /* delegates a contained part's Alarm_iPCA to its container's:  out members up, in members
      * down */
    end port :>> source : Alarm_iPCA;
    end port :>> target : Alarm_iPCA;
    interface alarm_signals : EventDataConnectionOut
        connect source.alarm_signals to target.alarm_signals;
  }
  interface def '~Alarm_iPCA_ConnectionIn' :> FG::'~Alarm_Indication_ConnectionIn' {
    doc /* delegates a container's '~Alarm_iPCA' to a contained part's:  in members down, out
      * members up */
    end port :>> source : '~Alarm_iPCA';
    end port :>> target : '~Alarm_iPCA';
    interface alarm_signals : EventDataConnectionIn
        connect source.alarm_signals to target.alarm_signals;
  }

  port def Alarm_Control_iPCA :> FeatureGroup {
    doc /* what the clinician does at the control panel that the safety subsystem hears (2026-12-29) */
    port cp_reset_alarm : EventPort { doc /* reset alarm(s) */ }
    port stop_button_pressed : EventPort { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : EventPort { doc /* clinician pressed "start" button */ }
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* pause, silence or reactivate alarm signals (R5.5.0(14)..(16)) */ }
  }
  port def '~Alarm_Control_iPCA' :> AADLpp::'~FeatureGroup' {
    port cp_reset_alarm : '~EventPort';
    port stop_button_pressed : '~EventPort';
    port start_button_pressed : '~EventPort';
    port alarm_inactivation : iPCA_Types::'~AlarmInactivationEventPort';
  }
  interface def Alarm_Control_iPCA_Connection :> FeatureGroupConnection {
    end port source : Alarm_Control_iPCA;
    end port target : '~Alarm_Control_iPCA';
    interface cp_reset_alarm : EventConnection
        connect source.cp_reset_alarm to target.cp_reset_alarm;
    interface stop_button_pressed : EventConnection
        connect source.stop_button_pressed to target.stop_button_pressed;
    interface start_button_pressed : EventConnection
        connect source.start_button_pressed to target.start_button_pressed;
    interface alarm_inactivation : EventDataConnection
        connect source.alarm_inactivation to target.alarm_inactivation;
  }
  interface def Alarm_Control_iPCA_ConnectionOut :> FeatureConnection, AADL::FeatureGroupConnection {
    end port source : Alarm_Control_iPCA;
    end port target : Alarm_Control_iPCA;
    interface cp_reset_alarm : EventConnectionOut
        connect source.cp_reset_alarm to target.cp_reset_alarm;
    interface stop_button_pressed : EventConnectionOut
        connect source.stop_button_pressed to target.stop_button_pressed;
    interface start_button_pressed : EventConnectionOut
        connect source.start_button_pressed to target.start_button_pressed;
    interface alarm_inactivation : EventDataConnectionOut
        connect source.alarm_inactivation to target.alarm_inactivation;
  }
  interface def '~Alarm_Control_iPCA_ConnectionIn' :> FeatureConnection, AADL::FeatureGroupConnection {
    end port source : '~Alarm_Control_iPCA';
    end port target : '~Alarm_Control_iPCA';
    interface cp_reset_alarm : EventConnectionIn
        connect source.cp_reset_alarm to target.cp_reset_alarm;
    interface stop_button_pressed : EventConnectionIn
        connect source.stop_button_pressed to target.stop_button_pressed;
    interface start_button_pressed : EventConnectionIn
        connect source.start_button_pressed to target.start_button_pressed;
    interface alarm_inactivation : EventDataConnectionIn
        connect source.alarm_inactivation to target.alarm_inactivation;
  }

  port def Network_Alarm_Control_iPCA :> FeatureGroup {
    doc /* what the network interface tells the safety subsystem (2026-12-29) */
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* pause, silence or reactivate alarm signals, from a clinician console */ }
    port network_lost : EventPort { doc /* the connection to the network is lost (R5.4.4(2)) */ }
  }
  port def '~Network_Alarm_Control_iPCA' :> AADLpp::'~FeatureGroup' {
    port alarm_inactivation : iPCA_Types::'~AlarmInactivationEventPort';
    port network_lost : '~EventPort';
  }
  interface def Network_Alarm_Control_iPCA_Connection :> FeatureGroupConnection {
    end port source : Network_Alarm_Control_iPCA;
    end port target : '~Network_Alarm_Control_iPCA';
    interface alarm_inactivation : EventDataConnection
        connect source.alarm_inactivation to target.alarm_inactivation;
    interface network_lost : EventConnection connect source.network_lost to target.network_lost;
  }
  interface def Network_Alarm_Control_iPCA_ConnectionOut :> FeatureConnection, AADL::FeatureGroupConnection {
    end port source : Network_Alarm_Control_iPCA;
    end port target : Network_Alarm_Control_iPCA;
    interface alarm_inactivation : EventDataConnectionOut
        connect source.alarm_inactivation to target.alarm_inactivation;
    interface network_lost : EventConnectionOut connect source.network_lost to target.network_lost;
  }
  interface def '~Network_Alarm_Control_iPCA_ConnectionIn' :> FeatureConnection, AADL::FeatureGroupConnection {
    end port source : '~Network_Alarm_Control_iPCA';
    end port target : '~Network_Alarm_Control_iPCA';
    interface alarm_inactivation : EventDataConnectionIn
        connect source.alarm_inactivation to target.alarm_inactivation;
    interface network_lost : EventConnectionIn connect source.network_lost to target.network_lost;
  }

  // brl 5/16/2020  split feature group
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Maintenance_iPCA :> FG::Maintenance {
    //communicate with maintenance processor of non-functional information
    //like fault log, event log, drug library, security provisioning
    port load_drug_library : iPCA_Types::DrugLibraryEventPort :>> load_drug_library {
      @Assert{k=AssertKind::value; f="<< load_drug_libraryValue : := "+
        "I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";
        doc /* Not in BLESS, as FG::Maintenance's (2026-12-16:  a redefinition does not carry its
          * redefined feature's assertions) */}
    }
    //communicate with maintenance processor of non-functional information
    //like fault log, event log, drug library, security provisioning
    port the_event_log : iPCA_Types::'~EventLogPort' :>> the_event_log;
  }
  port def '~Maintenance_iPCA' :> FG::'~Maintenance' {
    port load_drug_library : iPCA_Types::'~DrugLibraryEventPort' :>> load_drug_library;
    port the_event_log : iPCA_Types::EventLogPort :>> the_event_log;
  }
  interface def Maintenance_iPCA_ConnectionIn :> FG::Maintenance_ConnectionIn {
    doc /* delegates a container's Maintenance_iPCA to a contained part's:  in members down, out
      * members up */
    end port :>> source : Maintenance_iPCA;
    end port :>> target : Maintenance_iPCA;
  }
  interface def '~Maintenance_iPCA_Connection' :> FG::'~Maintenance_Connection' {
    doc /* connects a '~Maintenance_iPCA' to a Maintenance_iPCA, each member by its own connection
      * in its own direction */
    end port :>> source : '~Maintenance_iPCA';
    end port :>> target : Maintenance_iPCA;
  }

  // brl 5/16/2020 split Operation_GUI
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def User_Interface_iPCA :> FG::Operation_GUI {
    //physical interface to the user/clinician; includes displays, buttons, speakers, etc.
    port system_status : iPCA_Types::StatusTypeEventPort;
    port hard_limit_violated : EventPort;
    port soft_limit_warning : EventPort {
      doc /* prescription exceeds soft limit in drug library */
    }
    port turn_off : '~EventPort' { doc /* the "off" switch was pressed */ }
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel */
    }
    port sound_type : iPCA_Types::PcaSoundEventPort;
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
    port at_max_drug_per_hour : EventPort { doc /* too much juice */ }
    //physical interface to the user/clinician; includes displays, buttons, speakers, etc.
    port clinician_request_bolus : '~EventPort' {
      doc /* square bolus request from control panel */
    }
    port clinician_bolus_duration : Physical_Types::'~MinuteEventPort' {
      doc /* set square bolus time from control panel */
    }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : '~EventPort' { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : '~EventPort' { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port confirm_soft_limit_exception : '~EventPort' {
      doc /* clinician confirmed prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>";
        doc /* Not in BLESS (the GUI has no BLESS annex):  the GUI's, sending it, that the
          * clinician approved the soft-limit exception, what Prescription_Checker's
          * confirm_soft_limit_exception assumes (2026-12-08) */}
    }
    port reject_soft_limit_exception : '~EventPort' {
      doc /* clinician rejected prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>";
        doc /* Not in BLESS (the GUI has no BLESS annex):  the GUI's, sending it, that the
          * clinician did not approve the soft-limit exception, what Prescription_Checker's
          * reject_soft_limit_exception assumes (2026-12-08) */}
    }
    port alarm_inactivation : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
  }
  port def '~User_Interface_iPCA' :> FG::'~Operation_GUI' {
    port system_status : iPCA_Types::'~StatusTypeEventPort';
    port hard_limit_violated : '~EventPort';
    port soft_limit_warning : '~EventPort' {
      doc /* prescription exceeds soft limit in drug library */
    }
    port turn_off : EventPort { doc /* the "off" switch was pressed */ }
    port display_message : iPCA_Types::'~MessageEventPort' {
      doc /* message to be displayed on control panel */
    }
    port sound_type : iPCA_Types::'~PcaSoundEventPort';
    port patient_request_not_too_soon : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : '~EventPort' {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    port at_max_drug_per_hour : '~EventPort' { doc /* too much juice */ }
    port clinician_request_bolus : EventPort {
      doc /* square bolus request from control panel */
    }
    port clinician_bolus_duration : Physical_Types::MinuteEventPort {
      doc /* set square bolus time from control panel */
    }
    port stop_button_pressed : EventPort { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : EventPort { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : EventPort { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port confirm_soft_limit_exception : EventPort {
      doc /* clinician confirmed prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>";
        doc /* Not in BLESS (the GUI has no BLESS annex):  the GUI's, sending it, that the
          * clinician approved the soft-limit exception, what Prescription_Checker's
          * confirm_soft_limit_exception assumes (2026-12-08) */}
    }
    port reject_soft_limit_exception : EventPort {
      doc /* clinician rejected prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>";
        doc /* Not in BLESS (the GUI has no BLESS annex):  the GUI's, sending it, that the
          * clinician did not approve the soft-limit exception, what Prescription_Checker's
          * reject_soft_limit_exception assumes (2026-12-08) */}
    }
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
  }
  interface def User_Interface_iPCA_Connection :> FG::Operation_GUI_Connection {
    doc /* connects an User_Interface_iPCA to a '~User_Interface_iPCA', each member by its own
      * connection in its own direction */
    end port :>> source : User_Interface_iPCA;
    end port :>> target : '~User_Interface_iPCA';
    interface system_status : EventDataConnection
      connect source.system_status to target.system_status;
    interface hard_limit_violated : EventConnection
      connect source.hard_limit_violated to target.hard_limit_violated;
    interface soft_limit_warning : EventConnection
      connect source.soft_limit_warning to target.soft_limit_warning;
    interface turn_off : EventConnection connect target.turn_off to source.turn_off;
    interface display_message : EventDataConnection
      connect source.display_message to target.display_message;
    interface sound_type : EventDataConnection connect source.sound_type to target.sound_type;
    interface patient_request_not_too_soon : EventConnection
      connect source.patient_request_not_too_soon to target.patient_request_not_too_soon;
    interface patient_request_too_soon : EventConnection
      connect source.patient_request_too_soon to target.patient_request_too_soon;
    interface bolus_refused : EventConnection
      connect source.bolus_refused to target.bolus_refused;
    interface at_max_drug_per_hour : EventConnection
      connect source.at_max_drug_per_hour to target.at_max_drug_per_hour;
    interface clinician_request_bolus : EventConnection
      connect target.clinician_request_bolus to source.clinician_request_bolus;
    interface clinician_bolus_duration : EventDataConnection
      connect target.clinician_bolus_duration to source.clinician_bolus_duration;
    interface stop_button_pressed : EventConnection
      connect target.stop_button_pressed to source.stop_button_pressed;
    interface start_button_pressed : EventConnection
      connect target.start_button_pressed to source.start_button_pressed;
    interface flush_button_pressed : EventConnection
      connect target.flush_button_pressed to source.flush_button_pressed;
    interface confirm_soft_limit_exception : EventConnection
      connect target.confirm_soft_limit_exception to source.confirm_soft_limit_exception;
    interface reject_soft_limit_exception : EventConnection
      connect target.reject_soft_limit_exception to source.reject_soft_limit_exception;
    interface alarm_inactivation : EventDataConnection
      connect target.alarm_inactivation to source.alarm_inactivation;
  }

  // brl 5/16/2020 split Safety_GUI
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Satety_GUI_iPCA :> FG::Safety_GUI {
    port Alarm : iPCA_Types::AlarmTypeEventPort { doc /* alarm indication */ }
    port Warning : iPCA_Types::WarningTypeEventPort { doc /* warning indication */ }
    port cp_reset_alarm : '~EventPort' { doc /* reset alarm(s) */ }
  }
  port def '~Satety_GUI_iPCA' :> FG::'~Safety_GUI' {
    port Alarm : iPCA_Types::'~AlarmTypeEventPort' { doc /* alarm indication */ }
    port Warning : iPCA_Types::'~WarningTypeEventPort' { doc /* warning indication */ }
    port cp_reset_alarm : EventPort { doc /* reset alarm(s) */ }
  }

  port def Network_iPCA :> FG::Operation_Comm {
    //exchange information with network controller
    port alarm_inactivation : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
    port pump_at_KVO_rate : '~EventPort';
    port clinician_bolus_duration : Physical_Types::'~MinuteEventPort' {
      doc /* the duration of a clinician's bolus, set at a clinician console (R5.7.0(3);
        * 2026-12-29) */
    }
    port halt : '~EventPort';
  }
  port def '~Network_iPCA' :> FG::'~Operation_Comm' {
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
    port pump_at_KVO_rate : EventPort;
    port clinician_bolus_duration : Physical_Types::MinuteEventPort {
      doc /* the duration of a clinician's bolus, set at a clinician console (R5.7.0(3);
        * 2026-12-29) */
    }
    port halt : EventPort;
  }
  interface def Network_iPCA_Connection :> FG::Operation_Comm_Connection {
    doc /* connects a Network_iPCA to a '~Network_iPCA', each member by its own connection in its
      * own direction */
    end port :>> source : Network_iPCA;
    end port :>> target : '~Network_iPCA';
    interface alarm_inactivation : EventDataConnection
      connect target.alarm_inactivation to source.alarm_inactivation;
    interface pump_at_KVO_rate : EventConnection
      connect target.pump_at_KVO_rate to source.pump_at_KVO_rate;
    interface clinician_bolus_duration : EventDataConnection
      connect target.clinician_bolus_duration to source.clinician_bolus_duration;
    interface halt : EventConnection connect target.halt to source.halt;
  }
  interface def '~Network_iPCA_ConnectionOut' :> FG::'~Operation_Comm_ConnectionOut' {
    doc /* delegates a contained part's '~Network_iPCA' to its container's:  out members up, in
      * members down */
    end port :>> source : '~Network_iPCA';
    end port :>> target : '~Network_iPCA';
    interface alarm_inactivation : EventDataConnectionOut
      connect source.alarm_inactivation to target.alarm_inactivation;
    interface pump_at_KVO_rate : EventConnectionOut
      connect source.pump_at_KVO_rate to target.pump_at_KVO_rate;
    interface clinician_bolus_duration : EventDataConnectionOut
      connect source.clinician_bolus_duration to target.clinician_bolus_duration;
    interface halt : EventConnectionOut connect source.halt to target.halt;
  }
  interface def '~Network_iPCA_ConnectionIn' :> FG::'~Operation_Comm_ConnectionIn' {
    doc /* delegates a container's '~Network_iPCA' to a contained part's:  in members down, out
      * members up */
    end port :>> source : '~Network_iPCA';
    end port :>> target : '~Network_iPCA';
    interface alarm_inactivation : EventDataConnectionOut
      connect target.alarm_inactivation to source.alarm_inactivation;
    interface pump_at_KVO_rate : EventConnectionOut
      connect target.pump_at_KVO_rate to source.pump_at_KVO_rate;
    interface clinician_bolus_duration : EventDataConnectionOut
      connect target.clinician_bolus_duration to source.clinician_bolus_duration;
    interface halt : EventConnectionOut connect target.halt to source.halt;
  }

  //information and control between the safety subsystem and the peripherals that perform medical
  //function
  // brl 5/16/2020 split Safety_Peripherals
  port def Safety_Peripherals_iPCA :> FG::Safety_Peripherals {
    port bubble : '~EventPort';
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort';
    port downstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      @Assert{k=AssertKind::value; f="<< downstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>";}
    }
    port pump_too_hot : '~EventPort';
    port downstream_occlusion : '~EventPort';
    port upstream_occlusion : '~EventPort';
    port door_open : BLESS_Types::'~BooleanPort' {
      doc /* reservoir door is open */
      @Assert{k=AssertKind::value; f="<< door_openValue : := I[[iPCA_Assertions::DOOR_OPEN,now]] >>";
        doc /* BLESS <<DOOR_OPEN>> on a data port:  its value is DOOR_OPEN (not that the door
          * is open) */}
    }
    port door_opened : '~EventPort' { doc /* the reservoir door was opened (2026-12-29) */ }
  }
  port def '~Safety_Peripherals_iPCA' :> FG::'~Safety_Peripherals' {
    port bubble : EventPort;
    port upstream_flow_rate : iPCA_Types::FlowRatePort;
    port downstream_flow_rate : iPCA_Types::FlowRatePort {
      @Assert{k=AssertKind::value; f="<< downstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>";}
    }
    port pump_too_hot : EventPort;
    port downstream_occlusion : EventPort;
    port upstream_occlusion : EventPort;
    port door_open : BLESS_Types::BooleanPort {
      doc /* reservoir door is open */
      @Assert{k=AssertKind::value; f="<< door_openValue : := I[[iPCA_Assertions::DOOR_OPEN,now]] >>";
        doc /* BLESS <<DOOR_OPEN>> on a data port:  its value is DOOR_OPEN (not that the door
          * is open) */}
    }
    port door_opened : EventPort;
  }
  interface def Safety_Peripherals_iPCA_Connection :> FG::Safety_Peripherals_Connection {
    doc /* connects a Safety_Peripherals_iPCA to a '~Safety_Peripherals_iPCA', each member by its
      * own connection in its own direction */
    end port :>> source : Safety_Peripherals_iPCA;
    end port :>> target : '~Safety_Peripherals_iPCA';
    interface bubble : EventConnection connect target.bubble to source.bubble;
    interface upstream_flow_rate : DataConnection
      connect target.upstream_flow_rate to source.upstream_flow_rate;
    interface downstream_flow_rate : DataConnection
      connect target.downstream_flow_rate to source.downstream_flow_rate;
    interface pump_too_hot : EventConnection connect target.pump_too_hot to source.pump_too_hot;
    interface downstream_occlusion : EventConnection
      connect target.downstream_occlusion to source.downstream_occlusion;
    interface upstream_occlusion : EventConnection
      connect target.upstream_occlusion to source.upstream_occlusion;
    interface door_open : DataConnection connect target.door_open to source.door_open;
    interface door_opened : EventConnection connect target.door_opened to source.door_opened;
  }
  interface def Safety_Peripherals_iPCA_ConnectionOut :> FG::Safety_Peripherals_ConnectionOut {
    doc /* delegates a contained part's Safety_Peripherals_iPCA to its container's:  out members
      * up, in members down */
    end port :>> source : Safety_Peripherals_iPCA;
    end port :>> target : Safety_Peripherals_iPCA;
    interface bubble : EventConnectionIn connect target.bubble to source.bubble;
    interface upstream_flow_rate : DataConnectionIn
      connect target.upstream_flow_rate to source.upstream_flow_rate;
    interface downstream_flow_rate : DataConnectionIn
      connect target.downstream_flow_rate to source.downstream_flow_rate;
    interface pump_too_hot : EventConnectionIn connect target.pump_too_hot to source.pump_too_hot;
    interface downstream_occlusion : EventConnectionIn
      connect target.downstream_occlusion to source.downstream_occlusion;
    interface upstream_occlusion : EventConnectionIn
      connect target.upstream_occlusion to source.upstream_occlusion;
    interface door_open : DataConnectionIn connect target.door_open to source.door_open;
    interface door_opened : EventConnectionIn connect target.door_opened to source.door_opened;
  }

  //information and control between the operation subsystem and the peripherals that perform medical
  //function
  //brl 5/17/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_Peripherals_iPCA :> FG::Operation_Peripherals {
    port infusion_flow_rate : iPCA_Types::FlowRatePort;
    port do_scan : EventPort;
    port door_open : BLESS_Types::'~BooleanPort';
    port door_closed : '~EventPort';
    port request_bolus : '~EventPort' { doc /* patient wants more drug */ }
    port scan_done : '~EventPort';
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* measured drug flow rate, for the volume left in the reservoir (2026-12-30) */
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
  }
  port def '~Operation_Peripherals_iPCA' :> FG::'~Operation_Peripherals' {
    port infusion_flow_rate : iPCA_Types::'~FlowRatePort';
    port do_scan : '~EventPort';
    port door_open : BLESS_Types::BooleanPort;
    port door_closed : EventPort;
    port request_bolus : EventPort { doc /* patient wants more drug */ }
    port scan_done : EventPort;
    port upstream_flow_rate : iPCA_Types::FlowRatePort {
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
  }
  interface def '~Operation_Peripherals_iPCA_ConnectionIn'
      :> FG::'~Operation_Peripherals_ConnectionIn' {
    doc /* delegates a container's '~Operation_Peripherals_iPCA' to a contained part's:  in members
      * down, out members up */
    end port :>> source : '~Operation_Peripherals_iPCA';
    end port :>> target : '~Operation_Peripherals_iPCA';
    interface infusion_flow_rate : DataConnectionIn
      connect source.infusion_flow_rate to target.infusion_flow_rate;
    interface do_scan : EventConnectionIn connect source.do_scan to target.do_scan;
    interface door_open : DataConnectionOut connect target.door_open to source.door_open;
    interface door_closed : EventConnectionOut connect target.door_closed to source.door_closed;
    interface request_bolus : EventConnectionOut
      connect target.request_bolus to source.request_bolus;
    interface scan_done : EventConnectionOut connect target.scan_done to source.scan_done;
    interface upstream_flow_rate : DataConnectionOut
      connect target.upstream_flow_rate to source.upstream_flow_rate;
  }
  interface def Operation_Peripherals_iPCA_Connection :> FG::Operation_Peripherals_Connection {
    doc /* connects an Operation_Peripherals_iPCA to a '~Operation_Peripherals_iPCA', each member by
      * its own connection in its own direction */
    end port :>> source : Operation_Peripherals_iPCA;
    end port :>> target : '~Operation_Peripherals_iPCA';
    interface infusion_flow_rate : DataConnection
      connect source.infusion_flow_rate to target.infusion_flow_rate;
    interface do_scan : EventConnection connect source.do_scan to target.do_scan;
    interface door_open : DataConnection connect target.door_open to source.door_open;
    interface door_closed : EventConnection connect target.door_closed to source.door_closed;
    interface request_bolus : EventConnection connect target.request_bolus to source.request_bolus;
    interface scan_done : EventConnection connect target.scan_done to source.scan_done;
    interface upstream_flow_rate : DataConnection
      connect target.upstream_flow_rate to source.upstream_flow_rate;
  }

  //signals between the operation and safety subsystems
  //brl 5/17/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_Safety_iPCA :> FG::Operation_Safety {
    port infusion_flow_rate : iPCA_Types::FlowRatePort {
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
    }
    port priming_failure : EventPort;
    port drug_not_in_library : EventPort;
    port hard_limit_violated : EventPort;
    port at_max_drug_per_hour : EventPort;
    port bolus_withheld : EventPort {
      doc /* a patient's bolus withheld, which would pass the hourly limit (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port security_fault : EventPort;
    port cp_reset_alarm : EventPort;
    port Pumping_Mode : iPCA_Types::PumpingModePort {
      doc /* off,KVO,patient-bolus,priming,clinician-bolus */
      @Assert{k=AssertKind::value; f="<< Pumping_ModeValue : := PUMPING_MODE() >>";}
    }
    port Halt : '~EventPort';
    port pump_at_KVO_rate : '~EventPort';
    port post_fail : '~EventPort';
    port post_done : '~EventPort';
    port hw_detected_failure : '~EventPort';
    port long_pause : EventPort {
      doc /* an authenticated clinician has done nothing for too long (RA(4), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    port low_reservoir : EventPort {
      doc /* warning: little drug left (EC20, 2026-12-30) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : EventPort {
      doc /* alarm: (almost) no drug left (EC21) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
  }
  port def '~Operation_Safety_iPCA' :> FG::'~Operation_Safety' {
    port infusion_flow_rate : iPCA_Types::'~FlowRatePort' {
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
    }
    port priming_failure : '~EventPort';
    port drug_not_in_library : '~EventPort';
    port hard_limit_violated : '~EventPort';
    port at_max_drug_per_hour : '~EventPort';
    port bolus_withheld : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port security_fault : '~EventPort';
    port cp_reset_alarm : '~EventPort';
    port Pumping_Mode : iPCA_Types::'~PumpingModePort' {
      doc /* off,KVO,patient-bolus,priming,clinician-bolus */
      @Assert{k=AssertKind::value; f="<< Pumping_ModeValue : := PUMPING_MODE() >>";}
    }
    port Halt : EventPort;
    port pump_at_KVO_rate : EventPort;
    port post_fail : EventPort;
    port post_done : EventPort;
    port hw_detected_failure : EventPort;
    port long_pause : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    port low_reservoir : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : '~EventPort' {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
  }
  interface def Operation_Safety_iPCA_Connection :> FG::Operation_Safety_Connection {
    doc /* connects an Operation_Safety_iPCA to a '~Operation_Safety_iPCA', each member by its own
      * connection in its own direction */
    end port :>> source : Operation_Safety_iPCA;
    end port :>> target : '~Operation_Safety_iPCA';
    interface infusion_flow_rate : DataConnection
      connect source.infusion_flow_rate to target.infusion_flow_rate;
    interface priming_failure : EventConnection
      connect source.priming_failure to target.priming_failure;
    interface drug_not_in_library : EventConnection
      connect source.drug_not_in_library to target.drug_not_in_library;
    interface hard_limit_violated : EventConnection
      connect source.hard_limit_violated to target.hard_limit_violated;
    interface at_max_drug_per_hour : EventConnection
      connect source.at_max_drug_per_hour to target.at_max_drug_per_hour;
    interface bolus_withheld : EventConnection
      connect source.bolus_withheld to target.bolus_withheld;
    interface security_fault : EventConnection
      connect source.security_fault to target.security_fault;
    interface cp_reset_alarm : EventConnection
      connect source.cp_reset_alarm to target.cp_reset_alarm;
    interface Pumping_Mode : DataConnection connect source.Pumping_Mode to target.Pumping_Mode;
    interface Halt : EventConnection connect target.Halt to source.Halt;
    interface pump_at_KVO_rate : EventConnection
      connect target.pump_at_KVO_rate to source.pump_at_KVO_rate;
    interface post_fail : EventConnection connect target.post_fail to source.post_fail;
    interface post_done : EventConnection connect target.post_done to source.post_done;
    interface hw_detected_failure : EventConnection
      connect target.hw_detected_failure to source.hw_detected_failure;
    interface long_pause : EventConnection connect source.long_pause to target.long_pause;
    interface low_reservoir : EventConnection connect source.low_reservoir to target.low_reservoir;
    interface empty_reservoir : EventConnection
      connect source.empty_reservoir to target.empty_reservoir;
  }
  interface def '~Operation_Safety_iPCA_ConnectionOut' :> FG::'~Operation_Safety_ConnectionOut' {
    doc /* delegates a contained part's '~Operation_Safety_iPCA' to its container's:  out members
      * up, in members down */
    end port :>> source : '~Operation_Safety_iPCA';
    end port :>> target : '~Operation_Safety_iPCA';
    interface infusion_flow_rate : DataConnectionIn
      connect target.infusion_flow_rate to source.infusion_flow_rate;
    interface priming_failure : EventConnectionIn
      connect target.priming_failure to source.priming_failure;
    interface drug_not_in_library : EventConnectionIn
      connect target.drug_not_in_library to source.drug_not_in_library;
    interface hard_limit_violated : EventConnectionIn
      connect target.hard_limit_violated to source.hard_limit_violated;
    interface at_max_drug_per_hour : EventConnectionIn
      connect target.at_max_drug_per_hour to source.at_max_drug_per_hour;
    interface bolus_withheld : EventConnectionIn
      connect target.bolus_withheld to source.bolus_withheld;
    interface security_fault : EventConnectionIn
      connect target.security_fault to source.security_fault;
    interface cp_reset_alarm : EventConnectionIn
      connect target.cp_reset_alarm to source.cp_reset_alarm;
    interface Pumping_Mode : DataConnectionIn connect target.Pumping_Mode to source.Pumping_Mode;
    interface Halt : EventConnectionOut connect source.Halt to target.Halt;
    interface pump_at_KVO_rate : EventConnectionOut
      connect source.pump_at_KVO_rate to target.pump_at_KVO_rate;
    interface post_fail : EventConnectionOut connect source.post_fail to target.post_fail;
    interface post_done : EventConnectionOut connect source.post_done to target.post_done;
    interface hw_detected_failure : EventConnectionOut
      connect source.hw_detected_failure to target.hw_detected_failure;
    interface long_pause : EventConnectionIn connect target.long_pause to source.long_pause;
    interface low_reservoir : EventConnectionIn
      connect target.low_reservoir to source.low_reservoir;
    interface empty_reservoir : EventConnectionIn
      connect target.empty_reservoir to source.empty_reservoir;
  }

  port def Power_to_Safety_iPCA :> FG::Power_to_Safety {
    //signals from the power subsystem to the safety subsystem; defective battery, voltage out of
    //range, etc
    port low_battery_warning : EventPort;
    port voltage_oor : EventPort;
    port defective_btty : EventPort;
    port supply_failure : EventPort { doc /* added 2026-12-29 */ }
    port battery_backup : EventPort { doc /* added 2026-12-29 */ }
    port no_power : EventPort { doc /* added 2026-12-29 */ }
  }
  port def '~Power_to_Safety_iPCA' :> FG::'~Power_to_Safety' {
    port low_battery_warning : '~EventPort';
    port voltage_oor : '~EventPort';
    port defective_btty : '~EventPort';
    port supply_failure : '~EventPort';
    port battery_backup : '~EventPort';
    port no_power : '~EventPort';
  }
  interface def Power_to_Safety_iPCA_Connection :> FG::Power_to_Safety_Connection {
    doc /* connects a Power_to_Safety_iPCA to a '~Power_to_Safety_iPCA', each member by its own
      * connection in its own direction */
    end port :>> source : Power_to_Safety_iPCA;
    end port :>> target : '~Power_to_Safety_iPCA';
    interface low_battery_warning : EventConnection
      connect source.low_battery_warning to target.low_battery_warning;
    interface voltage_oor : EventConnection connect source.voltage_oor to target.voltage_oor;
    interface defective_btty : EventConnection
      connect source.defective_btty to target.defective_btty;
    interface supply_failure : EventConnection
      connect source.supply_failure to target.supply_failure;
    interface battery_backup : EventConnection
      connect source.battery_backup to target.battery_backup;
    interface no_power : EventConnection
      connect source.no_power to target.no_power;
  }
  interface def '~Power_to_Safety_iPCA_ConnectionOut' :> FG::'~Power_to_Safety_ConnectionOut' {
    doc /* delegates a contained part's '~Power_to_Safety_iPCA' to its container's:  out members
      * up, in members down */
    end port :>> source : '~Power_to_Safety_iPCA';
    end port :>> target : '~Power_to_Safety_iPCA';
    interface low_battery_warning : EventConnectionIn
      connect target.low_battery_warning to source.low_battery_warning;
    interface voltage_oor : EventConnectionIn connect target.voltage_oor to source.voltage_oor;
    interface defective_btty : EventConnectionIn
      connect target.defective_btty to source.defective_btty;
    interface supply_failure : EventConnectionIn
      connect target.supply_failure to source.supply_failure;
    interface battery_backup : EventConnectionIn
      connect target.battery_backup to source.battery_backup;
    interface no_power : EventConnectionIn
      connect target.no_power to source.no_power;
  }

  port def Power_to_Operation_iPCA :> FG::Power_to_Operation {
    //signals from the power subsystem to the operation subsystem; using battery power, low battery
    //warning, etc.
    port low_battery_warning : EventPort;
    port Using_Battery_Power : BLESS_Types::BooleanPort;
    port Remaining_Battery_Time : BLESS_Types::DurationPort;
  }
  port def '~Power_to_Operation_iPCA' :> FG::'~Power_to_Operation' {
    port low_battery_warning : '~EventPort';
    port Using_Battery_Power : BLESS_Types::'~BooleanPort';
    port Remaining_Battery_Time : BLESS_Types::'~DurationPort';
  }
  interface def Power_to_Operation_iPCA_Connection :> FG::Power_to_Operation_Connection {
    doc /* connects a Power_to_Operation_iPCA to a '~Power_to_Operation_iPCA', each member by its
      * own connection in its own direction */
    end port :>> source : Power_to_Operation_iPCA;
    end port :>> target : '~Power_to_Operation_iPCA';
    interface low_battery_warning : EventConnection
      connect source.low_battery_warning to target.low_battery_warning;
    interface Using_Battery_Power : DataConnection
      connect source.Using_Battery_Power to target.Using_Battery_Power;
    interface Remaining_Battery_Time : DataConnection
      connect source.Remaining_Battery_Time to target.Remaining_Battery_Time;
  }

  //brl 5/17/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Crypto_Control_iPCA :> FG::Crypto_Control {
    port authenticate_clinician : '~EventPort' { doc /* do clinician authentication */ }
    //    clinician_name: out data port Base_Types::String;     --clinician name extracted from scan
    //data
    port authenticate_patient : '~EventPort' { doc /* do patient authentication */ }
    //    patient_name: out data port Base_Types::String;       --patient name extracted from scan
    //data
    port authenticate_prescription : '~EventPort' { doc /* do prescription authentication */ }
    //    prescription: out data port iPCA_Types::Prescription;  --extracted prescription from scan
    //data
    //    authentication_fail: out event port;                  --authentication failed
    //    authentication_pass: out event port;                  --authentication passed
    port scan_data : iPCA_Types::'~ScanDataEventPort' { doc /* data from scanner */ }
    //    provisioning: feature group Provisioning_Signals;  --provisioning
    //   ICE_Security: feature group PCA_Pump::PCA_Security;   --security channel on ICE
    //    security_fault: out event port;                       --error during security operation
    //    authenticate_clinician: in event port;                --do clinician authentication
    port clinician_name : BLESS_Types::StringPort {
      doc /* clinician name extracted from scan data */
    }
    //    authenticate_patient: in event port;                  --do patient authentication
    port patient_name : BLESS_Types::StringPort { doc /* patient name extracted from scan data */ }
    //    authenticate_prescription: in event port;             --do prescription authentication
    port prescription : iPCA_Types::PrescriptionPort {
      doc /* extracted prescription from scan data */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
      @Assert{k=AssertKind::guaranty; f="<< I[[prescription::itm::value::code,now]] = "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";
        doc /* Not in BLESS (the security subsystem has no BLESS annex), 2026-12-16:  the
          * prescription extracted is the one whose code is DRUG_CODE, BLESS's axiom
          * AXIOM_Rx_DRUG_CODE, as Prescription_Checker's prescription assumes */}
    }
    port authentication_fail : EventPort { doc /* authentication failed */ }
    port authentication_pass : EventPort { doc /* authentication passed */ }
    //    scan_data: in event data port iPCA_Types::Scan_Data_Type;    --data from scanner
    //    provisioning: feature group Provisioning_Signals;  --provisioning
    //   ICE_Security: feature group PCA_Pump::PCA_Security;   --security channel on ICE
    port security_fault : EventPort {
      doc /* error during security operation */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::SECURITY_FAULT,now]] = true >>";
        doc /* what the port means, relied on, as the prescription's is (2026-12-29) */}
    }
  }
  port def '~Crypto_Control_iPCA' :> FG::'~Crypto_Control' {
    port authenticate_clinician : EventPort { doc /* do clinician authentication */ }
    port authenticate_patient : EventPort { doc /* do patient authentication */ }
    port authenticate_prescription : EventPort { doc /* do prescription authentication */ }
    port scan_data : iPCA_Types::ScanDataEventPort { doc /* data from scanner */ }
    port clinician_name : BLESS_Types::'~StringPort' {
      doc /* clinician name extracted from scan data */
    }
    port patient_name : BLESS_Types::'~StringPort' { doc /* patient name extracted from scan data */ }
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* extracted prescription from scan data */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    port security_fault : '~EventPort' { doc /* error during security operation */ }
  }
  interface def '~Crypto_Control_iPCA_Connection' :> FG::'~Crypto_Control_Connection' {
    doc /* connects a '~Crypto_Control_iPCA' to a Crypto_Control_iPCA, each member by its own
      * connection in its own direction */
    end port :>> source : '~Crypto_Control_iPCA';
    end port :>> target : Crypto_Control_iPCA;
    interface authenticate_clinician : EventConnection
      connect source.authenticate_clinician to target.authenticate_clinician;
    interface authenticate_patient : EventConnection
      connect source.authenticate_patient to target.authenticate_patient;
    interface authenticate_prescription : EventConnection
      connect source.authenticate_prescription to target.authenticate_prescription;
    interface scan_data : EventDataConnection connect source.scan_data to target.scan_data;
    interface clinician_name : DataConnection
      connect target.clinician_name to source.clinician_name;
    interface patient_name : DataConnection connect target.patient_name to source.patient_name;
    interface prescription : DataConnection connect target.prescription to source.prescription;
    interface authentication_fail : EventConnection
      connect target.authentication_fail to source.authentication_fail;
    interface authentication_pass : EventConnection
      connect target.authentication_pass to source.authentication_pass;
    interface security_fault : EventConnection
      connect target.security_fault to source.security_fault;
  }
  interface def Crypto_Control_iPCA_ConnectionIn :> FG::Crypto_Control_ConnectionIn {
    doc /* delegates a container's Crypto_Control_iPCA to a contained part's:  in members down, out
      * members up */
    end port :>> source : Crypto_Control_iPCA;
    end port :>> target : Crypto_Control_iPCA;
    interface authenticate_clinician : EventConnectionIn
      connect source.authenticate_clinician to target.authenticate_clinician;
    interface authenticate_patient : EventConnectionIn
      connect source.authenticate_patient to target.authenticate_patient;
    interface authenticate_prescription : EventConnectionIn
      connect source.authenticate_prescription to target.authenticate_prescription;
    interface scan_data : EventDataConnectionIn connect source.scan_data to target.scan_data;
    interface clinician_name : DataConnectionOut
      connect target.clinician_name to source.clinician_name;
    interface patient_name : DataConnectionOut connect target.patient_name to source.patient_name;
    interface prescription : DataConnectionOut connect target.prescription to source.prescription;
    interface authentication_fail : EventConnectionOut
      connect target.authentication_fail to source.authentication_fail;
    interface authentication_pass : EventConnectionOut
      connect target.authentication_pass to source.authentication_pass;
    interface security_fault : EventConnectionOut
      connect target.security_fault to source.security_fault;
  }

  //security provisioning between security subsystem and maintanence processor
  port def Provisioning_Signals :> FeatureGroup {
  }
  port def '~Provisioning_Signals' :> AADLpp::'~FeatureGroup';

  //feature group Event_Log
  //	features
  //		get_event_log : in event port;
  //		the_event_log : out event data port;
  //end Event_Log;
  alias Control_Panel_Interface for Control_Panel_Interface_iPCA;
  port def Control_Panel_Interface_iPCA :> FG::Control_Panel_Interface {
  }
  port def '~Control_Panel_Interface_iPCA' :> FG::'~Control_Panel_Interface';
  alias '~Control_Panel_Interface' for '~Control_Panel_Interface_iPCA';
}
