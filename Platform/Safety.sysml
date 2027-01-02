//Safety.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Safety.aadl
package Safety {
  doc
  /*
   * Safety.aadl
   * safety subsystem
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;
  //flag renames data BLESS_Types::Boolean;

  //AADL data model
  //feature group definitions
  //safety subsystem
  #blackbox part def Safety :> System {
    port halt : EventPort { doc /* halt medical device operation on safety command */ }
    port peripheral_malfunction : BLESS_Types::'~BooleanPort' {
      doc /* peripheral detected malfunction */
    }
    port alarm : FG::Alarm_Indication { doc /* alarm and waring signals */ }
    // brl 5/16/2020 split Safety_Peripherals
    port to_peripherals : FG::Safety_Peripherals;
    //  brl 5/17/2020
    port from_operation : FG::'~Operation_Safety';
    port from_power : FG::'~Power_to_Safety';
    //    to_maintenance: feature group inverse of FG::Maintenance_out;
    //    from_maintenance: feature group inverse of FG::Maintenance_in;
    port get_fault_log : '~EventPort' { doc /* read the fault log */ }
    port the_fault_log : Fault_RecordsPort { doc /* stored error records */ }
    port alarm_inactivation : BLESS_Types::'~BooleanPort' { doc /* user suspends alarms */ }
    port main_bus : RequiresBusAccess {
      in ref :>> type : Buses::System_Bus;
      doc /* for thread monitoring */
    }
  }

  #graybox part def 'Safety.i' :> Safety {
    part led : Failure_LED;  // indicate hardware-detected fault, usually POST
    part fault_log : Fault_Logger;  // logs hardware-detected faults and software-detected hazards
    part error_detect : Error_Detector;  // detects hardware faults
    part alarm_process : Alarm_Process;  // detects hazardous conditions
    interface i : EventConnection connect error_detect.illuminate to led.illuminate;
    interface sa : FG::Alarm_Indication_ConnectionOut connect alarm_process.send_alarm to alarm {
      //AADL:  feature group alarm_process.send_alarm <-> alarm
    }
    // brl 5/16/2020 split Safety_Peripherals
    interface tp : FG::Safety_Peripherals_ConnectionOut
        connect alarm_process.to_peripherals to to_peripherals {
      //AADL:  feature group alarm_process.to_peripherals -> to_peripherals
    }
    // fp:  merged into tp (the feature groups merged again)
    //  brl 5/17/2020
    interface fo : FG::'~Operation_Safety_ConnectionOut'
        connect alarm_process.from_operation to from_operation {
      //AADL:  feature group alarm_process.from_operation -> from_operation
    }
    // top:  merged into fo (the feature groups merged again)
    interface po : FG::'~Power_to_Safety_ConnectionOut'
        connect alarm_process.from_power to from_power {
      //AADL:  feature group alarm_process.from_power <-> from_power
    }
    interface rh : EventDataConnection
        connect alarm_process.report_hazard to fault_log.log_soft_fault;
    interface fl : EventConnectionIn connect get_fault_log to fault_log.get_log;
    interface tl : DataConnectionOut connect fault_log.the_log to the_fault_log;
    interface hf : EventDataConnection
        connect error_detect.hardware_fault to fault_log.log_hard_fault;
    interface pm : DataConnectionIn
        connect peripheral_malfunction to alarm_process.peripheral_malfunction;
    interface stop : EventConnectionOut connect error_detect.halt to halt;
    interface inac : DataConnectionIn connect alarm_inactivation to alarm_process.alarm_inactivation;
    interface hwed : FG::'~Operation_Safety_ConnectionOut'
        connect error_detect.to_operation to from_operation {
      //AADL:  feature group error_detect.to_operation -> to_operation
    }
    connection ed_b connect main_bus to error_detect.main_bus {
      //AADL:  bus access main_bus -> error_detect.main_bus
    }
    // forwarding (IPI::Forward):  event ports with connections on both sides, here and outside
    action forward_alarm_alarm : Forward { in :>> port_item = alarm.alarm; }
    action forward_alarm_info : Forward { in :>> port_item = alarm.info; }
    action forward_alarm_warning : Forward { in :>> port_item = alarm.warning; }
    action forward_get_fault_log : Forward { in :>> port_item = get_fault_log; }
    action forward_halt : Forward { in :>> port_item = halt; }
  }

  @Assert{n="HW_FAILED"; f="<< HW_FAILED : : exists t~Instant that t <= now and ("+
    "I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true or "+
    "I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true or "+
    "I[[iPCA_Assertions::TM_FAIL,t]] = true) >>";
    doc /* BLESS (illuminate's assertion):  exists t~time which t<=now that (POST_Failure or
      * RAM_Failure or ROM_failure or CPU_Failure or Thread_Monitor_Failure)@t;  the alarm
      * literals are iPCA_Assertions' ghosts POST_FAIL, ..., TM_FAIL.  The package's, not
      * Failure_LED's (2026-12-08), so Error_Detector's illuminate guaranty can call it too */}

  //R6.4.0(7) hardware fault indicator
  #blackbox part def Failure_LED :> Device {
    doc /* illuminated LED when hardware-failure detected */
    port illuminate : '~EventPort' {
      doc /* turn-on led */
      @Assert{k=AssertKind::'assume'; f="<< HW_FAILED() >>";
        doc /* BLESS's <<HW_FAILED>>.  An event port (2027-01-01):  a data port, as in the AADL,
          * dispatches nothing, so the LED was never lit */}
    }
    port light : BLESS_Types::BooleanPort {
      doc /* light emitted by LED  (put into Actuator feature group) */
      @Assert{k=AssertKind::guaranty; f="<< I[[light::itm::value,now]] = true implies HW_FAILED() >>";
        doc /* lit only if a hardware failure has occurred.  BLESS:  iff one has, which an event
          * can't give at every instant, as it takes time to arrive;  state lit says that it is
          * lit once illuminate has been heard (2027-01-01) */}
    }
    port stop : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
  }

  #whitebox part def 'Failure_LED.i' :> Failure_LED {
    state Failure_LED_States : StateMachine {
      doc
      /*
       * Changes from Failure_LED.i's BLESS annex:  illuminate is an event port, as led1's "on
       * dispatch illuminate" needs, and led1 accepts the event;  led0 puts the light out at first;
       * state lit, where led1 goes rather than back to run, says that the LED is lit, and led3
       * ends it (2027-01-01);  initial state start is powerOn, done is done_.
       * Here, in the implementation, as in the AADL (2026-12-18), not in the device type.
       */
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< seconds(now) = 0 >>";} }
      state run : CompleteState {  /* dark */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[light::itm::value,now]] = false >>";}
      }
      state lit : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[light::itm::value,now]] = true and HW_FAILED() >>";}
      }
      state done_ : FinalState;  /* BLESS done */

      transition led0 : Transition
        first powerOn
        do action {
          first start;
          then assign light.itm.value := false {
            @Assert{k=AssertKind::post; f="<< I[[light::itm::value,now]] = false >>";} }
          then send light.itm via light;
          then done;
        }
        then run;

      transition led1 : DispatchTransition
        first run
        if Arrived(illuminate)
        do action {
          first start;
          then accept AadlEvent via illuminate {
            @Assert{k=AssertKind::post; f="<< HW_FAILED() >>";} }
          then assign light.itm.value := true {  // BLESS light!(true)
            @Assert{k=AssertKind::post; f="<< I[[light::itm::value,now]] = true and HW_FAILED() >>";} }
          then send light.itm via light;
          then done;
        }
        then lit;

      transition led2 : DispatchTransition
        first run
        if Arrived(stop)
        do action {
          first start;
          then accept AadlEvent via stop {
            @Assert{k=AssertKind::post; f="<< stop@now >>";} }
          then done;
        }
        then done_;

      transition led3 : DispatchTransition  // the same, when lit
        first lit
        if Arrived(stop)
        do action {
          first start;
          then accept AadlEvent via stop {
            @Assert{k=AssertKind::post; f="<< stop@now >>";} }
          then done;
        }
        then done_;
    }
  }

  //hardware-only logging of malfunctions
  #blackbox part def Fault_Logger :> Device {
    doc /* hardware-only logging of malfunctions (AADL):  a device, since threads cannot be assumed
      * to be operating after a hardware fault.  The event log, by contrast, is kept by a thread */
    port log_hard_fault : '~EventDataPort' {
      doc /* Error_Indication.hardware;  --record hardware-detected fault in the log */
    }
    port log_soft_fault : '~EventDataPort' {
      doc /* Error_Indication.software;  --record software-detected fault in the log */
    }
    port get_log : '~EventPort' { doc /* read the fault log */ }
    port the_log : Fault_RecordsPort { doc /* stored error records */ }
  }

  #whitebox part def 'Fault_Logger.i' :> Fault_Logger;

  //record of fault occurrence
  attribute def Error_Indication;

  //hardware-detected error indication
  attribute def 'Error_Indication.hardware' :> Error_Indication;

  //software-detected error indication
  attribute def 'Error_Indication.software' :> Error_Indication;

  //list of hardware error indications
  attribute def Fault_Records {
    //Data_Model::Data_Representation => Array;
    //Data_Model::Base_Type => (classifier (Error_Indication));
  }
  item def Fault_RecordsItem :> AadlData { attribute value : Fault_Records :>> value; }
  item def Fault_RecordsEvent :> AadlEventData { attribute value : Fault_Records :>> value; }
  port def Fault_RecordsPort :> DataPort { out item itm : Fault_RecordsItem :>> itm; }
  port def '~Fault_RecordsPort' :> Fault_RecordsPort::'~Fault_RecordsPort', AADLpp::'~DataPort';
  port def Fault_RecordsEventPort :> EventDataPort { out item itm : Fault_RecordsEvent :>> itm; }
  port def '~Fault_RecordsEventPort' :> Fault_RecordsEventPort::'~Fault_RecordsEventPort',
      AADLpp::'~EventDataPort';

  //hardware error detection
  #blackbox part def Error_Detector :> Device {
    doc /* detects hardware faults, then halts the pump, lights the LED and tells the fault log, all
      * by hardware.  Deliberately it raises no alarm:  threads issue alarms, and cannot be assumed
      * to be operating */
    port illuminate : EventPort {
      doc /* turn-on led */
      @Assert{k=AssertKind::guaranty; f="<< HW_FAILED() >>";
        doc /* Not in BLESS (Error_Detector has no BLESS annex):  sent when a hardware failure has
          * occurred, what Failure_LED's illuminate assumes (2026-12-08).  That it is sent for each
          * failure is relied on (an event port since 2027-01-01) */}
    }
    port hardware_fault : EventDataPort {
      doc /* Error_Indication.hardware;  --tell logger hardware fault detected */
    }
    port halt : EventPort { doc /* halt medical device operation on hardware command */ }
    //  brl 5/17/2020
    //    from_operation : feature group inverse of FG::Operation_to_Safety;
    port to_operation : FG::'~Operation_Safety';
    port main_bus : RequiresBusAccess {
      in ref :>> type : Buses::System_Bus;
      doc /* monitor thread heartbeat */
    }
  }

  #whitebox part def 'Error_Detector.i' :> Error_Detector;

  //holds safety subsystem software
  #blackbox part def Alarm_Process :> Process {
    // brl 5/16/2020 split Safety_Peripherals
    port to_peripherals : FG::Safety_Peripherals;
    //  brl 5/17/2020
    port from_operation : FG::'~Operation_Safety';
    port from_power : FG::'~Power_to_Safety' { doc /* communicate with power subsystem */ }
    port report_hazard : EventDataPort {
      doc /* record hazard detected by software */
    }
    port send_alarm : FG::Alarm_Indication { doc /* alarm or warning for clinician */ }
    port peripheral_malfunction : BLESS_Types::'~BooleanPort' {
      doc /* peripheral detected malfunction */
    }
    port alarm_inactivation : BLESS_Types::'~BooleanPort' { doc /* user suspends alarms */ }
  }

  #graybox part def 'Alarm_Process.i' :> Alarm_Process {
    part detect_hazard : Hazard_Thread;  // main software hazard detection software
    //	  special_hazard1 : thread Special_Thread;  --thread dedicated to specific hazards
    //	  special_hazard2 : thread Special_Thread;  --thread dedicated to specific hazards
    // brl 5/16/2020 split Safety_Peripherals
    interface tp : FG::Safety_Peripherals_ConnectionOut
        connect detect_hazard.to_peripherals to to_peripherals {
      //AADL:  feature group detect_hazard.to_peripherals -> to_peripherals
    }
    // fp:  merged into tp (the feature groups merged again)
    //  brl 5/17/2020
    interface fo : FG::'~Operation_Safety_ConnectionIn'
        connect from_operation to detect_hazard.from_operation {
      //AADL:  feature group from_operation -> detect_hazard.from_operation
    }
    // top:  merged into fo (the feature groups merged again)
    interface po : FG::'~Power_to_Safety_ConnectionIn'
        connect from_power to detect_hazard.from_power {
      //AADL:  feature group from_power <-> detect_hazard.from_power
    }
    interface rh : EventDataConnectionOut connect detect_hazard.report_hazard to report_hazard;
    interface sa : FG::Alarm_Indication_ConnectionIn
        connect send_alarm to detect_hazard.send_alarm {
      //AADL:  feature group send_alarm <-> detect_hazard.send_alarm
    }
    // forwarding (IPI::Forward):  event ports with connections on both sides, here and outside
    action forward_report_hazard : Forward { in :>> port_item = report_hazard; }
    action forward_send_alarm_alarm : Forward { in :>> port_item = send_alarm.alarm; }
    action forward_send_alarm_info : Forward { in :>> port_item = send_alarm.info; }
    action forward_send_alarm_warning : Forward { in :>> port_item = send_alarm.warning; }
  }

  #blackbox part def Hazard_Thread :> Thread {
    // brl 5/16/2020 split Safety_Peripherals
    port to_peripherals : FG::Safety_Peripherals;
    //  brl 5/17/2020
    port from_operation : FG::'~Operation_Safety';
    port from_power : FG::'~Power_to_Safety' { doc /* communicate with power subsystem */ }
    port report_hazard : EventDataPort {
      doc /* Error_Indication.software;      --record hazard detected by software */
    }
    port send_alarm : FG::Alarm_Indication { doc /* alarm or warning for clinician */ }
  }

  //thread dedicated to specific hazards
  #blackbox part def Special_Thread :> Thread;
}
