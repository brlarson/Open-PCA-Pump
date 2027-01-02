//iPCA_Hardware.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Hardware.aadl
package iPCA_Hardware {
  doc
  /*
   * iPCA_Hardware.aadl
   * holds all physical devices and components
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;

  //platform hardware
  //platform buses
  //platform human-machine interface
  //PCA feature groups
  //PCA pump printed circuit board & components
  #blackbox part def PCB_iPCA :> Hardware::PCB {
    port sense : iPCA_Feature_Groups::Sensing_iPCA :>> sense {
      doc /* {Classifier_Substitution_Rule => Type_Extension;}; */
    }
    port act : iPCA_Feature_Groups::Actuation_iPCA :>> act {
      doc /* {Classifier_Substitution_Rule => Type_Extension;}; */
    }
    port fill_drug : Physical_Types::'~FluidVolumePort';
    //flows: drug_in: flow sink fill_drug;
    //flows: drug_out: flow source act.drug_outlet;
    //flows: drug_flow: flow path fill_drug -> act.drug_outlet;
    //Classifier_Substitution_Rule => Type_Extension;
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  //subcomponents are the devices that add medical function to the platform
  #whitebox part def 'PCB_iPCA.i' :> PCB_iPCA, Hardware::'PCB.clock' {
    part button : 'Patient_Button.i';
    part drug_reservoir : 'Drug_Reservoir.i';
    part upstream_monitor : 'Upstream_Monitor.i';
    part pump : 'Mechanical_Pump.i';
    part downstream_monitor : 'Downstream_Monitor.i';
    part tube_connector : 'Infusion_Set_Connector.i';
    part perpheral_power_bus : Buses::'Power_Supply.i';
    //from Hardware::PCB.clock
    //			clock_controller: device Clock_Controller;
    //from Hardware::PCB.mp
    //			internal_maintenance_bus: bus Buses::MTM_Bus;
    //from Hardware::PCB.poser
    //			power: system Power;
    //			power_bus: refined to bus iPCA_Buses::Power_Bus.i;
    //from Hardware::PCB.-
    //			main_bus: refined to bus iPCA_Buses::iPCA_System_Bus.i;
    //			cpu: refined to processor iPCA_CPU.i;
    //			maintenance: device Maintenance_Processor;
    //			nic: device NIC;
    //			hmi: system Human_Machine_Interface::HMI;
    //			timers : device Timers;
    //			ebc : device External_Bus_Controller;
    //drug flow
    //fill: port act.fill_reservoir -> drug_reservoir.fill_reservoir;
    interface fill_drug_flow : DataConnectionIn connect fill_drug to drug_reservoir.fill_reservoir;
    interface r_u : DataConnection
        connect drug_reservoir.drug_outlet to upstream_monitor.drug_intake {
      doc /* drug from reservoir to upstream monitor */
    }
    interface u_p : DataConnection connect upstream_monitor.drug_outlet to pump.drug_intake;
    interface p_d : DataConnection connect pump.drug_outlet to downstream_monitor.drug_intake;
    interface d_p : DataConnection
        connect downstream_monitor.drug_outlet to tube_connector.drug_intake;
    //conflits with func.sensor_actuator
    connection t_c connect tube_connector.drug_outlet to act.drug_outlet {
      doc /* drug to patient */
      //AADL:  port tube_connector.drug_outlet -> act.drug_outlet
    }
    //control of pump and sensors through GPIO pins
    interface gp_b : BusAccessConnection connect cpu.gpio to button.gpio;
    interface gp_dr : BusAccessConnection connect cpu.gpio to drug_reservoir.gpio;
    interface gp_um : BusAccessConnection connect cpu.gpio to upstream_monitor.gpio;
    interface gp_p : BusAccessConnection connect cpu.gpio to pump.gpio;
    interface gp_dm : BusAccessConnection connect cpu.gpio to downstream_monitor.gpio;
    //power supply
    connection ps_ppb connect power.peripheral_power to perpheral_power_bus {
      //AADL:  bus access power.peripheral_power -> perpheral_power_bus
    }
    connection ps_b connect perpheral_power_bus to button.power {
      //AADL:  bus access perpheral_power_bus -> button.power
    }
    connection ps_dr connect perpheral_power_bus to drug_reservoir.power {
      //AADL:  bus access perpheral_power_bus -> drug_reservoir.power
    }
    connection ps_um connect perpheral_power_bus to upstream_monitor.power {
      //AADL:  bus access perpheral_power_bus -> upstream_monitor.power
    }
    connection ps_pump connect perpheral_power_bus to pump.power {
      //AADL:  bus access perpheral_power_bus -> pump.power
    }
    connection ps_dm connect perpheral_power_bus to downstream_monitor.power {
      //AADL:  bus access perpheral_power_bus -> downstream_monitor.power
    }
    connection ps_t connect perpheral_power_bus to timers.peripheral_power {
      //AADL:  bus access perpheral_power_bus -> timers.peripheral_power
    }
    connection p_mb connect power.mtm_bus to internal_maintenance_bus {
      //AADL:  bus access power.mtm_bus -> internal_maintenance_bus
    }
    //flows: drug_flow: flow path fill_drug -> fill_drug_flow -> drug_reservoir -> r_u ->
    //upstream_monitor -> u_p -> pump -> p_d -> downstream_monitor -> d_p -> tube_connector -> t_c
    //-> act.drug_outlet;
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
    // forwarding (IPI::Forward):  event ports with connections on both sides, here and outside
    action forward_act_drug_outlet : Forward { in :>> port_item = act.drug_outlet; }
  }

  //this is the button provided to patients to request more painkiller
  //this is represented in the functional architecture as iPCA_Peripherals::Patient_Button
  #blackbox part def Patient_Button :> Hardware::GPIO_Device {
    //button passes along third-party presses
    //  annex EMV2
    //  {**
    //  use types ErrorLibrary, iPCA_Error_Model;
    //  use behavior iPCA_Error_Model::FailStop;
    //  error propagations
    //    --button passes along third-party presses
    //    button_press: in propagation {ThirdPartyPress};
    //    --button may also be broken
    //    Request_Bolus: out propagation {EarlyServiceTermination,ThirdPartyPress};
    //  flows
    //    --no output when button fails (completely)
    //    fail_silent: error source Request_Bolus{EarlyServiceTermination} when failed;
    //    --flow through errors
    //    third_party:  error path button_press{ThirdPartyPress}->Request_Bolus{ThirdPartyPress};
    //  end propagations;
    //  properties
    //    EMV2::OccurrenceDistribution => iPCA_Properties::PatientButtonFailureRate
    //      applies to fail;
    //  **}; --end of EMV
  }

  #whitebox part def 'Patient_Button.i' :> Patient_Button;

  #blackbox part def Drug_Reservoir :> Hardware::GPIO_Device {
    port drug_outlet : Physical_Types::FluidFlowPort { doc /* drug from reservoir */ }
    port fill_reservoir : Physical_Types::'~FluidVolumePort' { doc /* put drug in reservoir */ }
    //flows: fill: flow sink fill_reservoir;
    //flows: d_r_flow: flow path fill_reservoir -> drug_outlet;
  }

  #whitebox part def 'Drug_Reservoir.i' :> Drug_Reservoir {
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
  }

  #blackbox part def Upstream_Monitor :> Hardware::GPIO_Device {
    port drug_outlet : Physical_Types::FluidFlowPort { doc /* drug to physical pump */ }
    port drug_intake : Physical_Types::'~FluidFlowPort' { doc /* drug from reservoir */ }
    //flows: u_m_flow: flow path drug_intake -> drug_outlet;
  }

  #whitebox part def 'Upstream_Monitor.i' :> Upstream_Monitor {
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
  }

  #blackbox part def Mechanical_Pump :> Hardware::GPIO_Device {
    port drug_outlet : Physical_Types::FluidFlowPort { doc /* drug to downstream monitor */ }
    port drug_intake : Physical_Types::'~FluidFlowPort' { doc /* drug from upstream monitor */ }
    //flows: m_p_flow: flow path Drug_Intake -> drug_outlet;
  }

  #whitebox part def 'Mechanical_Pump.i' :> Mechanical_Pump {
    //annex EMV2 (error model, 28 lines) omitted:  AADL++ has no error model annex
  }

  #blackbox part def Downstream_Monitor :> Hardware::GPIO_Device {
    port drug_outlet : Physical_Types::FluidFlowPort { doc /* drug to patient */ }
    port drug_intake : Physical_Types::'~FluidFlowPort' { doc /* drug from physical pump */ }
    //flows: d_m_flow: flow path Drug_Intake -> drug_outlet;
  }

  #whitebox part def 'Downstream_Monitor.i' :> Downstream_Monitor {
    //annex EMV2 (error model, 34 lines) omitted:  AADL++ has no error model annex
  }

  //connection point on the surface of the PVA pump where the infusion set attaches.
  #blackbox part def Infusion_Set_Connector :> Device {
    port drug_outlet : Physical_Types::FluidFlowPort {
      doc /* drug to patient */
      @Assert{k=AssertKind::value; f="<< drug_outletValue : := "+
        "realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) >>";
        doc /* the device's contract, relied on (2027-01-01):  the drug flows out at the infusion
          * rate, as at the function's drug_outlet, which is this device's work */}
    }
    port drug_intake : Physical_Types::'~FluidFlowPort' { doc /* drug from downstream monitor */ }
    //flows: isc_flow: flow path Drug_Intake -> drug_outlet;
  }

  #whitebox part def 'Infusion_Set_Connector.i' :> Infusion_Set_Connector {
    //annex EMV2 (error model, 17 lines) omitted:  AADL++ has no error model annex
  }

  //this represents an optical or RFID scanner to read
  //drug labels, patient wristbands, and clinician badges
  #blackbox part def Scanner :> Device {
    port do_scan : '~EventPort' { doc /* tell scanner to scan */ }
    port scan_done : EventPort { doc /* scan completed */ }
    port scan_data : iPCA_Types::ScanDataEventPort { doc /* data from scanner */ }
    port barcode_signal : '~DataPort' {
      doc /* light from label(s) bar code (or QR or whatever) */
    }
    port barcode_illumination : DataPort { doc /* laser light on barcode */ }
    //internal bus
    port i_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::Internal_Bus; }
  }

  #whitebox part def 'Scanner.i' :> Scanner {
    //annex EMV2 (error model, 17 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //this is the touch screen used as the PCA pump's control panel
  //Image created by, and Touch used by ui_thread
  #blackbox part def PCA_Screen :> Human_Machine_Interface::Touch_Screen {
    port video_bus : RequiresBusAccess { in ref :>> type : Buses::'Video_Bus.i'; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::'MTM_Bus.i'; }
    port i_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::'Internal_Bus.i'; }
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'PCA_Screen.i' :> PCA_Screen, Human_Machine_Interface::'Touch_Screen.i' {
    // SFS (2026-12-17):  also the HMI's touch screen implementation, so it can be the HMI's ts
    //annex EMV2 (error model, 24 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //this is the speaker that sounds alarms, warnings, and confirmations
  //Sound created by ui_thread
  //continues to emit sound until next sound received, so must be explicitly silenced
  #blackbox part def PCA_Speaker :> Device, Human_Machine_Interface::Speaker {
    // SFS (2026-12-17):  also the HMI's speaker, so it can be the HMI's sp
    //CONTROLLED VARIABLE
    port audio_signal : '~DataPort' {
      doc /* sound signal indicating alarm, warning, or confirmation */
    }
    //EXTERNAL EFFECT
    port sound : Physical_Types::SoundPort :>> sound {
      doc /* noise made by speaker, heard by clinician */
    }
    //internal bus
    port i_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::'Internal_Bus.i'; }
  }

  #whitebox part def 'PCA_Speaker.i' :> PCA_Speaker, Human_Machine_Interface::'Speaker.i' {
    //annex EMV2 (error model, 16 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //general purpose input.output pins for PCA pump
  #blackbox part def gpio_iPCA :> Buses::GPIO;

  #blackbox part def iPCA_Error_Detector :> Safety::Error_Detector {
    //brl 5/17/2020
    //                from_operation : refined to feature group inverse of
    //iPCA_Feature_Groups::Operation_to_Safety_iPCA;
    port to_operation : iPCA_Feature_Groups::'~Operation_Safety_iPCA' :>> to_operation;
    //		system_bus : refined to requires bus access
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'iPCA_Error_Detector.i' :> iPCA_Error_Detector {
    port halt : EventPort :>> halt {
      doc /* halt pumping on a runtime hardware fault (thread monitor, RAM, ROM, CPU) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::TM_FAIL,now]] = true or "+
        "I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true or "+
        "I[[iPCA_Assertions::CPU_FAIL,now]] = true >>";
        doc /* Not in BLESS (Error_Detector has no BLESS annex);  the EMV2 annex's detections send
          * halt on a thread monitor failure ("working -[thread_monitor_detected_failure]->
          * halt!");  halt is also sent on a RAM, ROM or CPU failure, the runtime hardware
          * failures (2026-12-08), but not a POST failure.  It implies the pump's halt assumption
          * STOP_PUMP(), which has these four among its disjuncts. */}
    }
    //annex EMV2 (error model, 40 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  #blackbox part def iPCA_CPU :> Hardware::CPU {
    //main system bus
    port system_bus : RequiresBusAccess :>> system_bus {
      in ref :>> type : iPCA_Buses::'iPCA_System_Bus.i';
    }
    //test interface
    //			mtm_bus: requires bus access Buses::MTM_Bus.i;
    //			--connection to peripherals
    //			gpio: provides bus access Buses::GPIO.i;
    //			--clock
    //			cpu_clock: requires bus access Buses::Clock.i;
    //power
    port power_supply : RequiresBusAccess :>> power_supply {
      in ref :>> type : iPCA_Buses::'Power_Bus.i';
    }
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'iPCA_CPU.i' :> iPCA_CPU, Hardware::'CPU.i' {
    //memory
    part ram : 'RAM.i' :>> ram;
    //non-volatile memory (flash)
    part rom : 'FLASH.i' :>> rom;
    //annex EMV2 (error model, 9 lines) omitted:  AADL++ has no error model annex
  }

  #blackbox part def RAM :> Hardware::RAM {
    port system_bus : RequiresBusAccess :>> system_bus {
      in ref :>> type : iPCA_Buses::'iPCA_System_Bus.i';
    }
    port power_supply : RequiresBusAccess :>> power_supply {
      in ref :>> type : iPCA_Buses::'Power_Bus.i';
    }
    //			mtm_bus: requires bus access Buses::MTM_Bus.i;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'RAM.i' :> RAM, Hardware::'RAM.i';

  #blackbox part def FLASH :> Hardware::FLASH {
    port system_bus : RequiresBusAccess :>> system_bus {
      in ref :>> type : iPCA_Buses::'iPCA_System_Bus.i';
    }
    port power_supply : RequiresBusAccess :>> power_supply {
      in ref :>> type : iPCA_Buses::'Power_Bus.i';
    }
    //			mtm_bus: requires bus access Buses::MTM_Bus.i;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'FLASH.i' :> FLASH, Hardware::'FLASH.i';
}
