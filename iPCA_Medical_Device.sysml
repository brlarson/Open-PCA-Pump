//iPCA_Medical_Device.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Medical_Device.aadl
package iPCA_Medical_Device {
  doc
  /*
   * iPCA_Medical_Device.aadl
   * this package refines the system Medical_Device in the file Medical_Device.aadl in the Medical_Device_Platform project
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //Platform platform
  //generic medical device
  //, ISO14971;
  //	Modeling_Properties,
  #blackbox part def PCA_Pump_System :> Platform::Generic_System {
    port sense : iPCA_Feature_Groups::Sensing_iPCA :>> sense;
    port act : iPCA_Feature_Groups::Actuation_iPCA :>> act;
    port fill_drug : Physical_Types::'~FluidVolumePort' {
      doc /* placeholder for bidirectional feature groups */
    }
    //Classifier_Substitution_Rule => Type_Extension;
    //ISO14971_80001::SystemInfo => [Name => "Open Pca Pump"; Description => "Patient controlled
    //analgesic infusion pump"; IntendedUse => "Infuse safe levels of opioid into the patient for
    //pain management";];
    //ISO14971_80001::Hazardous_Situations => (HazardousSituations::OverInfusion,
    //HazardousSituations::UnderInfusion, HazardousSituations::IncorrectDrug);
    //annex EMV2 (error model, 25 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'PCA_Pump_System.i' :> PCA_Pump_System, Platform::'Generic_System.i' {
    //functional architecture
    part func : 'PCA_Function.i' :>> func;
    //physical architecture
    part board : iPCA_Hardware::'PCB_iPCA.i' :>> board;
    interface fill_drug_flow : DataConnectionIn connect fill_drug to board.fill_drug;
    //		dr_ou : port board.act.drug_outlet -> drug_outlet;
    //this binds the abstract component for the patient button at the functional level
    //to the CPAL device driver, and the physical button
    //Actual_Function_Binding => (reference (board.button)) applies to
    //func.sensors_actuators.button;  //reference (serv.cpal.cbd),
    //drug reservoir binding
    //Actual_Function_Binding => (reference (board.drug_reservoir)) applies to
    //func.sensors_actuators.reservoir;  //reference (serv.cpal.cdrd),
    //upstream monitor binding
    //Actual_Function_Binding => (reference (board.upstream_monitor)) applies to
    //func.sensors_actuators.upstream;  //reference (serv.cpal.cumd),
    //downstream monitor binding
    //Actual_Function_Binding => (reference (board.downstream_monitor)) applies to
    //func.sensors_actuators.downstream;  //reference (serv.cpal.cdmd),
    //mechanical pump binding
    //Actual_Function_Binding => (reference (board.pump)) applies to func.sensors_actuators.pump;
    ////reference (serv.cpal.cmpd),
    // memory bindings
    //Actual_Memory_Binding => (reference (board.cpu.ram)) applies to
    //func.safety_subsystem.alarm_process, func.operation_subsystem.operation_process;
    //processor bindings
    //Actual_Processor_Binding => (reference (board.cpu)) applies to
    //func.safety_subsystem.alarm_process.alarm_thr, func.safety_subsystem.alarm_process.flow_rate,
    //func.operation_subsystem.operation_process;
    //this binds all the operation threads to the CPU
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> a : iPCA_Feature_Groups::Actuation_iPCA_ConnectionOut connect func.act to act;
    interface :>> ab : iPCA_Feature_Groups::Actuation_iPCA_ConnectionOut connect board.act to act;
    interface :>> s : iPCA_Feature_Groups::Sensing_iPCA_ConnectionIn connect sense to func.sense;
    interface :>> sb : iPCA_Feature_Groups::Sensing_iPCA_ConnectionIn connect sense to board.sense;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_act_drug_outlet : Forward { in :>> port_item = act.drug_outlet.itm; }
    action forward_sense_patient_button_press : Forward {
      in :>> port_item = sense.patient_button_press.itm;
    }
  }

  #blackbox part def PCA_Function :> Functional::Generic_Medical_Function {
    port sense : iPCA_Feature_Groups::Sensing_iPCA :>> sense;
    port act : iPCA_Feature_Groups::Actuation_iPCA :>> act;
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port alarm : iPCA_Feature_Groups::Alarm_iPCA :>> alarm;
    port to_network : RequiresBusAccess { in ref :>> type : Buses::CAT5; }
    // brl 5/16/2020 split Operation_GUI
    //                        to_user: refined to feature group
    //iPCA_Feature_Groups::Operation_to_GUI_iPCA; --expose user interface
    //			from_user: refined to feature group iPCA_Feature_Groups::GUI_to_Operation_iPCA;
    //-- brl 5/16/2020
    //                        from_comm: refined to feature group
    //iPCA_Feature_Groups::Comm_to_Operation_iPCA; --communicate with network controller
    //			crypto_control: refined to feature group iPCA_Feature_Groups::Crypto_Control_iPCA;
    //			jack : refined to requires bus access Buses::Maintenance_Bus;
    //Classifier_Substitution_Rule => Type_Extension;
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'PCA_Function.i' :> PCA_Function, Functional::'Generic_Medical_Function.i' {
    part sensors_actuators : iPCA_Peripherals::'iPCA_Fluid.i' :>> sensors_actuators;
    part safety_subsystem : iPCA_Safety_Subsystem::'iPCA_Safety.i' :>> safety_subsystem;
    part operation_subsystem : iPCA_Operation::'iPCA_Operation.i' :>> operation_subsystem;
    part power_subsystem : iPCA_Power::'Power.i' :>> power_subsystem;
    part gui_subsystem : iPCA_HMI::'HMI.i' :>> gui_subsystem;
    // SFS (2026-12-16):  the iPCA communication and security subsystems, so the connections to
    // them carry the iPCA feature groups' members (AADL leaves them the Platform's)
    part communication_subsystem : iPCA_Communication::'iPCA_Communication.i'
        :>> communication_subsystem;
    part security_subsystem : iPCA_Security::'Security_System_iPCA.i' :>> security_subsystem;
    //	  pow  : system Power;
    //	  netw : system Network_Controller;
    //	  main : system Maintenance_Controller;
    //HT		connections
    // brl 5/20/2020
    //HT redundant of o_sa                      p_o_sa: feature group
    //operation_subsystem.to_peripherals -> sensors_actuators.from_operation;
    //brl 6/19/2020
    //			net: bus access communication_subsystem.to_network -> to_network;
    //Classifier_Substitution_Rule => Type_Extension;
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> ac : iPCA_Feature_Groups::Actuation_iPCA_ConnectionOut
        connect sensors_actuators.act to act;
    interface :>> comm_o_c : iPCA_Feature_Groups::Network_iPCA_Connection
        connect operation_subsystem.to_comm to communication_subsystem.to_comm;
    interface :>> cryp_o_sec : iPCA_Feature_Groups::'~Crypto_Control_iPCA_Connection'
        connect operation_subsystem.crypto_control to security_subsystem.crypto_control;
    interface :>> mo_t_c : iPCA_Feature_Groups::'~Maintenance_iPCA_Connection'
        connect operation_subsystem.from_maintenance to communication_subsystem.from_maintenance;
    interface :>> o_g : iPCA_Feature_Groups::User_Interface_iPCA_Connection
        connect operation_subsystem.to_user to gui_subsystem.from_operation;
    interface :>> o_s : iPCA_Feature_Groups::Operation_Safety_iPCA_Connection
        connect operation_subsystem.to_safety to safety_subsystem.from_operation;
    interface :>> o_sa : iPCA_Feature_Groups::Operation_Peripherals_iPCA_Connection
        connect operation_subsystem.to_peripherals to sensors_actuators.from_operation;
    interface :>> oa : iPCA_Feature_Groups::Alarm_iPCA_Connection
        connect safety_subsystem.alarm to operation_subsystem.alarm;
    interface :>> p_o : iPCA_Feature_Groups::Power_to_Operation_iPCA_Connection
        connect power_subsystem.to_operation to operation_subsystem.from_power;
    interface :>> p_s : iPCA_Feature_Groups::Power_to_Safety_iPCA_Connection
        connect power_subsystem.to_safety to safety_subsystem.from_power;
    interface :>> s_p : iPCA_Feature_Groups::Safety_Peripherals_iPCA_Connection
        connect safety_subsystem.to_peripherals to sensors_actuators.from_safety;
    interface :>> sa_c : iPCA_Feature_Groups::Alarm_iPCA_Connection
        connect safety_subsystem.alarm to communication_subsystem.alarm;
    interface :>> sn : iPCA_Feature_Groups::Sensing_iPCA_ConnectionIn
        connect sense to sensors_actuators.sense;
    interface :>> ua : iPCA_Feature_Groups::Alarm_iPCA_Connection
        connect safety_subsystem.alarm to gui_subsystem.alarm;
    // added 2026-12-29:  the control panel, the network interface and the security subsystem to the
    // safety subsystem
    interface g_s : iPCA_Feature_Groups::Alarm_Control_iPCA_Connection
        connect gui_subsystem.to_safety to safety_subsystem.from_panel;
    interface n_s : iPCA_Feature_Groups::Network_Alarm_Control_iPCA_Connection
        connect communication_subsystem.to_safety to safety_subsystem.from_network;
    interface sec_s : EventConnection
        connect security_subsystem.crypto_control.security_fault to safety_subsystem.security_fault;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_act_barcode_illumination : Forward {
      in :>> port_item = act.barcode_illumination.itm;
    }
    action forward_act_drug_outlet : Forward { in :>> port_item = act.drug_outlet.itm; }
    action forward_sense_barcode_signal : Forward { in :>> port_item = sense.barcode_signal.itm; }
    action forward_sense_patient_button_press : Forward {
      in :>> port_item = sense.patient_button_press.itm;
    }
  }

  port def sensors_actuators :> FeatureGroup {
  }
  port def '~sensors_actuators' :> sensors_actuators::'~sensors_actuators', AADLpp::'~FeatureGroup';

  #blackbox part def PCA_Power :> Functional::Power {
    port to_safety : iPCA_Feature_Groups::'~Power_to_Safety_iPCA' :>> to_safety { doc /* HT */ }
    port to_operation : iPCA_Feature_Groups::'~Power_to_Operation_iPCA' :>> to_operation {
      doc /* HT */
    }
    //Classifier_Substitution_Rule => Type_Extension;  //HT
  }
}
