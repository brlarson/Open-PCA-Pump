//iPCA_Context.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Context.aadl
package iPCA_Context {
  doc
  /*
   * PCA_Context.aadl
   * PCA pump hooked up to abstract components representing actors, patient, clinician, etc.
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;

  // Base_Types,       --AADL Data Modeling Annex
  //AADL error model annex, version 2
  //Timing_Properties,   --predeclared AADL property sets
  // Physical_Properties,
  //types and properties to mimic physical entities as data
  //package defining Assertion
  //platform feature groups
  //    iPCA_Feature_Groups,  --PCA-specific feature groups
  //BLESS_Types,         --package holding equivalents to BLESS built-in types express using Data
  //Modeling Annex
  //PCA_Alarm,		--package holing process and thread for PCA alarm behavior
  //PCA_Assertions,  --package holding Assertion annex library
  //PCA_Safety,					--package holding safety architecture
  //PCA_Security,				--package holding security architecture
  //PCA_Drug_Library,   --package holding drug library
  //PCA_Mechanical,			--package holding mechanical components: pump, flow monitor, reservoir
  //PCA_Power,          --package holding battery and power supply
  //property set holding most numerical values used in the model
  //package holding PCA pump system implementation
  //PCA_Control_Panel,  --package holding control panel
  //PCA_Operation,      --package holding normal operation logic
  //   PCA_System,        --package holding PCA pump system
  //   iPCA_Types--package holding types used only by this PCA pump model
  // connect the pump with the actors in its environment, patient, clinician, technician, and ICE
  //manager
  #blackbox part def Open_PCA_Context :> System;

  //instantiate this to get everything
  #whitebox part def 'Open_PCA_Context.i' :> Open_PCA_Context {
    //the PCA pump
    part pca_pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    //our patient
    part patient : 'Patient.imp';
    //attending nurse
    part nurse : 'Clinician.imp';
    //hospital technician software
    //			tech_sw: process Tech_Software.imp;
    // network
    part network : Buses::'CAT5.i';
    //network supervisor
    part supervisor : 'Network_Supervisor.i';
    //maintenance interface, USB dongle connected to a laptop
    part maintenance_controller : 'Maintenance_Processor.i';
    //cable to jack
    part cable : Buses::'Maintenance_Bus.i';
    part dev1 : 'Other_Medical_Device.imp';
    part dev2 : 'Other_Medical_Device.imp';
    part dev3 : 'Other_Medical_Device.imp';
    //drug to patient
    //		infusion_set: port pca_pump.drug_outlet -> patient.infused_drug;
    connection infusion_set connect pca_pump.act.drug_outlet to patient.infused_drug {
      //AADL:  feature pca_pump.act.drug_outlet -> patient.infused_drug
    }
    //patient button
    //		patient_button: port patient.button_press -> pca_pump.button_press;
    interface patient_button : EventConnection
        connect patient.button_press to pca_pump.sense.patient_button_press {
      //AADL:  feature patient.button_press -> pca_pump.sense.patient_button_press
    }
    //nurse hears sound
    //		noise: port pca_pump.noise -> nurse.Sound;
    interface noise : DataConnection connect pca_pump.ui.ui_sound to nurse.sound {
      //AADL:  feature pca_pump.ui.ui_sound -> nurse.sound
    }
    //nurse sees image
    //		visual: port pca_pump.light_to_eye -> nurse.light_to_eye;
    interface visual : DataConnection connect pca_pump.ui.ui_image to nurse.light_to_eye {
      //AADL:  feature pca_pump.ui.ui_image -> nurse.light_to_eye
    }
    //nurse touches control panel
    //		touch: port nurse.finger_press -> pca_pump.finger_press;
    connection touch connect nurse.finger_press to pca_pump.ui.ui_touch {
      //AADL:  feature nurse.finger_press -> pca_pump.ui.ui_touch
    }
    //connect supervisor to network
    connection sbus connect network to supervisor.to_devices {
      //AADL:  bus access network -> supervisor.to_devices
    }
    //connect pump to network
    connection pbus connect network to pca_pump.external_network {
      //AADL:  bus access network -> pca_pump.external_network
    }
    //connect pump to maintenance cable
    connection pcbl connect cable to pca_pump.jack {
      //AADL:  bus access cable -> pca_pump.jack
    }
    //connect maintenance processor to cable
    connection mcbl connect cable to maintenance_controller.jack {
      //AADL:  bus access cable -> maintenance_controller.jack
    }
    //connect control app signals to PCA pump
    //    sgnl: feature group control_app.pca_signals -> pca_pump.app_signals
    //     ;--{Actual_Connection_Binding=>(reference(network));};  --flow through network
    //connect tech software to pca pump
    //    tech: feature group tech_sw.to_pca -> pca_pump.to_tech
    //      ;--{Actual_Connection_Binding=>(reference(cable));};  --flow through cable to jack
    //connect other devices to network
    connection d1bus connect network to dev1.to_network {
      //AADL:  bus access network -> dev1.to_network
    }
    connection d2bus connect network to dev2.to_network {
      //AADL:  bus access network -> dev2.to_network
    }
    connection d3bus connect network to dev3.to_network {
      //AADL:  bus access network -> dev3.to_network
    }
    //		properties
    //			Actual_Processor_Binding => (reference (dongle)) applies to tech_sw;
    //control app runs on supervisor
    //   Actual_Processor_Binding=>(reference(supervisor)) applies to control_app;
    //annex EMV2 (error model, 8 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  #blackbox part def Patient :> Abstract {
    //drug infused into patient
    port infused_drug : Physical_Types::'~FluidFlowPort' {
      @Assert{k=AssertKind::value; f="<< infused_drugValue : := "+
        "realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) / 3600000000 >>";
        doc /* the infusion rate, ml per hour, as a FluidFlow, m^3/s */}
    }
    //infusion rate into patient is value of infused_drug port
    port button_press : EventPort { doc /* physically depressing the button */ }
  }

  #whitebox part def 'Patient.imp' :> Patient {
    //drug flow errors may impair function or harm patient
    //third-parties may press the button for the patient
    //annex EMV2 (error model, 26 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  #blackbox part def Clinician :> Abstract {
    //EXTERNAL EFFECT
    port sound : Physical_Types::'~SoundPort' {
      doc /* noise made by speaker, heard by clinician */
    }
    //EXTERNAL EFFECT
    port light_to_eye : Physical_Types::'~ImagePort' { doc /* image seen by clinician */ }
    //EXTERNAL PHENOMENON
    port finger_press : Physical_Types::TouchEventPort { doc /* clinician touches screen */ }
  }

  #whitebox part def 'Clinician.imp' :> Clinician {
    //clinicians may cause operator errors, or receive erroneous image or sound
    //annex EMV2 (error model, 21 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //hospital service worker that reads logs, loads drug library, and provisions security
  #blackbox part def Tech_Software :> Process {
    port to_pca : FG::'~Maintenance';
  }

  #whitebox part def 'Tech_Software.imp' :> Tech_Software {
    //technician may get bad logs, but never provides faulty data/signals
    //annex EMV2 (error model, 22 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //make control app for PCA
  #blackbox part def PCA_Control_App :> Process {
    //  features
    //    pca_signals : feature group inverse of FG::PCA5;  --aggregated feature groups
    //specification of prototype features
    //  (alarm_type=>feature group PCA_Pump::PCA_Alarms,         --alarm
    //  status_type=>feature group PCA_Pump::PCA_Status,         --status
    //  param_type=>feature group PCA_Pump::PCA_Parameters,      --param
    //  command_type=>feature group PCA_Pump::PCA_Commands,      --command
    //  security_type=>feature group PCA_Pump::PCA_Security                --pki
    //  )
  }

  #whitebox part def 'PCA_Control_App.imp' :> PCA_Control_App {
    //thread providing app functionality will be subcomponent of this process
  }

  //Network Supervisor hardware
  #blackbox part def Network_Supervisor :> Processor {
    port to_devices : RequiresBusAccess {
      in ref :>> type : Buses::CAT5;
      doc /* network connection */
    }
    port to_console : RequiresBusAccess { doc /* nurses station (not further specified here) */ }
    port to_hospital : RequiresBusAccess {
      doc /* to hospital information network  (not further specified here) */
    }
  }

  #whitebox part def 'Network_Supervisor.i' :> Network_Supervisor;

  //connects to PCA pump to read logs, load drug library, provision security
  #blackbox part def Maintenance_Processor :> Processor {
    port jack : RequiresBusAccess {
      in ref :>> type : Buses::Maintenance_Bus;
      doc /* connects to jack on PCA pump */
    }
  }

  #whitebox part def 'Maintenance_Processor.i' :> Maintenance_Processor;

  //models other Medical devices implementing
  //connected to the network
  #blackbox part def Other_Medical_Device :> System {
    //bus access to  network
    port to_network : RequiresBusAccess { in ref :>> type : Buses::CAT5; }
  }

  #whitebox part def 'Other_Medical_Device.imp' :> Other_Medical_Device;
}
