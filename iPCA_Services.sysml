//iPCA_Services.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Services.aadl
package iPCA_Services {
  doc
  /*
   * iPCA_Services.aadl
   * contains uses of Platform services, customized for the PCA pump
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  //device driver for the patient button
  //this is used by abstract component iPCA_Peripherals::Patient_Button
  //for its device driver
  #blackbox part def CPAL_Button_Driver :> CPAL::CPAL_Device_Driver {
    //properties will direct which Genode driver to use, and how the parameters are mapped
  }

  #blackbox part def CPAL_Drug_Reservoir_Driver :> CPAL::CPAL_Device_Driver;

  #blackbox part def CPAL_Upstream_Monitor_Driver :> CPAL::CPAL_Device_Driver;

  //pump driver gets rate from rate controller and drives pins 8&9 of GPIO
  //that connect to the stepper motor
  #blackbox part def CPAL_Mechanical_Pump_Driver :> CPAL::CPAL_Device_Driver {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    port halt : BLESS_Types::'~BooleanPort';
    port step : '~EventPort';
    port pin8 : BLESS_Types::BooleanEventPort;
    port pin9 : BLESS_Types::BooleanEventPort;
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Periodic);
    attribute :>> Period = props.Stepper_Period;
    attribute period_s : Domain::DurationInSeconds = props.Stepper_Period_s { doc /* Period, in seconds */ }
  }

  #whitebox part def 'CPAL_Mechanical_Pump_Driver.i' :> CPAL_Mechanical_Pump_Driver {
    //                annex BLESS {**edu.ksu.bless.bless.bLESS.impl.BLESSAnnexSubclauseImpl@53ad228d
    //(name: BLESS) (no_proof: true)**};
  }

  #blackbox part def CPAL_Downstream_Monitor_Driver :> CPAL::CPAL_Device_Driver;

  #blackbox part def iPCA_GPIO_Control :> CPAL::GPIO_Control {
    //Platform_Properties::GPIO_Input_Output => "UUUUUUUUOOUUIIII";  //pins 8&9 are output
    //controlling stepper motor, pins 12-15 are inputs
    //Platform_Properties::GPIO_Active_Level => "UUUUUUUUHHUUHHHH";  //active high (H), low (L), or
    //unused (U)
    //Platform_Properties::GPIO_Irq_Trigger => "UUUUUUUUUUUUBBBB";  //cause event when input changes
  }

  #blackbox part def iPCA_CPAL_Server_Process :> CPAL::CPAL_Server_Process {
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port from_operation : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA' :>> from_operation;
  }

  #whitebox part def 'iPCA_CPAL_Server_Process.i' :> iPCA_CPAL_Server_Process, CPAL::'CPAL_Server_Process.i' {
    part gpio : iPCA_GPIO_Control :>> gpio;
    part mediator : 'iPCA_CPAL_Mediator.i' :>> mediator;
    part cbd : CPAL_Button_Driver;
    part cdrd : CPAL_Drug_Reservoir_Driver;
    part cumd : CPAL_Upstream_Monitor_Driver;
    part cmpd : CPAL_Mechanical_Pump_Driver;
    part cdmd : CPAL_Downstream_Monitor_Driver;
    //Classifier_Substitution_Rule => Type_Extension;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> fo : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA_ConnectionIn'
        connect from_operation to mediator.from_operation;
  }

  //this makes the abstract Platform_Services into a system
  #blackbox part def iPCA_Platform_Services :> Services::Platform_Services {
    //		features
    //-- brl 5/16/2020 split Operation_GUI
    //			to_user: refined to feature group iPCA_Feature_Groups::Operation_to_GUI_iPCA;
    //                        from_user: refined to feature group inverse of
    //iPCA_Feature_Groups::GUI_to_Operation_iPCA;  -- HT
    //                        crypto_control: refined to feature group inverse of
    //iPCA_Feature_Groups::Crypto_Control_iPCA;  -- HT
    //-- brl 5/15/2020 added property
    //		properties
    //			Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'iPCA_Platform_Services.i' :> iPCA_Platform_Services, Services::'Platform_Services.i' {
    //	subcomponents
    //	  cpal : refined to process iPCA_CPAL_Server_Process.i;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #blackbox part def iPCA_CPAL_Mediator :> CPAL::CPAL_Mediator {
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port from_operation : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA' :>> from_operation;
  }

  #whitebox part def 'iPCA_CPAL_Mediator.i' :> iPCA_CPAL_Mediator;
}
