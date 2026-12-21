//Functional.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Functional.aadl
package Functional {
  doc
  /*
   * Functional.java
   * logical (functional) architecture
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  //AADL data model
  //feature group definitions
  //operation subsystem
  //communication subsystem
  //graphical user interface (a.k.a. control panel)
  //  Services,     --platform services
  //  Buses,
  //safety subsystem
  //functional architecture for a generic medical device using the Platform platform
  #blackbox part def Generic_Medical_Function :> System {
    //external connection to Ethernet, WiFi, etc.
    //    ethernet : requires bus access Buses::CAT5;
    //physical jack to connect to maintenance controller
    //	jack : requires bus access  Buses::Maintenance_Bus;
    port sense : FG::Sensing { doc /* physical input to device */ }
    port act : FG::Actuation { doc /* what the device does */ }
    port alarm : FG::Alarm_Indication { doc /* alarm to announce */ }
    port ui : FG::User_Interface;
  }

  #whitebox part def 'Generic_Medical_Function.i' :> Generic_Medical_Function {
    part sensors_actuators : Peripherals::'Sensors_Actuators.i';
    part safety_subsystem : Safety::'Safety.i';
    // {Actual_Function_Binding => (classifier(Hardware::PCB.power));};
    part power_subsystem : 'Power.i';
    part operation_subsystem : Operation::'Operation.i';
    part security_subsystem : Security::'Security_System.i';  // with software crypto/hash
    part communication_subsystem : Comm::'Communications.i';
    part gui_subsystem : Human_Machine_Interface::'HMI.i';
    // GUI-human
    interface ui_t : DataConnectionIn connect ui.ui_touch to gui_subsystem.ui_touch {
      //AADL:  port ui.ui_touch -> gui_subsystem.ui_touch
    }
    interface ui_s : DataConnectionOut connect gui_subsystem.ui_sound to ui.ui_sound {
      //AADL:  port gui_subsystem.ui_sound -> ui.ui_sound
    }
    interface ui_img : DataConnectionOut connect gui_subsystem.ui_image to ui.ui_image {
      //AADL:  port gui_subsystem.ui_image -> ui.ui_image
    }
    //alarm used to change operation
    interface oa : FG::Alarm_Indication_Connection
        connect safety_subsystem.alarm to operation_subsystem.alarm;
    //safety architecture stop function
    interface ha : EventConnection connect safety_subsystem.halt to sensors_actuators.halt;
    //report self-detected malfunction
    interface mal : DataConnection
        connect sensors_actuators.malfunction to safety_subsystem.peripheral_malfunction;
    //  safety-peripherals
    interface s_p : FG::Safety_Peripherals_Connection
        connect safety_subsystem.to_peripherals to sensors_actuators.from_safety;
    // ps:  merged into s_p (the feature groups merged again)
    //  operation-peripherals
    // brl 5/17/2020
    interface o_sa : FG::Operation_Peripherals_Connection
        connect operation_subsystem.to_peripherals to sensors_actuators.from_operation;
    // sa_o:  merged into o_sa (the feature groups merged again)
    // operation-safety
    // brl 5/17/2020
    interface o_s : FG::Operation_Safety_Connection
        connect operation_subsystem.to_safety to safety_subsystem.from_operation;
    // s_o:  merged into o_s (the feature groups merged again)
    // operation-GUI
    interface o_g : FG::Operation_GUI_Connection
        connect operation_subsystem.to_user to gui_subsystem.from_operation;
    // g_o:  merged into o_g (the feature groups merged again)
    //  safety-GUI
    //alarm displayed on user interface
    interface ua : FG::Alarm_Indication_Connection
        connect safety_subsystem.alarm to gui_subsystem.alarm;
    interface inac : DataConnection
        connect gui_subsystem.alarm_inactivation to safety_subsystem.alarm_inactivation;
    //  power-safety
    interface p_s : FG::Power_to_Safety_Connection
        connect power_subsystem.to_safety to safety_subsystem.from_power;
    //  power-operation
    interface p_o : FG::Power_to_Operation_Connection
        connect power_subsystem.to_operation to operation_subsystem.from_power;
    //actuators control enviornment
    interface ac : FG::Actuation_ConnectionOut connect sensors_actuators.act to act {
      //AADL:  feature group sensors_actuators.act -> act
    }
    //sensors perceive environment
    interface sn : FG::Sensing_ConnectionIn connect sense to sensors_actuators.sense {
      //AADL:  feature group sense -> sensors_actuators.sense
    }
    //	  -- network connection
    //	  nc : bus access ethernet <-> network_controller.external;
    //	  -- maintenance jack
    //	  mj : bus access jack <-> maintenance_controller.jack;
    //		m_j: bus access jack -> communication_subsystem.jack;
    interface cryp_o_sec : FG::'~Crypto_Control_Connection'
        connect operation_subsystem.crypto_control to security_subsystem.crypto_control {
      //AADL:  feature group operation_subsystem.crypto_control -> security_subsystem.crypto_control
    }
    // cryp_sec_o:  merged into cryp_o_sec (the feature groups merged again)
    interface comm_o_c : FG::Operation_Comm_Connection
        connect operation_subsystem.to_comm to communication_subsystem.to_comm;
    // comm_c_o:  merged into comm_o_c (the feature groups merged again)
    //maintenance functions
    interface mo_t_c : FG::'~Maintenance_Connection'
        connect operation_subsystem.from_maintenance to communication_subsystem.from_maintenance {
      //AADL:  feature group operation_subsystem.to_maintenance ->
      //communication_subsystem.to_maintenance
    }
    // mc_f_o:  merged into mo_t_c (the feature groups merged again)
    interface sa_c : FG::Alarm_Indication_Connection
        connect safety_subsystem.alarm to communication_subsystem.alarm;
    interface tfl : DataConnection
        connect safety_subsystem.the_fault_log to communication_subsystem.the_fault_log;
    interface gfl : EventConnection
        connect communication_subsystem.get_fault_log to safety_subsystem.get_fault_log;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_ui_ui_image : Forward { in :>> port_item = ui.ui_image.itm; }
    action forward_ui_ui_sound : Forward { in :>> port_item = ui.ui_sound.itm; }
    action forward_ui_ui_touch : Forward { in :>> port_item = ui.ui_touch.itm; }
  }

  //added peripherals to perform medical function
  //this is where the sensors and actuators go
  //system Peripherals
  //	features
  //	  halt : in event port;  --halt medical device operation on safety command
  //    malfunction : out data port flag;  --hardware detected malfunction, such as pump overheating
  //    from_safety : feature group inverse of FG::Safety_Peripherals;
  //    from_operation : feature group inverse of FG::Operation_Peripherals;
  //end Peripherals;
  //power subsystem
  #blackbox part def Power :> Abstract_Devices::Abstract_Power {
    port to_safety : FG::Power_to_Safety { doc /* signals to safety subsystem */ }
    port to_operation : FG::Power_to_Operation { doc /* signals to operation subsystem */ }
  }

  #whitebox part def 'Power.i' :> Power;
}
