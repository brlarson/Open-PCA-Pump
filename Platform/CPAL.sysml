//CPAL.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/CPAL.aadl
package CPAL {
  doc
  /*
   * CPAL.aadl
   * Cyber Physical Access Layer
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  //AADL control of GPIO pins
  //GPIO_Control allows AADL components to control GPIO pins of the platform
  //properties set in containing system implementation
  //for demonstration platform:
  //Platform_Properties::GPIO_Input_Output => "UUUUUUUUOOUUIIII";  pins 8&9 are output controlling
  //stepper motor, pins 12-15 are inputs
  //Platform_Properties::GPIO_Active_Level => "UUUUUUUUHHUUHHHH"; active high (H), low (L), or
  //unused (U)
  //Platform_Properties::GPIO_Irq_Trigger =>  "UUUUUUUUUUUUBBBB"; cause event when input changes
  #blackbox part def GPIO_Control :> Thread {
    //sixteen inputs, those unused leave unconnected
    port i0 : BLESS_Types::'~BooleanEventPort';
    port i1 : BLESS_Types::'~BooleanEventPort';
    port i2 : BLESS_Types::'~BooleanEventPort';
    port i3 : BLESS_Types::'~BooleanEventPort';
    port i4 : BLESS_Types::'~BooleanEventPort';
    port i5 : BLESS_Types::'~BooleanEventPort';
    port i6 : BLESS_Types::'~BooleanEventPort';
    port i7 : BLESS_Types::'~BooleanEventPort';
    port i8 : BLESS_Types::'~BooleanEventPort';
    port i9 : BLESS_Types::'~BooleanEventPort';
    port i10 : BLESS_Types::'~BooleanEventPort';
    port i11 : BLESS_Types::'~BooleanEventPort';
    port i12 : BLESS_Types::'~BooleanEventPort';
    port i13 : BLESS_Types::'~BooleanEventPort';
    port i14 : BLESS_Types::'~BooleanEventPort';
    port i15 : BLESS_Types::'~BooleanEventPort';
    //sixteen outputs, those unused leave unconnected
    port o0 : BLESS_Types::BooleanEventPort;
    port o1 : BLESS_Types::BooleanEventPort;
    port o2 : BLESS_Types::BooleanEventPort;
    port o3 : BLESS_Types::BooleanEventPort;
    port o4 : BLESS_Types::BooleanEventPort;
    port o5 : BLESS_Types::BooleanEventPort;
    port o6 : BLESS_Types::BooleanEventPort;
    port o7 : BLESS_Types::BooleanEventPort;
    port o8 : BLESS_Types::BooleanEventPort;
    port o9 : BLESS_Types::BooleanEventPort;
    port o10 : BLESS_Types::BooleanEventPort;
    port o11 : BLESS_Types::BooleanEventPort;
    port o12 : BLESS_Types::BooleanEventPort;
    port o13 : BLESS_Types::BooleanEventPort;
    port o14 : BLESS_Types::BooleanEventPort;
    port o15 : BLESS_Types::BooleanEventPort;
  }

  //this mediates control between safety and operations giving safety override capability
  #blackbox part def CPAL_Mediator :> Thread {
    port halt : '~EventPort' { doc /* halt medical device operation on safety command */ }
    port malfunction : BLESS_Types::BooleanPort {
      doc /* hardware detected malfunction, such as pump overheating */
    }
    // brl 5/16/2020 split Safety_Peripherals
    port from_safety : FG::'~Safety_Peripherals' { doc /* to safety subsystem */ }
    // brl 5/17/2020
    port from_operation : FG::'~Operation_Peripherals' { doc /* from operation subsystem */ }
    //add interface to individual device drivers here
    //    driver_control : feature group FG::Driver_Control;
  }

  #blackbox part def Device_Driver :> Thread {
    port driver_control : FG::'~Driver_Control';
  }

  //Cyber-Physical System Abstraction Layer
  //holds back-end of device drivers
  #blackbox part def CPAL_Server_Process :> Process {
    port halt : '~EventPort' { doc /* halt medical device operation on safety command */ }
    port malfunction : BLESS_Types::BooleanPort {
      doc /* hardware detected malfunction, such as pump overheating */
    }
    // brl 5/16/2020 split Safety_Peripherals
    port from_safety : FG::'~Safety_Peripherals' { doc /* to safety subsystem */ }
    // brl 5/17/2020
    port from_operation : FG::'~Operation_Peripherals' { doc /* from operation subsystem */ }
    //Platform_Properties::Name => "cpal-server";
  }

  //inside this put one thread to control each device (its driver)
  #graybox part def 'CPAL_Server_Process.i' :> CPAL_Server_Process {
    part mediator : CPAL_Mediator;
    part gpio : GPIO_Control;
    //add Device_Driver thread for each device here
    //to mediator
    interface h : EventConnectionIn connect halt to mediator.halt;
    interface m : DataConnectionOut connect mediator.malfunction to malfunction;
    interface fs : FG::'~Safety_Peripherals_ConnectionIn'
        connect from_safety to mediator.from_safety {
      //AADL:  feature group from_safety <-> mediator.from_safety
    }
    interface fo : FG::'~Operation_Peripherals_ConnectionIn'
        connect from_operation to mediator.from_operation {
      //AADL:  feature group from_operation <-> mediator.from_operation
    }
    //connect control of each driver to mediator's driver_control feature group array
  }

  //this is the CPAL device driver
  //it will be implemented with Genode
  //extend this to have the logical features you need for your functional architecture
  //reference it as an Actual_Function_Binding
  #blackbox part def CPAL_Device_Driver :> Thread {
    //properties tell Platform how to use a Genode driver for it
  }

  //use this to simulate devices during development
  #graybox part def 'CPAL_Server_Process.simulation' :> CPAL_Server_Process {
    part mediator : CPAL_Mediator;
    //add a simulator (fake Device_Driver thread) for each device here
    //to mediator
    interface h : EventConnectionIn connect halt to mediator.halt;
    interface m : DataConnectionOut connect mediator.malfunction to malfunction;
    interface fs : FG::'~Safety_Peripherals_ConnectionIn'
        connect from_safety to mediator.from_safety {
      //AADL:  feature group from_safety -> mediator.from_safety
    }
    // ts:  merged into fs (the feature groups merged again)
    interface fo : FG::'~Operation_Peripherals_ConnectionIn'
        connect from_operation to mediator.from_operation {
      //AADL:  feature group from_operation <-> mediator.from_operation
    }
    //connect control of each simulator to mediator's driver_control feature group array
  }

  //example to make diagram
  #graybox part def 'CPAL_Server_Process.example' :> CPAL_Server_Process {
    part mediator : CPAL_Mediator;
    part button_driver : Device_Driver;
    part pump_driver : Device_Driver;
    part upstream_driver : Device_Driver;
    //to mediator
    interface h : EventConnectionIn connect halt to mediator.halt;
    interface m : DataConnectionOut connect mediator.malfunction to malfunction;
    interface fs : FG::'~Safety_Peripherals_ConnectionIn'
        connect from_safety to mediator.from_safety {
      //AADL:  feature group from_safety <-> mediator.from_safety
    }
    interface fo : FG::'~Operation_Peripherals_ConnectionIn'
        connect from_operation to mediator.from_operation {
      //AADL:  feature group from_operation <-> mediator.from_operation
    }
    //	--connection to individual elements of feature arrays is not supported in AADL V2
    //    bd : feature group mediator.driver_control[1] <-> button_driver.driver_control;
    //    pd : feature group mediator.driver_control[2] <-> button_driver.pump_driver;
    //    ud : feature group mediator.driver_control[3] <-> button_driver.upstream_driver;
  }
}
