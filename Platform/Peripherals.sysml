//Peripherals.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Peripherals.aadl
package Peripherals {
  doc
  /*
   * Peripherals.aadl
   * devices that perform the medical function of the device
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data BLESS_Types::Boolean;

  //AADL data model
  //platform feature groups
  //	  CPAL,  --cyber-physical access layer
  #blackbox part def Sensors_Actuators :> System {
    port sense : FG::Sensing { doc /* sensors */ }
    port act : FG::Actuation { doc /* actuators */ }
    //connection to cpu
    port gpio : RequiresBusAccess { in ref :>> type : Buses::GPIO; }
    //power
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    //test interface
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
    port halt : '~EventPort' { doc /* halt medical device operation on safety command */ }
    port malfunction : BLESS_Types::BooleanPort {
      doc /* hardware detected malfunction, such as pump overheating */
    }
    // brl 5/16/2020 split Safety_Peripherals
    port from_safety : FG::'~Safety_Peripherals';
    // brl 5/17/2020
    port from_operation : FG::'~Operation_Peripherals';
  }

  //this will be filled by actual medical device's ABSTRACT sensor and actuators
  //this is part of the functional architecture
  #whitebox part def 'Sensors_Actuators.i' :> Sensors_Actuators;
}
