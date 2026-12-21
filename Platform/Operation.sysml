//Operation.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Operation.aadl
package Operation {
  doc
  /*
   * Operation.aadl
   * operation contains most of the functionality of the device
   * the user interface and security subsystem are part of operation
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //operation subsystem
  #blackbox part def Operation :> System {
    //operation subsystem
    //brl 5/17/2020
    port to_safety : FG::Operation_Safety { doc /* communicate with safety subsystem */ }
    //brl 5/17/2020
    port to_peripherals : FG::Operation_Peripherals { doc /* command sensors/actuators */ }
    port from_power : FG::'~Power_to_Operation' { doc /* communicate with power subsystem */ }
    // brl 5/16/2020 split feature group Operation_GUI
    port to_user : FG::Operation_GUI { doc /* user interface */ }
    port from_maintenance : FG::'~Maintenance' {
      doc /* only uses a subset of maintenance signals */
    }
    // brl 5/16/2020 split Operation_Comm
    port to_comm : FG::Operation_Comm { doc /* communicate with communications subsystem */ }
    port alarm : FG::'~Alarm_Indication' { doc /* alarm and waring signals */ }
    port crypto_control : FG::'~Crypto_Control';
  }

  #whitebox part def 'Operation.i' :> Operation;
}
