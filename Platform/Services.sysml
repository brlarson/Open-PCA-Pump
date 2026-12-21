//Services.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Services.aadl
package Services {
  doc
  /*
   * Services.aadl
   * platform services
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  #blackbox part def Platform_Services :> System;

  #whitebox part def 'Platform_Services.i' :> Platform_Services {
    part cpal : CPAL::'CPAL_Server_Process.i';
    //	connections
    //cpal conections
    //	  h : port halt -> cpal.halt;
    //	  m : port cpal.malfunction -> malfunction;
    //	  fs : feature group from_safety <-> cpal.from_safety;
    //	  fo : feature group from_operation <-> cpal.from_operation;
  }
}
