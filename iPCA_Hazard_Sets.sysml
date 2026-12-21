//iPCA_Hazard_Sets.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Hazard_Sets.aadl
package iPCA_Hazard_Sets {
  doc
  /*
   * this package assigns error probabilities so that different analyses with different probabilities
   * can be easily arranged
   * applies to ^func.sensors_actuators.button@fail;
   * ^ escapes EMV2 to core language, @ descends back into EMV2
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //dummy component type that iPCA_Hazard_Sets::PCA_Pump_System
  //is the same asiPCA_Medical_Device::PCA_Pump_System
  #blackbox part def PCA_Pump_System :> iPCA_Medical_Device::PCA_Pump_System;

  //extend the main system implementation with assignments for probabilities
  #whitebox part def 'PCA_Pump_System.i2' :> PCA_Pump_System, iPCA_Medical_Device::'PCA_Pump_System.i' {
    //annex EMV2 (error model, 14 lines) omitted:  AADL++ has no error model annex
  }
}
