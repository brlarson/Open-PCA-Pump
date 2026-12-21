//iPCA_Buses.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Buses.aadl
package iPCA_Buses {
  private import AADLpp::*;
  private import ScalarValues::*;

  #blackbox part def iPCA_System_Bus :> Buses::System_Bus;

  #whitebox part def 'iPCA_System_Bus.i' :> iPCA_System_Bus;

  #blackbox part def Internal_Bus :> Bus;

  #whitebox part def 'Internal_Bus.i' :> Internal_Bus;

  #blackbox part def Power_Bus :> Buses::Power_Supply;

  #whitebox part def 'Power_Bus.i' :> Power_Bus, Buses::'Power_Supply.i';

  #blackbox part def Internal_Maintenance_Bus :> Bus;
}
