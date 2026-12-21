//Separation.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Separation.aadl
package Separation {
  doc
  /*
   * Virtual_Machines.aadl
   * virtual machines containing software (including device drivers)
   * connected by virtual buses
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //virtual platform
  #blackbox part def VP :> System;

  #whitebox part def 'VP.sel4' :> VP;

  #whitebox part def 'VP.xen' :> VP {
    //hypervisor runs in dom0
    part dom0 : 'hypervisor.i';
    //main device control & coordination
    part control_vm : 'x.i';
    //  CPAL (Cyber-Physical System Abstraction Layer) -- drivers for sensors, actuators, etc.
    part cpal_vm : 'x.i';
    //firewall protecting connection to hospital network
    part firewall_vm : 'x.i';
    //medical function
    part operation_vm : 'x.i';
    //safety subsystem
    part safety_vm : 'x.i';
    //virtual networks
    part xenbr0 : vb;
    part xenbr1 : vb;
    part xenbr2 : vb;
    part xenbr3 : vb;
    part xenbr4 : vb;
    part xenbr5 : vb;
    connection fw0 connect xenbr0 to firewall_vm.eth0 {
      //AADL:  virtual bus access xenbr0 <-> firewall_vm.eth0
    }
    connection fw1 connect xenbr1 to firewall_vm.eth1 {
      //AADL:  virtual bus access xenbr1 <-> firewall_vm.eth1
    }
    connection s1 connect xenbr1 to safety_vm.eth0 {
      //AADL:  virtual bus access xenbr1 <-> safety_vm.eth0
    }
    connection cp2 connect xenbr2 to cpal_vm.eth0 {
      //AADL:  virtual bus access xenbr2 <-> cpal_vm.eth0
    }
    connection s2 connect xenbr2 to safety_vm.eth1 {
      //AADL:  virtual bus access xenbr2 <-> safety_vm.eth1
    }
    connection op3 connect xenbr3 to operation_vm.eth0 {
      //AADL:  virtual bus access xenbr3 <-> operation_vm.eth0
    }
    connection s3 connect xenbr3 to safety_vm.eth2 {
      //AADL:  virtual bus access xenbr3 <-> safety_vm.eth2
    }
    connection cp4 connect xenbr4 to cpal_vm.eth1 {
      //AADL:  virtual bus access xenbr4 <-> cpal_vm.eth1
    }
    connection op4 connect xenbr4 to operation_vm.eth1 {
      //AADL:  virtual bus access xenbr4 <-> operation_vm.eth1
    }
    connection c5 connect xenbr5 to control_vm.xenbr5 {
      //AADL:  virtual bus access xenbr5 <-> control_vm.xenbr5
    }
    connection op5 connect xenbr4 to operation_vm.eth2 {
      //AADL:  virtual bus access xenbr4 <-> operation_vm.eth2
    }
    // Bind virtual machines to hypervisor
    //Actual_Processor_Binding => (reference (dom0)) applies to control_vm;
    //Actual_Processor_Binding => (reference (dom0)) applies to firewall_vm;
    //Actual_Processor_Binding => (reference (dom0)) applies to cpal_vm;
    //Actual_Processor_Binding => (reference (dom0)) applies to safety_vm;
    //Actual_Processor_Binding => (reference (dom0)) applies to operation_vm;
  }

  //Xen virtual processor
  #blackbox part def x :> VirtualProcessor {
    port eth0 : RequiresVirtualBusAccess { in ref :>> type : vb; }
    port eth1 : RequiresVirtualBusAccess { in ref :>> type : vb; }
    port eth2 : RequiresVirtualBusAccess { in ref :>> type : vb; }
    port xenbr5 : RequiresVirtualBusAccess { in ref :>> type : vb; }
  }

  #whitebox part def 'x.i' :> x;

  //Xen virtual bus
  #blackbox part def vb :> VirtualBus;

  //Xen hypervisor
  #blackbox part def hypervisor :> VirtualProcessor;

  #whitebox part def 'hypervisor.i' :> hypervisor;
}
