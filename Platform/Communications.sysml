//Communications.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Communications.aadl
package Comm {
  doc
  /*
   * Communications.aadl
   * performs all non-GUI communication in functional architecture
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //feature groups
  #blackbox part def Communications :> System {
    // brl 5/16/2020
    port to_comm : FG::'~Operation_Comm' { doc /* communicate with communications subsystem */ }
    port alarm : FG::'~Alarm_Indication';
    // brl 5/16/2020
    port from_maintenance : FG::Maintenance;
    port get_fault_log : EventPort { doc /* read the fault log */ }
    port the_fault_log : Safety::'~Fault_RecordsPort' { doc /* stored error records */ }
    port to_network : RequiresBusAccess { in ref :>> type : Buses::CAT5; }
    port jack : RequiresBusAccess {
      in ref :>> type : Buses::Maintenance_Bus;
      doc /* physical jack to connect to maintenance controller */
    }
  }

  #whitebox part def 'Communications.i' :> Communications {
    part network_controller : 'Network_Controller.i';
    part maintenance_processor : 'Maintenance_Processor.i';
    part nic : 'NIC.i';
    connection n connect to_network to nic.to_network {
      //AADL:  bus access to_network -> nic.to_network
    }
    connection j connect jack to maintenance_processor.jack {
      //AADL:  bus access jack -> maintenance_processor.jack
    }
    interface ni : FG::'~NIC_Interface_Connection'
        connect network_controller.to_nic to nic.nic_interface {
      //AADL:  feature group network_controller.to_nic <-> nic.nic_interface
    }
    interface t_c : FG::'~Operation_Comm_ConnectionIn'
        connect to_comm to network_controller.to_comm {
      //AADL:  feature group to_comm -> network_controller.to_comm
    }
    // f_c:  merged into t_c (the feature groups merged again)
    interface al : FG::'~Alarm_Indication_ConnectionIn' connect alarm to network_controller.alarm {
      //AADL:  feature group alarm <-> network_controller.alarm
    }
    interface m_to : FG::Maintenance_ConnectionIn
        connect from_maintenance to maintenance_processor.from_maintenance {
      //AADL:  feature group to_maintenance -> maintenance_processor.to_maintenance
    }
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm_alarm : Forward { in :>> port_item = alarm.alarm.itm; }
    action forward_alarm_info : Forward { in :>> port_item = alarm.info.itm; }
    action forward_alarm_warning : Forward { in :>> port_item = alarm.warning.itm; }
    action forward_from_maintenance_get_event_log : Forward {
      in :>> port_item = from_maintenance.get_event_log.itm;
    }
    action forward_from_maintenance_get_security_log : Forward {
      in :>> port_item = from_maintenance.get_security_log.itm;
    }
    action forward_from_maintenance_load_drug_library : Forward {
      in :>> port_item = from_maintenance.load_drug_library.itm;
    }
    action forward_from_maintenance_the_event_log : Forward {
      in :>> port_item = from_maintenance.the_event_log.itm;
    }
    action forward_from_maintenance_the_security_log : Forward {
      in :>> port_item = from_maintenance.the_security_log.itm;
    }
  }

  //network controller is driver for NIC
  #blackbox part def Network_Controller :> Process {
    //control external communication on network
    // brl 5/16/2020
    port to_comm : FG::'~Operation_Comm' { doc /* communicate with communications subsystem */ }
    //  	external : requires bus access  Buses::CAT5;   --physical connection to external network
    port alarm : FG::'~Alarm_Indication' { doc /* alarm and waring signals */ }
    port to_nic : FG::'~NIC_Interface';
  }

  #whitebox part def 'Network_Controller.i' :> Network_Controller {
    part firewall : 'Firewall.i';
    part nit : 'Network_Interface_Thread.i';
    // brl 5/16/2020
    interface f_c : FG::'~Operation_Comm_ConnectionOut' connect nit.to_comm to to_comm {
      //AADL:  feature group nit.from_comm -> from_comm
    }
    // t_c:  merged into f_c (the feature groups merged again)
    interface al : FG::'~Alarm_Indication_ConnectionIn' connect alarm to nit.alarm {
      //AADL:  feature group alarm -> nit.alarm
    }
    interface tn : FG::'~NIC_Interface_ConnectionIn' connect to_nic to nit.to_nic {
      //AADL:  feature group to_nic -> nit.to_nic
    }
    interface dns : FG::'~DNS_Proxy_Interface_Connection' connect nit.dns to firewall.dns {
      //AADL:  feature group nit.dns <-> firewall.dns
    }
    interface ts : FG::'~Time_Synch_Interface_Connection'
        connect nit.timesync to firewall.timesync {
      //AADL:  feature group nit.timesync <-> firewall.timesync
    }
    interface net : FG::'~Network_Proxy_Interface_Connection' connect nit.net to firewall.net {
      //AADL:  feature group nit.net <-> firewall.net
    }
    interface sl : FG::'~Syslog_Interface_Connection' connect nit.syslog to firewall.syslog {
      //AADL:  feature group nit.syslog <-> firewall.syslog
    }
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm_alarm : Forward { in :>> port_item = alarm.alarm.itm; }
    action forward_alarm_info : Forward { in :>> port_item = alarm.info.itm; }
    action forward_alarm_warning : Forward { in :>> port_item = alarm.warning.itm; }
  }

  //maintenance processor is hardware for talking to the external maintenance controller used by
  //technicians
  #blackbox part def Maintenance_Processor :> Device {
    //provides non-functional communication for logs, security provisioning etc.
    // brl 5/16/2020
    port from_maintenance : FG::Maintenance;
    port jack : RequiresBusAccess {
      in ref :>> type : Buses::Maintenance_Bus;
      doc /* physical jack to connect to maintenance controller */
    }
  }

  #whitebox part def 'Maintenance_Processor.i' :> Maintenance_Processor;

  #blackbox part def NIC :> Device {
    port to_network : RequiresBusAccess { in ref :>> type : Buses::CAT5; }
    port nic_interface : FG::NIC_Interface;
  }

  #whitebox part def 'NIC.i' :> NIC;

  #blackbox part def Network_Interface_Thread :> Thread {
    port alarm : FG::'~Alarm_Indication';
    // brl 5/16/2020
    port to_comm : FG::'~Operation_Comm' { doc /* communicate with communications subsystem */ }
    port to_nic : FG::'~NIC_Interface';
    //firewall
    port syslog : FG::'~Syslog_Interface';
    port timesync : FG::'~Time_Synch_Interface';
    port dns : FG::'~DNS_Proxy_Interface';
    port net : FG::'~Network_Proxy_Interface';
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);
  }

  #whitebox part def 'Network_Interface_Thread.i' :> Network_Interface_Thread;

  //provide firewall for network interface
  //includes networking API including TCP/IP stack
  #blackbox part def Firewall :> ThreadGroup {
    port syslog : FG::Syslog_Interface;
    port timesync : FG::Time_Synch_Interface;
    port dns : FG::DNS_Proxy_Interface;
    port net : FG::Network_Proxy_Interface;
  }

  #graybox part def 'Firewall.i' :> Firewall {
    part log : Syslog_Service;
    part ts : Time_Synch_Service;
    part d : DNS_Proxy_Service;
    part i : Network_Proxy_Service;
    part s : TCP_IP_Stack;
    part e : Ethernet_Device_Driver;
    interface sl : FG::Syslog_Interface_ConnectionIn connect syslog to log.syslog {
      //AADL:  feature group syslog <-> log.syslog
    }
    interface sy : FG::Time_Synch_Interface_ConnectionIn connect timesync to ts.synch {
      //AADL:  feature group timesync <-> ts.synch
    }
    interface dn : FG::DNS_Proxy_Interface_ConnectionIn connect dns to d.dns {
      //AADL:  feature group dns <-> d.dns
    }
    interface ic : FG::Network_Proxy_Interface_ConnectionIn connect net to i.net {
      //AADL:  feature group net <-> i.net
    }
    interface st : FG::TCP_Socket_Connection connect log.tcp to s.syslog_tcp;
    interface tu : FG::UDP_Socket_Connection connect ts.udp to s.synch_udp;
    interface du : FG::UDP_Socket_Connection connect d.udp to s.dns_udp;
    interface it : FG::TCP_Socket_Connection connect i.tcp to s.tcp;
    interface se : FG::NIC_Interface_Connection connect s.nic to e.nic;
  }

  #blackbox part def Syslog_Service :> Thread {
    port syslog : FG::Syslog_Interface;
    port tcp : FG::TCP_Socket;
  }

  #whitebox part def 'Syslog_Service.i' :> Syslog_Service;

  #blackbox part def Time_Synch_Service :> Thread {
    port synch : FG::Time_Synch_Interface;
    port udp : FG::UDP_Socket;
  }

  #whitebox part def 'Time_Synch_Service.i' :> Time_Synch_Service;

  #blackbox part def DNS_Proxy_Service :> Thread {
    port dns : FG::DNS_Proxy_Interface;
    port udp : FG::UDP_Socket;
  }

  #whitebox part def 'DNS_Proxy_Service.i' :> DNS_Proxy_Service;

  #blackbox part def Network_Proxy_Service :> Thread {
    port net : FG::Network_Proxy_Interface;
    port tcp : FG::TCP_Socket;
  }

  #whitebox part def 'Network_Proxy_Service.i' :> Network_Proxy_Service;

  #blackbox part def TCP_IP_Stack :> ThreadGroup {
    port syslog_tcp : FG::'~TCP_Socket';
    port synch_udp : FG::'~UDP_Socket';
    port dns_udp : FG::'~UDP_Socket';
    port tcp : FG::'~TCP_Socket';
    port nic : FG::NIC_Interface;
  }

  #whitebox part def 'TCP_IP_Stack.i' :> TCP_IP_Stack;

  #blackbox part def Ethernet_Device_Driver :> Thread {
    port nic : FG::'~NIC_Interface';
  }

  #whitebox part def 'Ethernet_Device_Driver.i' :> Ethernet_Device_Driver;

  //--domain name server masking
  //process DNSmasq_Process
  //  features
  //    dns_server: in out data port;
  //end DNSmasq_Process;
  //
  //process implementation DNSmasq_Process.i
  //end DNSmasq_Process.i;
  //
  //--name resolver
  //process Resolver_Process
  //  features
  //    dns_client: in out data port;
  //end Resolver_Process;
  //
  //process implementation Resolver_Process.i
  //end Resolver_Process.i;
}
