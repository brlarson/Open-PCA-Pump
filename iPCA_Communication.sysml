//iPCA_Communication.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Communication.aadl
package iPCA_Communication {
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call

  #blackbox part def iPCA_Communication :> Comm::Communications {
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port to_comm : iPCA_Feature_Groups::'~Network_iPCA' :>> to_comm;
    port alarm : iPCA_Feature_Groups::'~Alarm_iPCA' :>> alarm;
    port to_safety : iPCA_Feature_Groups::Network_Alarm_Control_iPCA {
      doc /* alarm inactivation, and the loss of the network (2026-12-29) */ }
    port from_maintenance : iPCA_Feature_Groups::Maintenance_iPCA :>> from_maintenance;
  }

  #whitebox part def 'iPCA_Communication.i' :> iPCA_Communication, Comm::'Communications.i' {
    part network_controller : 'iPCA_Network_Controller.i' :>> network_controller;
    // SFS (2026-12-16):  so m_to carries Maintenance_iPCA's members
    part maintenance_processor : 'iPCA_Maintenance_Processor.i' :>> maintenance_processor;
    //Classifier_Substitution_Rule => Type_Extension;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> al : iPCA_Feature_Groups::'~Alarm_iPCA_ConnectionIn'
        connect alarm to network_controller.alarm;
    interface :>> m_to : iPCA_Feature_Groups::Maintenance_iPCA_ConnectionIn
        connect from_maintenance to maintenance_processor.from_maintenance;
    interface :>> t_c : iPCA_Feature_Groups::'~Network_iPCA_ConnectionIn'
        connect to_comm to network_controller.to_comm;
    interface t_s : iPCA_Feature_Groups::Network_Alarm_Control_iPCA_ConnectionOut
        connect network_controller.to_safety to to_safety;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_to_comm_alarm_inactivation : Forward {
      in :>> port_item = to_comm.alarm_inactivation.itm;
    }
    action forward_to_comm_halt : Forward { in :>> port_item = to_comm.halt.itm; }
    action forward_to_comm_pump_at_KVO_rate : Forward {
      in :>> port_item = to_comm.pump_at_KVO_rate.itm;
    }
    action forward_to_comm_clinician_bolus_duration : Forward {
      in :>> port_item = to_comm.clinician_bolus_duration.itm;
    }
    action forward_to_safety_alarm_inactivation : Forward {
      in :>> port_item = to_safety.alarm_inactivation.itm;
    }
    action forward_to_safety_network_lost : Forward {
      in :>> port_item = to_safety.network_lost.itm;
    }
  }

  // SFS (2026-12-16):  the maintenance processor with the iPCA maintenance feature group (AADL has
  // none of its own)
  #blackbox part def iPCA_Maintenance_Processor :> Comm::Maintenance_Processor {
    port from_maintenance : iPCA_Feature_Groups::Maintenance_iPCA :>> from_maintenance;
  }

  #whitebox part def 'iPCA_Maintenance_Processor.i' :> iPCA_Maintenance_Processor, Comm::'Maintenance_Processor.i';

  #blackbox part def iPCA_Network_Controller :> Comm::Network_Controller {
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port to_comm : iPCA_Feature_Groups::'~Network_iPCA' :>> to_comm;
    port alarm : iPCA_Feature_Groups::'~Alarm_iPCA' :>> alarm;
    port to_safety : iPCA_Feature_Groups::Network_Alarm_Control_iPCA {
      doc /* alarm inactivation, and the loss of the network (2026-12-29) */ }
  }

  #whitebox part def 'iPCA_Network_Controller.i' :> iPCA_Network_Controller, Comm::'Network_Controller.i' {
    part nit : 'iPCA_Network_Interface_Thread.i' :>> nit;
    //Classifier_Substitution_Rule => Type_Extension;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> al : iPCA_Feature_Groups::'~Alarm_iPCA_ConnectionIn' connect alarm to nit.alarm;
    interface :>> f_c : iPCA_Feature_Groups::'~Network_iPCA_ConnectionOut'
        connect nit.to_comm to to_comm;
    interface t_s : iPCA_Feature_Groups::Network_Alarm_Control_iPCA_ConnectionOut
        connect nit.to_safety to to_safety;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_to_comm_alarm_inactivation : Forward {
      in :>> port_item = to_comm.alarm_inactivation.itm;
    }
    action forward_to_comm_halt : Forward { in :>> port_item = to_comm.halt.itm; }
    action forward_to_comm_pump_at_KVO_rate : Forward {
      in :>> port_item = to_comm.pump_at_KVO_rate.itm;
    }
    action forward_to_comm_clinician_bolus_duration : Forward {
      in :>> port_item = to_comm.clinician_bolus_duration.itm;
    }
    action forward_to_safety_alarm_inactivation : Forward {
      in :>> port_item = to_safety.alarm_inactivation.itm;
    }
    action forward_to_safety_network_lost : Forward {
      in :>> port_item = to_safety.network_lost.itm;
    }
  }

  #blackbox part def iPCA_Network_Interface_Thread :> Comm::Network_Interface_Thread {
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port to_comm : iPCA_Feature_Groups::'~Network_iPCA' :>> to_comm;
    port alarm : iPCA_Feature_Groups::'~Alarm_iPCA' :>> alarm;
    port to_safety : iPCA_Feature_Groups::Network_Alarm_Control_iPCA {
      doc /* alarm inactivation, and the loss of the network (2026-12-29) */ }
    // SFS (2026-12-29):  R5.4.4(2), loss of the network
    port message_received : '~EventPort' {
      doc /* a message, any, came from the network:  from the NIC, whose interface, NIC_Interface,
        * carries nothing yet */ }
  }

  #whitebox part def 'iPCA_Network_Interface_Thread.i' :> iPCA_Network_Interface_Thread, Comm::'Network_Interface_Thread.i' {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    // SFS (2026-12-29):  finds the loss of the network, and no more:  what else the thread does is
    // not modeled
    state Network_States : StateMachine {
      state powerOn : InitialState;
      state disconnected : CompleteState;  /* wait for a message */
      state connected : CompleteState;  /* messages come */

      entry; then powerOn;

      transition begin : Transition
        first powerOn
        then disconnected;

      transition found : DispatchTransition
        first disconnected
        if Arrived(message_received)
        do action {
          first start;
          then accept AadlEvent via message_received;
          then done;
        }
        then connected;

      transition alive : DispatchTransition
        first connected
        if Arrived(message_received)
        do action {
          first start;
          then accept AadlEvent via message_received;
          then done;
        }
        then connected;

      transition lost : DispatchTransition  // no message for Network_Timeout_s
        first connected
        if Timeout(message_received, props.Network_Timeout_s)
        do action {
          first start;
          then send new AadlEvent() via to_safety.network_lost;
          then done;
        }
        then disconnected;
    }
  }

  //old network interface ports:
  //					--from network:  danger detected-stop pumping
  //			infusion_flow_rate: in data port iPCA_Types::Flow_Rate --rate to pump
  //			{BLESS::Assertion => "<<:=PUMP_RATE()>>";};
  //					--from prescription checker
  //                        patient_bolus_rate: in data port iPCA_Types::Flow_Rate {BLESS::Assertion
  //=> "<<:=PATIENT_BOLUS_RATE>>";};
  //                        square_bolus_rate: in data port iPCA_Types::Flow_Rate {BLESS::Assertion
  //=> "<<:=SQUARE_BOLUS_RATE>>";};
  //			basal_rate: in data port iPCA_Types::Flow_Rate {BLESS::Assertion => "<<:=BASAL_RATE>>";};
  //			vtbi: in data port iPCA_Types::Drug_Volume;
  //					--from patient bolus checker
  //			door_open: in data port Base_Types::Boolean;
  //					--control panel
  //                        alarm_inactivation: in data port iPCA_Types::Alarm_Signal;
  //--"On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused"
  //					--from Max_Drug_Per_Hour_Watcher
  //--    Near_Max_Drug_Per_Hour: in event port  --near maximum drug infused in any hour
  //--      {BLESS::Assertion => "<<PATIENT_NEAR_MAX_DRUG_PER_HOUR()>>";};
  //					--signals received by rate controller, or control panel
  //					--pump control
  //			prescription_okay: in event port --the prescription approved for infusion
  //			{BLESS::Assertion => "<<Rx_APPROVED()>>";};
  //                        patient_request_not_too_soon: in event port {BLESS::Assertion =>
  //"<<PATIENT_REQUEST_NOT_TOO_SOON(now)>>";};
  //                        patient_request_too_soon: in event port {BLESS::Assertion =>
  //"<<PATIENT_REQUEST_TOO_SOON(now)>>";};
  //					--from safety
  //			hw_detected_failure: in event port;
  //			stop_pumping_completely: in event port; --stop the pump
  //			pump_at_KVO_rate: in event port; --keep vein open
  //			cp_clinician_request_bolus: in event port; --square bolus request from control panel
  //			halt_infusion: in event port; --clinician pressed "stop" button
  //			begin_infusion: in event port; --clinician pressed "start" button
  //--    begin_priming: in event port;       --clinician pressed "prime" button
  //--    end_priming: in event port;         --clinician pressed "off" button
  //			at_max_drug_per_hour: in event port --at maximum drug infused in any hour
  //			{BLESS::Assertion => "<<PATIENT_AT_MAX_DRUG_PER_HOUR()>>";};
  //			Alarm: in event data port iPCA_Types::Alarm_Type; --alarm indication
  //			Warning: in event data port iPCA_Types::Warning_Type; --warning indication
  //					--reservoir
  //			cp_bolus_duration: in event data port Physical_Types::Minute;
}
