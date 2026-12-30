//iPCA_Peripherals.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Peripherals.aadl
package iPCA_Peripherals {
  doc
  /*
   * iPCA_Peripherals.aadl
   * holds mechanical components
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  //flag renames data BLESS_Types::Boolean;

  // platform peripherals
  // EMV2,
  // Physical_Types,
  #blackbox part def iPCA_Fluid :> Peripherals::Sensors_Actuators {
    port sense : iPCA_Feature_Groups::Sensing_iPCA :>> sense;
    port act : iPCA_Feature_Groups::Actuation_iPCA :>> act;
    // brl 5/16/2020 split Safety_Peripherals
    port from_safety : iPCA_Feature_Groups::'~Safety_Peripherals_iPCA' :>> from_safety;
    // brl 5/17/2020
    port from_operation : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA' :>> from_operation;
    //old PCA pump model signals put into feature groups
    //    request_bolus: out event port;  --patient has pressed the button requesting a bolus
    //    low_reservoir: out event port;  --warning: little drug left
    //    empty_reservoir: out event port;  --alarm: (almost) no drug left
    //  (2026-12-30:  no sensor measures the drug left:  Reservoir_Volume_Tracker calculates it)
    //    door_open: out data port Base_Types::Boolean;  --reservoir door is open
    //    door_closed: out event port;  --door was closed
    //    pump_too_hot: out event port;        --pump hot alarm
    //    upstream_flow_rate: out data port iPCA_Types::Flow_Rate;  --measured drug flow rate
    //    upstream_occlusion: out event port;  --upstream occlusion detected
    //    downstream_flow_rate: out data port iPCA_Types::Flow_Rate  --measured drug flow rate
    //       {BLESS::Assertion=>"<<:=MEASURED_FLOW_RATE>>";};
    //    downstream_occlusion: out event port;		--downstream blockage detected
    //    bubble_detected: out event port;	    --bubble detected in line
    //flows: drug_to_patient: flow source act.drug_outlet;
    //Classifier_Substitution_Rule => Type_Extension;
    //annex EMV2 (error model, 14 lines) omitted:  AADL++ has no error model annex
  }

  #graybox part def 'iPCA_Fluid.i' :> iPCA_Fluid, Peripherals::'Sensors_Actuators.i' {
    part button : Patient_Button_func;
    part reservoir : Drug_Reservoir_func;
    part pump : Mechanical_Pump_func;
    part upstream : Upstream_Monitor_func;
    part downstream : Downstream_Monitor_func;
    //			cpal: refined to process iPCA_CPAL.i;
    // patient button
    interface b_p : EventConnectionIn connect sense.patient_button_press to button.button_press {
      //AADL:  port sense.patient_button_press -> button.button_press
    }
    // brl 5/17/2020
    interface r_b : EventConnectionOut
        connect button.request_bolus to from_operation.request_bolus {
      //AADL:  port button.request_bolus -> to_operation.request_bolus
    }
    // reservoir
    //		fill : port act.fill_reservoir -> reservoir.fill_reservoir;
    //                r_u : port reservoir.drug_outlet -> upstream.drug_intake;  --drug from
    //reservoir to upstream monitor
    // brl 5/17/2020
    interface d_o : DataConnectionOut connect reservoir.door_open to from_operation.door_open {
      //AADL:  port reservoir.door_open -> to_operation.door_open
    }
    interface d_c : EventConnectionOut connect reservoir.door_closed to from_operation.door_closed {
      //AADL:  port reservoir.door_closed -> to_operation.door_closed
    }
    interface d_op : EventConnectionOut
        connect reservoir.door_opened to from_safety.door_opened;  //added 2026-12-29
    //			f_r: port act.fill_reservoir -> reservoir.fill_reservoir;
    // upstream monitor
    //		u_p : port upstream.drug_outlet -> pump.drug_intake;
    interface u_f_r : DataConnectionOut
        connect upstream.upstream_flow_rate to from_safety.upstream_flow_rate {
      //AADL:  port upstream.upstream_flow_rate -> to_safety.Upstream_Flow_Rate
    }
    interface u_f_o : DataConnectionOut  //for the volume left in the reservoir, 2026-12-30
        connect upstream.upstream_flow_rate to from_operation.upstream_flow_rate;
    interface u_ocl : EventConnectionOut
        connect upstream.upstream_occlusion to from_safety.upstream_occlusion {
      //AADL:  port upstream.upstream_occlusion -> to_safety.upstream_occlusion
    }
    // mechanical pump
    //		p_d : port pump.drug_outlet -> downstream.drug_intake;
    interface r : DataConnectionIn connect from_operation.infusion_flow_rate to pump.rate {
      //AADL:  port from_operation.infusion_flow_rate -> pump.rate
    }
    interface h : EventConnectionIn connect halt to pump.halt;
    interface p_t_h : EventConnectionOut connect pump.pump_too_hot to from_safety.pump_too_hot {
      //AADL:  port pump.pump_too_hot -> to_safety.Pump_Too_Hot
    }
    // downstream monitor
    //		d_p : port downstream.drug_outlet -> act.drug_outlet;  --drug to patient
    interface d_f_r : DataConnectionOut
        connect downstream.downstream_flow_rate to from_safety.downstream_flow_rate {
      //AADL:  port downstream.downstream_flow_rate -> to_safety.Downstream_Flow_Rate
    }
    interface d_ocl : EventConnectionOut
        connect downstream.downstream_occlusion to from_safety.downstream_occlusion {
      //AADL:  port downstream.downstream_occlusion -> to_safety.downstream_occlusion
    }
    interface b_d : EventConnectionOut connect downstream.bubble_detected to from_safety.bubble {
      //AADL:  port downstream.bubble_detected -> to_safety.bubble
    }
    //	flows
    //	  dtp : end to end flow
    //	    reservoir -> r_u -> upstream -> u_p -> pump -> p_d -> downstream;
    //			cpal_safety: feature group cpal.from_safety <-> from_safety;
    //			cpal_op: feature group cpal.from_operation <-> from_operation;
    //			cpal_halt: feature halt -> cpal.halt;
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_from_operation_infusion_flow_rate : Forward {
      in :>> port_item = from_operation.infusion_flow_rate.itm;
    }
    action forward_halt : Forward { in :>> port_item = halt.itm; }
    action forward_sense_patient_button_press : Forward {
      in :>> port_item = sense.patient_button_press.itm;
    }
    action forward_from_operation_door_closed : Forward {
      in :>> port_item = from_operation.door_closed.itm;
    }
    action forward_from_operation_door_open : Forward {
      in :>> port_item = from_operation.door_open.itm;
    }
    action forward_from_operation_request_bolus : Forward {
      in :>> port_item = from_operation.request_bolus.itm;
    }
    action forward_from_safety_bubble : Forward { in :>> port_item = from_safety.bubble.itm; }
    action forward_from_safety_downstream_flow_rate : Forward {
      in :>> port_item = from_safety.downstream_flow_rate.itm;
    }
    action forward_from_safety_downstream_occlusion : Forward {
      in :>> port_item = from_safety.downstream_occlusion.itm;
    }
    action forward_from_operation_upstream_flow_rate : Forward {
      in :>> port_item = from_operation.upstream_flow_rate.itm;
    }
    action forward_from_safety_door_opened : Forward {
      in :>> port_item = from_safety.door_opened.itm;
    }
    action forward_from_safety_pump_too_hot : Forward {
      in :>> port_item = from_safety.pump_too_hot.itm;
    }
    action forward_from_safety_upstream_flow_rate : Forward {
      in :>> port_item = from_safety.upstream_flow_rate.itm;
    }
    action forward_from_safety_upstream_occlusion : Forward {
      in :>> port_item = from_safety.upstream_occlusion.itm;
    }
  }

  //this is the FUNCTIONAL button provided to patients to request more drug
  //it is bound to iPCA_Hardware::Patient_Button.i
  #blackbox part def Patient_Button_func :> Abstract {
    port button_press : '~EventPort' { doc /* physically depressing the button */ }
    port request_bolus : EventPort {
      doc /* patient has pressed the button requesting a bolus */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true >>";
        doc /* Not in BLESS (Patient_Button_func has no BLESS annex):  request_bolus is sent when
          * the patient requests a bolus, what Patient_Bolus_Checker's patient_button_request
          * assumes (2026-12-08) */}
    }
    //annex EMV2 (error model, 23 lines) omitted:  AADL++ has no error model annex
    // end of error model
  }

  #whitebox part def 'Patient_Button_func.i' :> Patient_Button_func;

  //this is the FUNCTIONAL drug reservoir
  //it is bound to iPCA_Hardware::Drug_Reservoir.i
  #blackbox part def Drug_Reservoir_func :> Abstract {
    doc /* It holds the drug, and senses its door.  Until 2026-12-30 it had the ports low_reservoir
      * and empty_reservoir, but nothing to measure its contents with;  Reservoir_Volume_Tracker
      * (iPCA_Operation_Threads) now calculates them, and sends both. */
    port door_open : BLESS_Types::BooleanPort { doc /* reservoir door is open */ }
    port door_closed : EventPort { doc /* door was closed */ }
    port door_opened : EventPort {
      doc /* door was opened (R6.2.0(8), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::DOOR_OPEN,now]] = true >>";}
    }
    //annex EMV2 (error model, 25 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Drug_Reservoir_func.i' :> Drug_Reservoir_func;

  //this is the FUNCTIONAL physical pump that move the drug
  //it is bound to iPCA_Hardware::Mechanical_Pump.i
  #blackbox part def Mechanical_Pump_func :> Abstract {
    @Assert{k=AssertKind::guaranty; f="<< realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) = "+
      "realOf(I[[rate::itm::value,now]]) >>";
      doc /* Not in BLESS (Mechanical_Pump_func has no BLESS annex):  the pump infuses at the rate
        * it is given at rate, so the drug flows out at drug_outlet at it (2026-12-08).  BLESS's
        * INFUSION_RATE is "within tolerance of commanded and measured rates";  this contract
        * idealizes the tolerance to none.  No proof reads a part's guaranty:  the end-to-end
        * proof that the rate reaches the patient (InfusionRate.lean) states it, relied on. */}
    port rate : iPCA_Types::'~FlowRatePort' {
      doc /* rate to pump */
      @Assert{k=AssertKind::value; f="<< rateValue : := PUMP_RATE() >>";}
    }
    port halt : '~EventPort' {
      doc /* stop pumping */
      @Assert{k=AssertKind::'assume'; f="<< STOP_PUMP() >>";}
    }
    port pump_too_hot : EventPort { doc /* pump hot alarm */ }
    //annex EMV2 (error model, 22 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Mechanical_Pump_func.i' :> Mechanical_Pump_func;

  //this is the FUNCTIONAL fluid monitor between the reservoir and the pump
  //it is bound to iPCA_Hardware::Upstream_Monitor.i
  #blackbox part def Upstream_Monitor_func :> Abstract {
    port upstream_flow_rate : iPCA_Types::FlowRatePort {
      doc /* measured drug flow rate */
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
    port upstream_occlusion : EventPort { doc /* upstream occlusion detected */ }
    //annex EMV2 (error model, 20 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Upstream_Monitor_func.i' :> Upstream_Monitor_func;

  //this is the FUNCTIONAL fluid monitor between the pump and the patient
  //it is bound to iPCA_Hardware::Downstream_Monitor.i
  #blackbox part def Downstream_Monitor_func :> Abstract {
    port downstream_flow_rate : iPCA_Types::FlowRatePort {
      doc /* measured drug flow rate */
      //BLESS::Value => "<<returns quantity mlph := MEASURED_FLOW_RATE>>"
      @Assert{k=AssertKind::value; f="<< downstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>";}
    }
    port downstream_occlusion : EventPort { doc /* downstream blockage detected */ }
    port bubble_detected : EventPort { doc /* bubble detected in line */ }
    //annex EMV2 (error model, 28 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Downstream_Monitor_func.i' :> Downstream_Monitor_func;

  #blackbox part def iPCA_CPAL :> CPAL::CPAL_Server_Process {
    //                        from_safety: refined to feature group inverse of
    //iPCA_Feature_Groups::Safety_Peripherals_iPCA;
    // brl 5/17/2020
    port from_operation : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA' :>> from_operation;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'iPCA_CPAL.i' :> iPCA_CPAL, CPAL::'CPAL_Server_Process.i' {
    // SFS (2026-12-16):  the iPCA mediator, so fo carries Operation_Peripherals_iPCA's members
    part mediator : iPCA_Services::'iPCA_CPAL_Mediator.i' :>> mediator;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> fo : iPCA_Feature_Groups::'~Operation_Peripherals_iPCA_ConnectionIn'
        connect from_operation to mediator.from_operation;
  }
}
