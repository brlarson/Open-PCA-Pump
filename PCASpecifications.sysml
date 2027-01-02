//PCASpecifications.sysml
//the Open PCA Pump's formal specifications, its low-level requirements stated by @Assert
package PCASpecifications {
  doc
  /*
   * The Open PCA Pump's specifications:  the low-level requirements its design states formally,
   * each a requirement usage of the SFS library's Specification, in the requirement def
   * Open_PCA_Pump_Specifications, whose subject is the pump.  Each states, by its own
   * @Assert, a formula of the design, copied from the @Assert of the design element that
   * implements it (its subject), whose file a comment gives;  ties it to the
   * requirement of PCARequirements it expresses;  and names the theorems of the pump's Lean
   * proofs (Lean/*.lean, by their full Lean names) that prove it (proof) and that depend on it
   * (usedBy).  The Proof Assistant reads the design's @Assert, not this copy:  change the two
   * together.
   *
   * What is here:  every formula a part promises, which the part implements, so the
   * proofs of its environment may rely on it:
   *   - each port guaranty, on the part that implements it:  a guaranty a container or a
   *     feature group restates across a delegation (Operation_Process.i's, Operation_Thread_
   *     Group.i's, User_Interface_iPCA's patient_request_not_too_soon, ...) is the same
   *     guaranty, whose connection's VC is from the part at its end, so not here again;
   *   - each part invariant (not a loop invariant, which is a step of a proof);
   *   - each output port's value (k=value) of the threads the Proof Assistant proves:  the
   *     rate Rate_Controller sends the pump, the prescription's values Prescription_Checker
   *     sends.
   * Not here:  the assumptions (k='assume'), which the part's environment implements, not the
   * part;  the input ports' values, which are assumptions;  the formulas of a proof outline
   * (pre, post, state assertions), which are how a thread meets its specifications, not
   * specifications;  and the definitions (no k), which give a specification's terms meaning.
   *
   * proof:  the thread's correctness theorem (DL.DL_correct, ...), whose VCs include each send
   * at the port, which must make its guaranty or value true (ReduceAtomic's SendEventPort,
   * SendDataPort), and each transition, which must keep the invariant.  A specification with no
   * proof is of a part with no behavior the Proof Assistant proves:  a blackbox device
   * (Mechanical_Pump_func, the error detector, the patient button), a thread with no BLESS
   * annex (UI_Thread), or the security subsystem:  the proofs rely on it, unproved.
   * Boss_Thread is proved since 2026-12-29, and also checked for conformance to the use cases
   * (BossConformance).
   *
   * usedBy:  the composition VCs (SYS_0.lean) of the connections that start at the port, each
   * proving the assumption of the port at the connection's other end from the guaranty or
   * value, the correctness theorem of the component that owns the connection (SYS.lean), and
   * the whole-system theorems that carry it further (StopPump.lean, InfusionRate.lean,
   * Values.lean, FlowCheck.lean, AlertSequence.lean, PowerOn.lean, HazardsAnswered.lean).  WholeSystem.OpenPCA_correct, which every thread's and component's
   * correctness theorem goes into, depends on them all, and is not named on each.  A
   * specification with no usedBy is not relied on by another proof:  its port's connections
   * end at ports with no assumption (the boss, the alarm thread's warnings, the GUI).
   */

  private import Assert::*;
  private import AssertKinds::*;
  private import Specifications::*;

  requirement def Open_PCA_Pump_Specifications {
    doc /* the specifications of one Open PCA Pump, its subject, each expressing one of that pump's
      * requirements */
    subject pump : iPCA_Medical_Device::PCA_Pump_System;
    ref requirement reqs : PCARequirements::Open_PCA_Pump_Requirements {
      doc /* that pump's requirements */
      subject :>> pump = Open_PCA_Pump_Specifications::pump;
    }

    // Operation:  the boss, the prescription checker and the drug library

    requirement Boss_Thread_begin_infusion : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";}
      // iPCA_Boss.sysml:  infusion begins only with the prescription checked (RxOKAY)
      subject design = iPCA_Boss::Boss_Thread::begin_infusion meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.drug_library_checking;
      attribute :>> proof = "BT.BT_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.bi",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "PowerOn.begin_infusion_reaches");
    }

    requirement Prescription_Checker_prescription_okay : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::prescription_okay
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.drug_library_checking;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.rxok",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct");
    }

    requirement Prescription_Checker_soft_limit_warning : Specification {
      @Assert{k=AssertKind::guaranty; f="<< SOFT_LIMIT_VIOLATED() >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::soft_limit_warning
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.soft_limit_confirmation;
      attribute :>> proof = "PC.PC_correct";
    }

    requirement Prescription_Checker_hard_limit_violated : Specification {
      @Assert{k=AssertKind::guaranty; f="<< HARD_LIMIT_VIOLATED() >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::hard_limit_violated
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.hard_limit;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_7",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Prescription_Checker_get_drug_record : Specification {
      @Assert{k=AssertKind::value;
        f="<< get_drug_recordValue : := "+
          "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
      // iPCA_Operation_Threads.sysml:  the drug record asked for is the prescription's drug's
      subject design = iPCA_Operation_Threads::Prescription_Checker::get_drug_record
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.drug_in_library;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Process.i.gdr_value",
          "SYS.Operation_Process_i.Operation_Process_i_correct");
    }

    requirement Prescription_Checker_vtbi : Specification {
      @Assert{k=AssertKind::value;
        f="<< vtbiValue : := "+
          "realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::vtbi meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.vtb_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.vtb_value_source",
          "Values.vtb_value_reaches");
    }

    requirement Prescription_Checker_square_bolus_rate : Specification {
      @Assert{k=AssertKind::value;
        f="<< square_bolus_rateValue : := realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::square_bolus_rate
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.sbr_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.sbr_value_source",
          "Values.sbr_value_reaches");
    }

    requirement Prescription_Checker_patient_bolus_rate : Specification {
      @Assert{k=AssertKind::value;
        f="<< patient_bolus_rateValue : := realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::patient_bolus_rate
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.pbr_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.pbr_value_source",
          "Values.pbr_value_reaches");
    }

    requirement Prescription_Checker_basal_rate : Specification {
      @Assert{k=AssertKind::value;
        f="<< basal_rateValue : := "+
          "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::basal_rate meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.bar_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.bar_value_source",
          "Values.bar_value_reaches");
    }

    requirement Prescription_Checker_minimum_time_between_bolus : Specification {
      @Assert{k=AssertKind::value;
        f="<< minimum_time_between_bolusValue : := realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::minimum_time_between_bolus
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.mtbb_value",
          "SYS_0.Operation_Thread_Group.i.mtbr_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.mtbb_value_source",
          "Values.mtbb_value_reaches");
    }

    requirement Prescription_Checker_max_drug_per_hour : Specification {
      @Assert{k=AssertKind::value;
        f="<< max_drug_per_hourValue : := realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Prescription_Checker::max_drug_per_hour
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.device_parameters;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.mdh_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.mdh_value_source",
          "Values.mdh_value_reaches");
    }

    requirement Drug_Library_Thread_INV_DL : Specification {
      @Assert{k=AssertKind::invariant; n="INV_DL";
        f="<< INV_DL : : DLL() or "+
          "not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) >>";}
      // iPCA_Drug_Library.sysml:  the drug library, once loaded, is the pharmacy's
      subject design = iPCA_Drug_Library::Drug_Library_Thread meta KerML::Element;
      ref requirement :>> nlRequirement = reqs.drug_library;
      attribute :>> proof = "DL.DL_correct";
    }

    requirement Drug_Library_Thread_the_drug_record : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[the_drug_record::itm::value::code,now]] = "+
          "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
      // iPCA_Drug_Library.sysml
      subject design = iPCA_Drug_Library::Drug_Library_Thread::the_drug_record meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.drug_in_library;
      attribute :>> proof = "DL.DL_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Process.i.tdr",
          "SYS.Operation_Process_i.Operation_Process_i_correct");
    }

    requirement Drug_Library_Thread_no_drug_found : Specification {
      @Assert{k=AssertKind::guaranty; f="<< NDF(DLS()) >>";}
      // iPCA_Drug_Library.sysml
      subject design = iPCA_Drug_Library::Drug_Library_Thread::no_drug_found meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.unknown_drug;
      attribute :>> proof = "DL.DL_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Process.i.ndf_2",
          "SYS_0.PCA_Function.i.o_s_5",
          "SYS.Operation_Process_i.Operation_Process_i_correct",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Event_Logger_Thread_INV_ELT : Specification {
      @Assert{k=AssertKind::invariant; n="INV_ELT";
        f="<< INV_ELT : : "+
          "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >>";}
      // iPCA_Operation.sysml
      subject design = iPCA_Operation::Event_Logger_Thread meta KerML::Element;
      ref requirement :>> nlRequirement = reqs.event_log;
      attribute :>> proof = "EL.EL_correct";
    }

    requirement Event_Logger_Thread_the_event_log : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are "+
          "I[[the_event_log::itm::value::records,now]]#(k) = "+
          "I[[iPCA_Assertions::EVENT_LOG::records,now]]#("+
          "valNat(I[[Event_Logger_Thread::overwritten,now]]) + k) >>";}
      // iPCA_Operation.sysml:  the last event_count events received, in order
      subject design = iPCA_Operation::Event_Logger_Thread::the_event_log meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.event_log;
      attribute :>> proof = "EL.EL_correct";
    }

    // Operation:  rate control and patient bolus

    requirement Rate_Controller_infusion_flow_rate : Specification {
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
      // iPCA_Operation_Threads.sysml:  the pump rate:  0 halted, KVO, or the prescribed basal rate,
      // with a bolus's rate added to it (PUMP_RATE)
      subject design = iPCA_Operation_Threads::Rate_Controller::infusion_flow_rate meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.pca_pump_function;
      attribute :>> proof = "PCA.PCA_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_sa_1_value",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "SYS_0.Operation_Thread_Group.i.ifl_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "InfusionRate.o_sa_source",
          "InfusionRate.rate_reaches_patient_at",
          "InfusionRate.rate_reaches_patient",
          "Values.ifl_value_source",
          "Values.ifl_value_reaches",
          "SYS_0.PCA_Function.i.o_s_1_value",
          "FlowCheck.rate_source",
          "FlowCheck.rate_reaches_check");
    }

    requirement Rate_Controller_Pumping_Mode : Specification {
      @Assert{k=AssertKind::value; f="<< Pumping_ModeValue : := PUMPING_MODE() >>";}
      // iPCA_Operation_Threads.sysml:  why the pump pumps at that rate, for Flow_Rate_Checker
      subject design = iPCA_Operation_Threads::Rate_Controller::Pumping_Mode meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.basal_over_infusion_alarm;
      attribute :>> proof = "PCA.PCA_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_17_value",
          "SYS_0.PCA_Function.i.o_s_18_value",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "FlowCheck.mode_source",
          "FlowCheck.mode_reaches_check");
    }

    requirement Rate_Controller_bolus_refused : Specification {
      @Assert{k=AssertKind::guaranty; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
      // iPCA_Operation_Threads.sysml:  a clinician's bolus is refused only if its duration is outside
      // the limits (2026-12-29)
      subject design = iPCA_Operation_Threads::Rate_Controller::bolus_refused meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.maximum_clinician_chosen_duration;
      attribute :>> proof = "PCA.PCA_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_g_11",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Patient_Bolus_Checker_LPB : Specification {
      @Assert{k=AssertKind::invariant; n="LPB";
        f="<< LPB : : "+
          "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies "+
          "(PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) and "+
          "not (exists t~Instant that "+
          "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t) and "+
          "seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and "+
          "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false implies "+
          "not (exists t~Instant that seconds(t) < seconds(now) and "+
          "PATIENT_REQUEST_NOT_TOO_SOON(t))) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Patient_Bolus_Checker meta KerML::Element;
      ref requirement :>> nlRequirement =
        reqs.minimum_time_between_patient_requested_bolus;
      attribute :>> proof = "PBC.PBC_correct";
    }

    requirement Patient_Bolus_Checker_patient_request_not_too_soon : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
        "not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
      // iPCA_Operation_Threads.sysml:  its second part, the hourly limit (R4.2.0(5)), added 2026-12-29
      subject design = iPCA_Operation_Threads::Patient_Bolus_Checker::patient_request_not_too_soon
        meta SysML::Usage;
      ref requirement :>> nlRequirement =
        reqs.minimum_time_between_patient_requested_bolus;
      attribute :>> proof = "PBC.PBC_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.rcprnts",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "SYS_0.PCA_Function.i.o_g_9",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "WholeSystem.OpenPCA_correct");
    }

    requirement Patient_Bolus_Checker_bolus_withheld : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
        "BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Patient_Bolus_Checker::bolus_withheld
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "PBC.PBC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_11",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Patient_Bolus_Checker_patient_request_too_soon : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Patient_Bolus_Checker::patient_request_too_soon
        meta SysML::Usage;
      ref requirement :>> nlRequirement =
        reqs.minimum_time_between_patient_requested_bolus;
      attribute :>> proof = "PBC.PBC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_g_10",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Max_Drug_Per_Hour_Watcher_LAST_HOUR : Specification {
      @Assert{k=AssertKind::invariant; n="LAST_HOUR"; f="<< LAST_HOUR : : WINDOW(0) >>";}
      // iPCA_Operation_Threads.sysml:  the samples kept are the last hour's
      subject design = iPCA_Operation_Threads::'Max_Drug_Per_Hour_Watcher.i' meta KerML::Element;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "MDW.MDW_correct";
    }

    requirement Max_Drug_Per_Hour_Watcher_drug_in_last_hour : Specification {
      @Assert{k=AssertKind::value; f="<< drug_in_last_hourValue : := "+
        "realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Max_Drug_Per_Hour_Watcher::drug_in_last_hour
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "MDW.MDW_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.dlh_value",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "Values.dlh_value_reaches");
    }

    requirement Max_Drug_Per_Hour_Watcher_drug_in_last_hour_total : Specification {
      @Assert{k=AssertKind::guaranty; f="<< realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = "+
        "(sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that "+
        "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s)) >>";}
      // iPCA_Operation_Threads.sysml:  the total of the last hour's samples
      subject design = iPCA_Operation_Threads::Max_Drug_Per_Hour_Watcher::drug_in_last_hour
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "MDW.MDW_correct";
      attribute :>> usedBy = "Values.dlh_value_reaches";
    }

    requirement Max_Drug_Per_Hour_Watcher_Near_Max_Drug_Per_Hour : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Max_Drug_Per_Hour_Watcher::near_max_drug_per_hour
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "MDW.MDW_correct";
    }

    requirement Max_Drug_Per_Hour_Watcher_at_max_drug_per_hour : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_AT_MAX_DRUG_PER_HOUR() >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Max_Drug_Per_Hour_Watcher::at_max_drug_per_hour
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_max_dose_warning;
      attribute :>> proof = "MDW.MDW_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.pom",
          "SYS_0.PCA_Function.i.o_s_9",
          "SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "Values.pom_reaches");
    }

    // The control panel and security

    requirement UI_Thread_confirm_soft_limit_exception : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>";}
      // iPCA_Control_Panel.sysml
      subject design = iPCA_Control_Panel::UI_Thread::confirm_soft_limit_exception meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.soft_limit_confirmation;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_g_21",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement UI_Thread_reject_soft_limit_exception : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>";}
      // iPCA_Control_Panel.sysml
      subject design = iPCA_Control_Panel::UI_Thread::reject_soft_limit_exception meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.soft_limit_confirmation;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_g_23",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Crypto_Control_prescription : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[prescription::itm::value::code,now]] = "+
          "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
      // iPCA_Feature_Groups.sysml:  the prescription scanned from the drug container's label is the
      // loaded drug's
      subject design = iPCA_Feature_Groups::Crypto_Control_iPCA::prescription meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.enter_prescription;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.cryp_o_sec_12",
          "SYS_0.PCA_Function.i.cryp_o_sec_10",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Crypto_Control_security_fault : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::SECURITY_FAULT,now]] = true >>";}
      // iPCA_Feature_Groups.sysml:  what a security fault is, relied on
      subject design = iPCA_Feature_Groups::Crypto_Control_iPCA::security_fault meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.security;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.sec_s",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Boss_Thread_long_pause : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
      // iPCA_Boss.sysml:  the clinician inactive before infusion begins
      subject design = iPCA_Boss::Boss_Thread::long_pause meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.inactivity_timeout;
      attribute :>> proof = "BT.BT_correct";
      attribute :>> usedBy = ("SYS_0.Operation_Thread_Group.i.relp",
          "SYS_0.PCA_Function.i.o_s_36",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "Inactivity.pause_reaches");
    }

    requirement Boss_Thread_priming_failure : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";}
      // iPCA_Boss.sysml:  priming not stopped in time (2027-01-01)
      subject design = iPCA_Boss::Boss_Thread::priming_failure meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.priming_failure_alarm;
      attribute :>> proof = "BT.BT_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_3",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Clinician_Bolus_Authorizer_long_pause : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
      // iPCA_Operation_Threads.sysml
      subject design = iPCA_Operation_Threads::Clinician_Bolus_Authorizer::long_pause meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.inactivity_timeout;
      attribute :>> proof = "CBA.CBA_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_34",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Reservoir_Volume_Tracker_low_reservoir : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
      // iPCA_Operation_Threads.sysml:  what is left, calculated, is under the limit
      subject design = iPCA_Operation_Threads::Reservoir_Volume_Tracker::low_reservoir meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.low_reservoir_warning;
      attribute :>> proof = "RVT.RVT_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_38",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "ReservoirVolume.low_reaches");
    }

    requirement Reservoir_Volume_Tracker_empty_reservoir : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
      // iPCA_Operation_Threads.sysml:  what is left, calculated, is under the limit
      subject design = iPCA_Operation_Threads::Reservoir_Volume_Tracker::empty_reservoir meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.empty_reservoir_alarm;
      attribute :>> proof = "RVT.RVT_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_s_40",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "ReservoirVolume.empty_reaches");
    }

    // Safety:  alarms and flow rate

    requirement Alarm_Thread_stop_pumping_completely : Specification {
      @Assert{k=AssertKind::guaranty; f="<< STOP_PUMP() >>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Alarm_Thread::stop_pumping_completely meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.halt_pumping;
      attribute :>> proof = "AT.AT_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.ha_1",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "StopPump.ha_1_source",
          "StopPump.alarm_thread_halts",
          "StopPump.alarm_thread_tells_operation");
    }

    requirement Alarm_Thread_pump_at_KVO_rate : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PUMP_KVO() >>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Alarm_Thread::pump_at_KVO_rate meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.alarm_pump_rate;
      attribute :>> proof = "AT.AT_correct";
    }

    requirement Alert_Sequence_Watcher_alert_stop_start : Specification {
      @Assert{k=AssertKind::guaranty; f="<< ALERT_STOP_START() >>";}
      // iPCA_Safety.sysml:  the third sequence in 10 minutes
      subject design = iPCA_Safety_Subsystem::Alert_Sequence_Watcher::alert_stop_start meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.alert_stop_start_sequence;
      attribute :>> proof = "ASW.ASW_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.sqs",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "AlertSequence.third_reaches");
    }

    requirement Flow_Rate_Checker_basal_overinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true "+
          ">>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::basal_overinfusion meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.basal_over_infusion_alarm;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.baso",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.basal_over_reaches");
    }

    requirement Flow_Rate_Checker_bolus_overinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true "+
          ">>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::bolus_overinfusion meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.bolus_over_infusion_alarm;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.bolo",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.bolus_over_reaches");
    }

    requirement Flow_Rate_Checker_square_bolus_overinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true "+
          ">>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::square_bolus_overinfusion
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.square_bolus_over_infusion_alarm;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.sbo",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.square_bolus_over_reaches");
    }

    requirement Flow_Rate_Checker_basal_underinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true "+
          ">>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::basal_underinfusion
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.basal_under_infusion_warning;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.basu",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.basal_under_reaches");
    }

    requirement Flow_Rate_Checker_bolus_underinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true "+
          ">>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::bolus_underinfusion
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.bolus_under_infusion_warning;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.bolu",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.bolus_under_reaches");
    }

    requirement Flow_Rate_Checker_square_bolus_underinfusion : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = "+
          "true >>";}
      // iPCA_Safety.sysml
      subject design = iPCA_Safety_Subsystem::Flow_Rate_Checker::square_bolus_underinfusion
        meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.square_bolus_under_infusion_warning;
      attribute :>> proof = "FRC.FRC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Alarm_Process.i.sbu",
          "SYS.PCA_Alarm_Process_i.PCA_Alarm_Process_i_correct",
          "FlowCheck.square_bolus_under_reaches");
    }

    // Safety:  hardware fault detection

    requirement iPCA_Error_Detector_halt : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::TM_FAIL,now]] = true or "+
          "I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true or "+
          "I[[iPCA_Assertions::CPU_FAIL,now]] = true >>";}
      // iPCA_Hardware.sysml
      subject design = iPCA_Hardware::'iPCA_Error_Detector.i'::halt meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.hardware_detected_faults;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.ha_2",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "StopPump.error_detector_halts");
    }

    requirement Error_Detector_illuminate : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< HW_FAILED() >>";}
      // Platform/Safety.sysml
      subject design = Safety::Error_Detector::illuminate meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.hardware_fault_indicator;
      attribute :>> usedBy = ("SYS_0.Safety.i.i",
          "SYS.Safety_i.Safety_i_correct",
          "SYS_0.iPCA_Safety.i.i",
          "SYS.iPCA_Safety_i.iPCA_Safety_i_correct");
    }

    requirement Failure_LED_light : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[light::itm::value,now]] = true implies HW_FAILED() >>";}
      // Platform/Safety.sysml
      subject design = Safety::Failure_LED::light meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.hardware_fault_indicator;
      attribute :>> proof = "FL.FL_correct";
    }

    // Power

    requirement Power_Control_low_battery_warning : Specification {
      @Assert{k=AssertKind::guaranty; f="<< LOW_BATTERY() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::low_battery_warning meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.low_battery_warning;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_1",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_Defective_Battery : Specification {
      @Assert{k=AssertKind::guaranty; f="<< BTTY_FAIL() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::Defective_Battery meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.battery_failure_alarm;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_3",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_voltage_oor : Specification {
      @Assert{k=AssertKind::guaranty; f="<< VOLTAGE_OOR() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::voltage_oor meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.voltage_out_of_range_warning;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_2",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_supply_failure : Specification {
      @Assert{k=AssertKind::guaranty; f="<< PS_FAIL() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::supply_failure meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.power_supply_failure_alarm;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_4",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_battery_backup : Specification {
      @Assert{k=AssertKind::guaranty; f="<< BTTY_BACKUP() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::battery_backup meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.battery_backup_warning;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_5",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_no_power : Specification {
      @Assert{k=AssertKind::guaranty; f="<< BTTY_FAIL() and VOLTAGE_OOR() >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::no_power meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.power_and_battery_failure;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.p_s_6",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Power_Control_Using_Battery_Power : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< (I[[Using_Battery_Power::itm::value,now]] = true "+
          "implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and "+
          "(realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies "+
          "I[[Using_Battery_Power::itm::value,now]] = true) >>";}
      // iPCA_Power.sysml:  true iff the pump is on battery power
      subject design = iPCA_Power::Power_Control::Using_Battery_Power meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.remaining_battery_minutes;
      attribute :>> proof = "PWC.PWC_correct";
    }

    requirement Power_Control_Remaining_Battery_Time : Specification {
      @Assert{k=AssertKind::value;
        f="<< Remaining_Battery_TimeValue : := "+
          "realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>";}
      // iPCA_Power.sysml
      subject design = iPCA_Power::Power_Control::Remaining_Battery_Time meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.remaining_battery_minutes;
      attribute :>> proof = "PWC.PWC_correct";
    }

    // Peripherals

    requirement Patient_Button_request_bolus : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true >>";}
      // iPCA_Peripherals.sysml
      subject design = iPCA_Peripherals::Patient_Button_func::request_bolus meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.patient_bolus_VTBI;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.o_sa_5",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Drug_Reservoir_door_opened : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::DOOR_OPEN,now]] = true >>";}
      // iPCA_Peripherals.sysml
      subject design = iPCA_Peripherals::Drug_Reservoir_func::door_opened meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.open_door_alarm;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.s_p_8",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Mechanical_Pump_pump_too_hot : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true >>";}
      // iPCA_Peripherals.sysml:  the device's contract, as the next three (2027-01-01)
      subject design = iPCA_Peripherals::Mechanical_Pump_func::pump_too_hot meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.pump_overheated_alarm;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.s_p_4",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Upstream_Monitor_upstream_occlusion : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true >>";}
      // iPCA_Peripherals.sysml
      subject design = iPCA_Peripherals::Upstream_Monitor_func::upstream_occlusion meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.detect_upstream_occlusion;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.s_p_6",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Downstream_Monitor_downstream_occlusion : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true >>";}
      // iPCA_Peripherals.sysml
      subject design = iPCA_Peripherals::Downstream_Monitor_func::downstream_occlusion meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.detect_downstream_occlusion;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.s_p_5",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Downstream_Monitor_bubble_detected : Specification {
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::AIR_IN_LINE,now]] = true >>";}
      // iPCA_Peripherals.sysml
      subject design = iPCA_Peripherals::Downstream_Monitor_func::bubble_detected meta SysML::Usage;
      ref requirement :>> nlRequirement = reqs.detect_air_in_line_embolism;
      attribute :>> usedBy = ("SYS_0.PCA_Function.i.s_p_1",
          "SYS.PCA_Function_i.PCA_Function_i_correct");
    }

    requirement Mechanical_Pump_infuses_at_rate : Specification {
      @Assert{k=AssertKind::guaranty;
        f="<< realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) = "+
          "realOf(I[[rate::itm::value,now]]) >>";}
      // iPCA_Peripherals.sysml:  the pump infuses at the rate it is given
      subject design = iPCA_Peripherals::Mechanical_Pump_func meta KerML::Element;
      ref requirement :>> nlRequirement = reqs.pump_drug;
      attribute :>> usedBy = ("InfusionRate.rate_reaches_patient_at",
          "InfusionRate.rate_reaches_patient");
    }
  }
}
