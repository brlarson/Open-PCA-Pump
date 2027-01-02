//PCAVerification.sysml
//the Open PCA Pump's verification cases, one or more for each numbered requirement
package PCAVerification {
  doc
  /*
   * How each numbered requirement of PCARequirements is to be verified.  The cases are in a
   * verification def, Open_PCA_Pump_Verification, not directly in the package (2026-12-30), so that
   * they are all of one pump, its subject.  Another element refers to them through a reference to the
   * verification of its own pump, by a feature chain (the assurance case's
   * verifications.verify_basal_flow_rate).  Each case is a VCP (the
   * SFS library's Verification Capture Point):  its subject, the pump;  actualValue, what is found;
   * criterion, what decides whether it passes;  and the verdict.  Its short name is the
   * requirement's number with V for R (V4.1.0(5) verifies R4.1.0(5), VA(1) RA(1)), and a suffix
   * where a requirement needs several.  Its doc gives the procedure.
   *
   * The criterion's bounds are the Requirements', written here rather than taken from the design,
   * so a design that departs from them fails.  Where the Requirements bound a value by the
   * prescription or the drug library, it is that of the test's prescription or drugRecord.  Where
   * they give no tolerance, it has no value yet, and there is no verdict until one is chosen.
   *
   * Three sorts of actualValue:
   *   - measured or observed in a test, inspection or demonstration.  None has been done, so it has
   *     no value here, and the case no verdict that means anything:  Syside evaluates it as fail, or
   *     not at all, which says only that it has not passed;
   *   - the flow at the pump's drug outlet, pump.act.drug_outlet, whose samples the test takes;
   *   - a value of the design (iPCA_Properties), in the cases named _design:  these have a verdict
   *     now, by analysis, and all pass.
   *
   * VCP's proof names the Lean theorems (Lean/, checked by "lake build") that bear on the
   * requirement, in full, and its po the proof obligations they rest on, by file and name
   * (PO/PCA_0.po Rate_Controller.i::sap).  They are evidence beside the test's, not the verdict:
   * a theorem is about the model, and only as good as what the model assumes of sensors, the
   * mechanical pump and other hardware.  So after "Proved:", the doc says how much of the
   * requirement they cover, and after "Gap:", where the design does not meet the requirement, or
   * the requirement can't be judged as written.  A case with neither proof nor po has none.
   *
   * The goals and other unnumbered requirements are verified by the cases of the requirements they
   * require.
   */

  private import ScalarValues::*;
  private import VCP::*;
  private import VerificationCases::*;
  private import iPCA_Medical_Device::PCA_Pump_System;

  // criteria, besides VCP's RangeCriterion

  constraint def MinimumCriterion :> Criterion {
    doc /* at least a lower bound */
    attribute lowerBound;
    attribute :>> passes = actualValue >= lowerBound;
  }

  constraint def MaximumCriterion :> Criterion {
    doc /* at most an upper bound */
    attribute upperBound;
    attribute :>> passes = actualValue <= upperBound;
  }

  constraint def ToleranceCriterion :> Criterion {
    doc /* within a tolerance, either way, of a nominal value */
    attribute nominal;
    attribute tolerance;
    attribute :>> passes = nominal - tolerance <= actualValue and
      actualValue <= nominal + tolerance;
  }

  constraint def EqualCriterion :> Criterion {
    doc /* the expected value */
    attribute expected;
    attribute :>> passes = actualValue == expected;
  }

  constraint def ObservedCriterion :> Criterion {
    doc /* the procedure's expected result was observed:  actualValue, a Boolean, is recorded as
      * true.  "== true", so that an observation not yet made does not pass.  (actualValue is not
      * redefined here as Boolean:  that would hide its binding to VCP::actualValue.) */
    attribute :>> passes = actualValue == true;
  }

  abstract constraint def AlarmCriterion :> Criterion {
    doc /* an alarm or warning is issued when it should be, and only then:  each trial's
      * actualValue is the condition's measure, and the trials are on both sides of its threshold.
      * An alarm not yet recorded, either way, does not pass. */
    attribute alarmed : Boolean { doc /* whether it was issued */ }
    attribute hazardous : Boolean { doc /* whether it should have been */ }
    attribute :>> passes = if hazardous ? alarmed == true else alarmed == false;
  }

  constraint def AlarmAboveCriterion :> AlarmCriterion {
    doc /* due when the measure is more than a threshold */
    attribute threshold;
    attribute :>> hazardous = actualValue > threshold;
  }

  constraint def AlarmBelowCriterion :> AlarmCriterion {
    doc /* due when the measure is less than a threshold */
    attribute threshold;
    attribute :>> hazardous = actualValue < threshold;
  }

  constraint def AlarmOutsideCriterion :> AlarmCriterion {
    doc /* due when the measure is outside a range */
    attribute lowerBound;
    attribute upperBound;
    attribute :>> hazardous = actualValue < lowerBound or actualValue > upperBound;
  }

  abstract verification def PCA_VCP :> VCP {
    doc /* a verification case of the Open PCA Pump */
    subject pump : PCA_Pump_System :>> mySystem;
    ref requirement reqs : PCARequirements::Open_PCA_Pump_Requirements {
      doc /* the requirements of the pump it verifies, one or more of which its objective verifies */
      subject :>> pump = PCA_VCP::pump;
    }
    attribute prescription : iPCA_Types::Prescription { doc /* the one the test infuses */ }
    attribute drugRecord : iPCA_Types::DrugRecord {
      doc /* the prescribed drug's, in the test's drug library */ }
  }

  verification def Open_PCA_Pump_Verification {
    doc /* the verification of one Open PCA Pump, its subject, by all the cases below, each a subcase
      * of it.  It computes no verdict of its own:  each case has its own. */
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    subject pump : PCA_Pump_System;

    abstract verification pump_cases : PCA_VCP[0..*] :> subVerificationCases {
      doc /* the cases below, each of the same pump:  a subcase's subject is not bound to its case's by
        * default, as a subrequirement's is */
      subject :>> pump = Open_PCA_Pump_Verification::pump;
    }

    // what a test sets, or measures to compare the pump with

    attribute chosenDuration : ISQBase::DurationValue {
      doc /* what the clinician chose for a clinician's bolus */ }
    attribute commandedFlow : iPCA_Types::FlowRate { doc /* the rate the test commands */ }
    attribute referenceFlow : iPCA_Types::FlowRate { doc /* by a calibrated flow meter */ }
    attribute referenceVolume : iPCA_Types::DrugVolume { doc /* actually in the reservoir */ }
    attribute referenceDrugUsed : iPCA_Types::DrugVolume {
      doc /* actually out of the reservoir since it was loaded */ }
    attribute referenceTime : ISQBase::DurationValue {
      doc /* how long the battery did last after the sample */ }

    // 2.5 Environmental Constraints
    verification <'V2.5.0(1)-low'> verify_temperature_range_low : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump at falling ambient temperature.  actualValue:  the lowest at which it
        * still meets its flow requirements;  10 degrees C is 283.15 K. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.temperature_range; }
      attribute :>> actualValue : ISQBase::ThermodynamicTemperatureValue;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : ISQBase::ThermodynamicTemperatureValue = 283.15 [SI::K];
      }
    }

    verification <'V2.5.0(1)-high'> verify_temperature_range_high : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump at rising ambient temperature.  actualValue:  the highest at which it
        * still meets its flow requirements;  50 degrees C is 323.15 K. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.temperature_range; }
      attribute :>> actualValue : ISQBase::ThermodynamicTemperatureValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::ThermodynamicTemperatureValue = 323.15 [SI::K];
      }
    }

    verification <'V2.5.0(2)-low'> verify_atmospheric_pressure_low : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump at falling pressure.  actualValue:  the lowest at which it still meets
        * its flow requirements. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.atmospheric_pressure; }
      attribute :>> actualValue : ISQMechanics::PressureValue;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : ISQMechanics::PressureValue = 20 [USCustomaryUnits::inHg];
      }
    }

    verification <'V2.5.0(2)-high'> verify_atmospheric_pressure_high : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump at rising pressure.  actualValue:  the highest at which it still meets
        * its flow requirements. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.atmospheric_pressure; }
      attribute :>> actualValue : ISQMechanics::PressureValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQMechanics::PressureValue = 35 [USCustomaryUnits::inHg];
      }
    }

    verification <'V2.5.0(3)-low'> verify_relative_humidity_low : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump in ever drier air.  actualValue:  the lowest relative humidity, in
        * percent, at which it still meets its flow requirements. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.relative_humidity; }
      attribute :>> actualValue : Real;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : Real = 0.0;
      }
    }

    verification <'V2.5.0(3)-high'> verify_relative_humidity_high : PCA_VCP[1] :> pump_cases {
      doc /* Operate the pump in ever more humid air, non-condensing.  actualValue:  the highest
        * relative humidity, in percent, at which it still meets its flow requirements. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.relative_humidity; }
      attribute :>> actualValue : Real;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : Real = 100.0;
      }
    }

    verification <'V2.5.0(4)'> verify_splashing : PCA_VCP[1] :> pump_cases {
      doc /* Splash the pump, infusing, with water and with a substitute for bodily fluid;  do not
        * immerse it.  Expected:  it goes on infusing and no fluid gets in. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.splashing; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 4.1 Basal Flow Rate
    verification <'V4.1.0(1)'> verify_basal_flow_rate : PCA_VCP[1] :> pump_cases {
      doc /* Scan the drug container's label as it is loaded.  actualValue:  the basal rate the pump
        * is then set to.
        * Proved:  Prescription_Checker puts out the scanned prescription's value, and
        * Rate_Controller assumes the same value. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_flow_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : EqualCriterion {
        attribute :>> expected : iPCA_Types::FlowRate = prescription.basal_flow_rate;
      }
      attribute :>> proof = ("PC.PC_correct",
          "Values.bar_value_reaches");
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft",
          "PO/SYS_0.po Operation_Thread_Group.i::bar_value");
    }

    verification <'V4.1.0(2)-low'> verify_basal_infusion_flow_range_low : PCA_VCP[1] :> pump_cases {
      doc /* Prescribe ever lower basal rates.  actualValue:  the lowest flow the pump delivers
        * within tolerance. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.basal_infusion_flow_range; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = 1.0 [SI::mL/SI::h];
      }
    }

    verification <'V4.1.0(2)-high'> verify_basal_infusion_flow_range_high : PCA_VCP[1]
        :> pump_cases {
      doc /* Prescribe ever higher basal rates.  actualValue:  the highest flow the pump delivers
        * within tolerance. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.basal_infusion_flow_range; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 10.0 [SI::mL/SI::h];
      }
    }

    verification <'V4.1.0(2)-design'> verify_basal_infusion_flow_range_design : PCA_VCP[1]
        :> pump_cases {
      doc /* The design's highest rate covers the basal range. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.basal_infusion_flow_range; }
      attribute :>> actualValue : iPCA_Types::FlowRate = props.Max_Rate;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 10.0 [SI::mL/SI::h];
      }
    }

    verification <'V4.1.0(3)'> verify_basal_infusion_flow_tolerance : PCA_VCP[1] :> pump_cases {
      doc /* Infuse at the prescribed basal rate.  actualValue:  the flow at the drug outlet, judged
        * at every sample.
        * Proved:  Rate_Controller commands exactly the prescribed rate, and the commanded rate is
        * the rate infused, if the mechanical pump infuses at the rate it is given
        * (Mechanical_Pump_func's guaranty, relied on).  Only the test measures how closely it
        * does. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_infusion_flow_tolerance; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate = prescription.basal_flow_rate;
        attribute :>> tolerance : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::sap",
          "PO/PCA_0.po Rate_Controller.i::vtbi_delivered",
          "PO/PCA_0.po Rate_Controller.i::square_delivered",
          "PO/SYS_0.po PCA_Function.i::o_sa_1_value",
          "PO/SYS_0.po Open_PCA_Context.i::infusion_set_1_value");
    }

    verification <'V4.1.0(3)-design'> verify_basal_infusion_flow_tolerance_design : PCA_VCP[1]
        :> pump_cases {
      doc /* The tolerance the design allows the mechanical pump is within the requirement's. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.basal_infusion_flow_tolerance; }
      attribute :>> actualValue : iPCA_Types::FlowRate =
        props.Commanded_Drug_Flow_Rate_Tolerance;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h];
      }
    }

    verification <'V4.1.0(4)'> verify_alarm_stops_basal_rate : PCA_VCP[1] :> pump_cases {
      doc /* During basal infusion, raise each alarm of Table PCA Pump Alarm Priority and Alarm Pump
        * Rate whose pump rate is off or KVO.  actualValue:  the flow at the drug outlet once the
        * alarm has sounded, 0 or KVO.  1.5 ml/hr is the KVO rate, 1, and its tolerance, 0.5
        * (R4.1.0(5)).
        * Proved:  from each state in which the pump infuses, Rate_Controller commands 0 on
        * stop_pumping_completely or hw_detected_failure and the KVO rate on pump_at_KVO_rate;
        * and what Alarm_Thread sends to stop the pump arrives at it, and at Rate_Controller and
        * Boss_Thread.  Boss_Thread, told of either, never resumes the infusion after it
        * (2026-12-31). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alarm_stops_basal_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
        attribute :>> upperBound : iPCA_Types::FlowRate = 1.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "StopPump.alarm_thread_tells_operation",
          "PowerOn.never_resumes_after_alarm");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpBasalRate");
    }

    verification <'V4.1.0(5)'> verify_minimum_KVO_flow_rate : PCA_VCP[1] :> pump_cases {
      doc /* Infuse, and raise in turn each alarm that does not stop the flow.  actualValue:  the
        * flow at the drug outlet, judged at every sample until the stop button is pressed or an
        * alarm stops the flow.
        * Proved:  from each state in which the pump infuses, Rate_Controller commands KVO_Rate on
        * pump_at_KVO_rate, and that is the rate infused, if the mechanical pump infuses at the
        * rate it is given.  0.5 ml/hr is F_KVO, 1, less its tolerance, 0.5, which is also the
        * error the design allows the mechanical pump (Commanded_Drug_Flow_Rate_Tolerance). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.minimum_KVO_flow_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare",
          "PO/SYS_0.po PCA_Function.i::o_sa_1_value",
          "PO/SYS_0.po Open_PCA_Context.i::infusion_set_1_value");
    }

    verification <'V4.1.0(5)-design'> verify_minimum_KVO_flow_rate_design : PCA_VCP[1]
        :> pump_cases {
      doc /* The KVO rate the design commands is at least F_KVO, before any tolerance. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.minimum_KVO_flow_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate = props.KVO_Rate;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 1.0 [SI::mL/SI::h];
      }
    }


    // 4.2 Patient-Requested Bolus
    verification <'V4.2.0(1)'> verify_patient_bolus_VTBI : PCA_VCP[1] :> pump_cases {
      doc /* Press the patient button during basal infusion.  actualValue:  the volume the bolus
        * delivers, beyond the basal infusion.
        * Proved:  a request that is not too soon starts the patient's bolus at its prescribed
        * rate, for VTBI divided by that rate;  some run of the pump delivers one so.  No theorem
        * states the volume delivered.  If the bolus and basal rates together pass the pump's
        * Max_Rate, the bolus is infused at what Max_Rate leaves, for the same duration, so it is
        * short of VTBI. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.patient_bolus_VTBI; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::DrugVolume = prescription.vtbi;
        attribute :>> tolerance : iPCA_Types::DrugVolume {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = ("PBC.PBC_correct",
          "PCA.PCA_correct",
          "Timeouts.pb_lasts",
          "Timeouts.takes_timeouts");
      attribute :>> po = ("PO/PBC_0.po Patient_Bolus_Checker.i::nottoosoon",
          "PO/PCA_0.po Rate_Controller.i::pbrok",
          "PO/PCA_0.po Rate_Controller.i::patient_button",
          "PO/PCA_0.po Rate_Controller.i::vtbi_delivered",
          "PO/SYS_0.po Operation_Thread_Group.i::rcprnts",
          "PO/SYS_0.po Operation_Thread_Group.i::vtb_value",
          "PO/SYS_0.po Operation_Thread_Group.i::pbr_value");
    }

    verification <'V4.2.0(2)'> verify_patient_requested_bolus : PCA_VCP[1] :> pump_cases {
      doc /* Press the patient button during basal infusion.  actualValue:  the flow at the drug
        * outlet during the bolus.
        * Proved:  Rate_Controller commands the prescribed patient's bolus rate and the basal rate
        * together (PATIENT_BOLUS_FLOW), and that is the rate infused, if the mechanical pump
        * infuses at the rate it is given;  but no more than Max_Rate, R4.2.0(2)'s maximum. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.patient_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate =
          prescription.patient_bolus_rate + prescription.basal_flow_rate;
        attribute :>> tolerance : iPCA_Types::FlowRate {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient",
          "Values.pbr_value_reaches",
          "Values.bar_value_reaches");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::patient_button",
          "PO/PCA_0.po Rate_Controller.i::pb_square",
          "PO/SYS_0.po Operation_Thread_Group.i::pbr_value");
    }

    verification <'V4.2.0(2)-maximum'> verify_patient_requested_bolus_maximum : PCA_VCP[1]
        :> pump_cases {
      doc /* As above, with the highest prescribed rates.  actualValue:  the flow at the drug outlet
        * during the bolus. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.patient_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = props.Max_Rate;
      }
    }

    verification <'V4.2.0(3)'> verify_minimum_time_between_patient_requested_bolus : PCA_VCP[1]
        :> pump_cases {
      doc /* Press the patient button repeatedly.  actualValue:  the shortest time between the
        * starts of two boluses delivered.
        * Proved:  Patient_Bolus_Checker passes a request on to Rate_Controller only when none was
        * passed on in the prescribed time before it. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.minimum_time_between_patient_requested_bolus; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = prescription.minimum_time_between_bolus;
      }
      attribute :>> proof = ("PBC.PBC_correct",
          "NotTooSoon.PBC_determined",
          "Values.mtbb_value_reaches");
      attribute :>> po = ("PO/PBC_0.po Patient_Bolus_Checker.i::nottoosoon",
          "PO/PBC_0.po Patient_Bolus_Checker.i::toosoon",
          "PO/SYS_0.po Operation_Thread_Group.i::rcprnts",
          "PO/SYS_0.po Operation_Thread_Group.i::mtbb_value",
          "PO/SYS_0.po PCA_Function.i::o_g_9",
          "PO/SYS_0.po PCA_Function.i::o_g_10");
    }

    verification <'V4.2.0(4)'> verify_maximum_VTBI : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions with ever higher VTBI.  actualValue:  the highest approved.
        * Proved:  a prescription is approved only with its VTBI, basal rate and patient's
        * bolus rate within the drug library's hard limits. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.maximum_VTBI; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::DrugVolume = drugRecord.vtbi_upper_hard;
      }
      attribute :>> proof = "PC.PC_correct";
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::okhard",
          "PO/PC_0.po Prescription_Checker.i::badhard",
          "PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft");
    }

    verification <'V4.2.0(4)-rate'> verify_maximum_VTBI_rate : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions with ever higher basal rate.  actualValue:  the highest approved.
        * Proved:  a prescription is approved only with its VTBI, basal rate and patient's
        * bolus rate within the drug library's hard limits. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.maximum_VTBI; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = drugRecord.basal_rate_upper_hard;
      }
      attribute :>> proof = "PC.PC_correct";
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::okhard",
          "PO/PC_0.po Prescription_Checker.i::badhard",
          "PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft");
    }

    verification <'V4.2.0(4)-bolus'> verify_maximum_VTBI_bolus_rate : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions with an ever higher patient's bolus rate.  actualValue:  the highest
        * approved.
        * Proved:  a prescription is approved only with its VTBI, basal rate and patient's
        * bolus rate within the drug library's hard limits. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.maximum_VTBI; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = drugRecord.patient_bolus_rate_upper_hard;
      }
      attribute :>> proof = "PC.PC_correct";
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::okhard",
          "PO/PC_0.po Prescription_Checker.i::badhard",
          "PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft");
    }

    verification <'V4.2.0(5)'> verify_patient_bolus_max_dose_warning : PCA_VCP[1] :> pump_cases {
      doc /* Request a bolus as often as allowed.  actualValue:  the drug infused in the hour ending
        * at each sample, until the pump goes to the KVO rate.
        * Proved:  Max_Drug_Per_Hour_Watcher warns when the drug infused in the last hour, sampled
        * each second, has reached the prescribed limit;  on the maximum dose warning Alarm_Thread
        * asks for the KVO rate, which Rate_Controller then commands;  Boss_Thread, told of the limit
        * too, never resumes the infusion after it. Patient_Bolus_Checker
        * withholds a bolus that would take the hour's total past the limit. What the KVO rate
        * adds once the limit is reached is allowed (R4.2.0(5), decided 2026-12-29), and does not
        * count against the criterion. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.patient_bolus_max_dose_warning; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::DrugVolume = prescription.max_drug_per_hour;
      }
      attribute :>> proof = ("MDW.MDW_correct",
          "Values.pom_reaches",
          "AT.AT_correct",
          "PCA.PCA_correct",
          "HazardsAnswered.slows_within",
          "PowerOn.never_resumes_after_max_dose");
      attribute :>> po = ("PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::at_max",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::near_max",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::fill",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::slide",
          "PO/SYS_0.po Operation_Thread_Group.i::pom",
          "PO/SYS_0.po Operation_Thread_Group.i::ifl_value",
          "PO/SYS_0.po Operation_Thread_Group.i::mdh_value",
          "PO/AT_0.po Alarm_Thread.i::md",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI");
    }

    verification <'V4.2.0(5)-warning'> verify_patient_bolus_max_dose_warning_warning : PCA_VCP[1]
        :> pump_cases {
      doc /* Request a bolus with ever more drug infused in the last hour.  actualValue:  that
        * volume with the bolus's VTBI added;  alarmed:  the bolus is withheld and the max dose
        * warning is issued.  The pump goes on at its rate, basal or the clinician's bolus's.
        * Proved:  Patient_Bolus_Checker passes on a request only if the drug infused in the last
        * hour, as Max_Drug_Per_Hour_Watcher last totaled it, and the bolus's VTBI together do not
        * pass the prescribed limit, and otherwise withholds the bolus (bolus_withheld);  what
        * Alarm_Thread assumes of bolus_withheld holds when it is sent;  and Alarm_Thread warns of
        * it, and still hears the limit reached.
        * By inspection:  that transition (bw) sends no pump rate, and bolus_withheld is not
        * connected to Rate_Controller, so the rate is unchanged. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.patient_bolus_max_dose_warning; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : iPCA_Types::DrugVolume = prescription.max_drug_per_hour;
      }
      attribute :>> proof = ("PBC.PBC_correct",
          "Values.pvt_value_reaches",
          "Values.pmd_value_reaches",
          "Values.dlh_value_reaches",
          "WholeSystem.OpenPCA_correct",
          "MDW.MDW_correct",
          "SYS.PCA_Function_i.PCA_Function_i_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PBC_0.po Patient_Bolus_Checker.i::nottoosoon",
          "PO/PBC_0.po Patient_Bolus_Checker.i::overlimit",
          "PO/SYS_0.po Operation_Thread_Group.i::pvt_value",
          "PO/SYS_0.po Operation_Thread_Group.i::pmd_value",
          "PO/SYS_0.po Operation_Thread_Group.i::dlh_value",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::fill",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::slide",
          "PO/SYS_0.po PCA_Function.i::o_s_11",
          "PO/AT_0.po Alarm_Thread.i::bw",
          "PO/AT_0.po Alarm_Thread.i::clear");
    }

    verification <'V4.2.0(6)'> verify_alarm_stops_patient_requested_bolus : PCA_VCP[1]
        :> pump_cases {
      doc /* During a patient's bolus, alone and during a clinician's, raise each alarm of Table PCA
        * Pump Alarm Priority and Alarm Pump Rate whose pump rate is off or KVO.  actualValue:
        * the flow at the drug outlet once the alarm has sounded, 0 or KVO.  1.5 ml/hr is the KVO
        * rate, 1, and its tolerance, 0.5 (R4.1.0(5)).
        * Proved:  from each state in which the pump infuses, Rate_Controller commands 0 on
        * stop_pumping_completely or hw_detected_failure and the KVO rate on pump_at_KVO_rate;
        * and what Alarm_Thread sends to stop the pump arrives at it. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alarm_stops_patient_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
        attribute :>> upperBound : iPCA_Types::FlowRate = 1.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare");
    }


    // 4.3 Clinician-Requested Bolus
    verification <'V4.3.0(1)'> verify_square_bolus : PCA_VCP[1] :> pump_cases {
      doc /* Command a clinician's bolus over a chosen duration, with and without a patient's bolus
        * during it.  actualValue:  the volume the clinician's bolus delivers.
        * Proved:  between its start and its end, however often a patient's bolus interrupts it, it
        * is infused for the duration chosen, and so, above the basal rate, delivers VTBI
        * (VolumeDelivered.delivers_vtbi);  or less, if VTBI over the duration and the basal rate
        * together pass Max_Rate (delivers_no_more).  Some run of the pump delivers one, 1 ml,
        * interrupted (a_bolus).  The theorems assume that variables keep the values
        * Rate_Controller's assignments give them (VolumeDelivered.Kept), and that the mechanical
        * pump infuses at the rate commanded. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.square_bolus; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::DrugVolume = prescription.vtbi;
        attribute :>> tolerance : iPCA_Types::DrugVolume {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "VolumeDelivered.lasts_its_duration",
          "VolumeDelivered.delivers_vtbi",
          "VolumeDelivered.delivers_no_more",
          "VolumeDelivered.a_bolus",
          "Timeouts.takes_timeouts");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::pbrok",
          "PO/PCA_0.po Rate_Controller.i::choose_duration",
          "PO/PCA_0.po Rate_Controller.i::square_request",
          "PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::square_delivered",
          "PO/PCA_0.po Rate_Controller.i::pb_square",
          "PO/PCA_0.po Rate_Controller.i::pb_square_delivered",
          "PO/SYS_0.po Operation_Thread_Group.i::sbr_value",
          "PO/SYS_0.po Operation_Thread_Group.i::vtb_value");
    }

    verification <'V4.3.0(2)'> verify_clinician_requested_bolus : PCA_VCP[1] :> pump_cases {
      doc /* Command a clinician's bolus over a chosen duration.  actualValue:  the flow at the drug
        * outlet during it.
        * Proved:  Rate_Controller commands VTBI divided by the duration, and the basal rate,
        * together (CLINICIAN_BOLUS_FLOW), and that is the rate infused, if the mechanical pump
        * infuses at the rate it is given;  but no more than Max_Rate, R4.3.0(2)'s maximum.  The
        * duration is the last one chosen, at the basal rate (choose_duration), and until one is,
        * VTBI divided by the drug record's square_bolus_rate_typical. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.clinician_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate =
          prescription.vtbi / chosenDuration + prescription.basal_flow_rate;
        attribute :>> tolerance : iPCA_Types::FlowRate {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient",
          "Values.vtb_value_reaches",
          "Values.sbr_value_reaches",
          "Values.bar_value_reaches");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::choose_duration",
          "PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::pb_square_delivered",
          "PO/SYS_0.po Operation_Thread_Group.i::sbr_value");
    }

    verification <'V4.3.0(2)-maximum'> verify_clinician_requested_bolus_maximum : PCA_VCP[1]
        :> pump_cases {
      doc /* As above, with the shortest duration and highest basal rate.  actualValue:  the flow at
        * the drug outlet during the bolus. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.clinician_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = props.Max_Rate;
      }
    }

    verification <'V4.3.0(3)'> verify_patient_requested_bolus_takes_precedence : PCA_VCP[1]
        :> pump_cases {
      doc /* Press the patient button during a clinician's bolus.  Expected:  the patient's bolus is
        * delivered at its rate, then the clinician's resumes and delivers the rest of its volume.
        * Proved:  the patient's bolus rate is commanded, then the clinician's again, for the time
        * that remained of it, so it delivers its VTBI, as for R4.3.0(1), under the same
        * assumptions;  some run of the pump does so. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.patient_requested_bolus_takes_precedence; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PCA.PCA_correct",
          "VolumeDelivered.inside",
          "VolumeDelivered.delivers_vtbi",
          "VolumeDelivered.a_bolus",
          "Timeouts.takes_timeouts");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::pb_square",
          "PO/PCA_0.po Rate_Controller.i::pb_square_delivered");
    }

    verification <'V4.3.0(4)'> verify_alarm_halts_clinician_requested_bolus : PCA_VCP[1]
        :> pump_cases {
      doc /* During a clinician's bolus, alone and during a patient's, raise each alarm of Table PCA
        * Pump Alarm Priority and Alarm Pump Rate whose pump rate is off or KVO.  actualValue:
        * the flow at the drug outlet once the alarm has sounded, 0 or KVO.  1.5 ml/hr is the KVO
        * rate, 1, and its tolerance, 0.5 (R4.1.0(5)).
        * Proved:  from each state in which the pump infuses, Rate_Controller commands 0 on
        * stop_pumping_completely or hw_detected_failure and the KVO rate on pump_at_KVO_rate;
        * and what Alarm_Thread sends to stop the pump arrives at it. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alarm_halts_clinician_requested_bolus; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
        attribute :>> upperBound : iPCA_Types::FlowRate = 1.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare");
    }

    verification <'V4.3.0(5)'> verify_maximum_clinician_chosen_duration : PCA_VCP[1] :> pump_cases {
      doc /* Choose ever longer durations for a clinician's bolus.  actualValue:  the longest
        * accepted.
        * Proved:  a clinician's bolus is started, and infused, only if its duration is within the
        * limits, 6 hours at most (BOLUS_DURATION_IN_LIMITS);  otherwise it is
        * refused, infusion goes on at the basal rate, and the control panel is told
        * (bolus_refused).  The duration is checked when the bolus is requested, not when it is
        * chosen. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.maximum_clinician_chosen_duration; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : ISQBase::DurationValue = 6 [SI::h];
      }
      attribute :>> proof = "PCA.PCA_correct";
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::square_refused");
    }

    verification <'V4.3.0(6)'> verify_minimum_clinician_chosen_duration : PCA_VCP[1] :> pump_cases {
      doc /* Choose ever shorter durations for a clinician's bolus.  actualValue:  the shortest
        * accepted.
        * Proved:  a clinician's bolus is started, and infused, only if its duration is within the
        * limits, the minimum time between boluses at least (BOLUS_DURATION_IN_LIMITS);  otherwise
        * it is refused, infusion goes on at the basal rate, and the control panel is told
        * (bolus_refused).  The duration is checked when the bolus is requested, not when it is
        * chosen. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.minimum_clinician_chosen_duration; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = prescription.minimum_time_between_bolus;
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "PC.PC_correct");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::square_refused",
          "PO/SYS_0.po Operation_Thread_Group.i::mtbr_value");
    }

    verification <'V4.3.0(7)'> verify_clinician_bolus_max_dose_warning : PCA_VCP[1] :> pump_cases {
      doc /* Command clinician's boluses one after another.  actualValue:  the drug infused in the
        * hour ending at each sample;  alarmed:  the bolus is halted, the pump goes to KVO and the
        * max dose warning is issued.
        * Proved:  Max_Drug_Per_Hour_Watcher warns when the drug infused in the last hour, sampled
        * each second, has reached the prescribed limit;  on the maximum dose warning Alarm_Thread
        * asks for the KVO rate, which Rate_Controller then commands. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.clinician_bolus_max_dose_warning; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : iPCA_Types::DrugVolume = prescription.max_drug_per_hour;
      }
      attribute :>> proof = ("MDW.MDW_correct",
          "Values.pom_reaches",
          "AT.AT_correct",
          "PCA.PCA_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::at_max",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::near_max",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::fill",
          "PO/MDW_0.po Max_Drug_Per_Hour_Watcher.i::slide",
          "PO/SYS_0.po Operation_Thread_Group.i::pom",
          "PO/SYS_0.po Operation_Thread_Group.i::ifl_value",
          "PO/SYS_0.po Operation_Thread_Group.i::mdh_value",
          "PO/AT_0.po Alarm_Thread.i::md",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare");
    }


    // 5.1 Sensors
    verification <'V5.1.0(1)'> verify_measure_drug_flow : PCA_VCP[1] :> pump_cases {
      doc /* Compare the pump's measured flow with a reference flow meter's, across its flow range.
        * actualValue:  the flow the pump measures. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.measure_drug_flow; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate = referenceFlow;
        attribute :>> tolerance : iPCA_Types::FlowRate = referenceFlow * 0.01;
      }
    }

    verification <'V5.1.0(1)-design'> verify_measure_drug_flow_design : PCA_VCP[1] :> pump_cases {
      doc /* The tolerance the design allows its flow sensors, a fraction of the flow, is within the
        * requirement's, 1 percent. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.measure_drug_flow; }
      attribute :>> actualValue : Real =
        props.Measured_Drug_Flow_Rate_Tolerance;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : Real = 0.01;
      }
    }

    verification <'V5.1.0(2)'> verify_detect_downstream_occlusion : PCA_VCP[1] :> pump_cases {
      doc /* Clamp the infusion tube between the pump and the patient.  Expected:  the pump detects
        * a downstream occlusion. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.detect_downstream_occlusion; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.1.0(3)'> verify_detect_upstream_occlusion : PCA_VCP[1] :> pump_cases {
      doc /* Clamp the tube between the reservoir and the pump.  Expected:  the pump detects an
        * upstream occlusion. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.detect_upstream_occlusion; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.1.0(4)'> verify_detect_air_in_line_embolism : PCA_VCP[1] :> pump_cases {
      doc /* Inject an air bubble into the infusion tube.  Expected:  the pump detects air in
        * line. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.detect_air_in_line_embolism; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 5.2 Actuators
    verification <'V5.2.0(1)'> verify_pump_drug : PCA_VCP[1] :> pump_cases {
      doc /* Command basal, bolus and KVO infusion in turn.  actualValue:  the flow at the drug
        * outlet.
        * Proved:  the rate commanded is the prescribed one, or KVO, and is the rate infused, if
        * the mechanical pump infuses at the rate it is given. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.pump_drug; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate = commandedFlow;
        attribute :>> tolerance : iPCA_Types::FlowRate {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::sap",
          "PO/PCA_0.po Rate_Controller.i::patient_button",
          "PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare",
          "PO/SYS_0.po PCA_Function.i::o_sa_1_value",
          "PO/SYS_0.po Open_PCA_Context.i::infusion_set_1_value");
    }

    verification <'V5.2.0(2)'> verify_halt_pumping : PCA_VCP[1] :> pump_cases {
      doc /* Raise in turn each alarm whose pump rate is off, and command a stop.  actualValue:  the
        * flow at the drug outlet once the pump has halted.
        * Proved:  whenever Alarm_Thread takes a transition that must stop the pump, or the error
        * detector halts it, the event arrives at the pump's halt;  Alarm_Thread's arrives at
        * Rate_Controller too (2027-01-01), which commands 0;  as it does on the stop button's
        * halt_infusion (see stop_infusion).
        * How soon:  each hazard is answered in the second it is reported, whatever is reported with
        * it, so the halt arrives within the delay of one connection, from the safety subsystem to
        * the pump (HazardsAnswered.stops_within, halt_within, 2026-12-29).  Assumed:  the thread
        * runs at once, and a report waits in its port until taken.
        * To be measured:  that delay, and the thread's time to run.  No requirement gives a time
        * from hazard to halt to compare them with. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.halt_pumping; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
      }
      attribute :>> proof = ("StopPump.alarm_thread_halts",
          "StopPump.alarm_thread_tells_operation",
          "StopPump.error_detector_halts",
          "AT.AT_correct",
          "PCA.PCA_correct",
          "StopButton.stop_commands_zero",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::er",
          "PO/AT_0.po Alarm_Thread.i::ph",
          "PO/AT_0.po Alarm_Thread.i::np",
          "PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/AT_0.po Alarm_Thread.i::bub",
          "PO/AT_0.po Alarm_Thread.i::ass",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::stop_ButtonDuringSquare",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpKVORate",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpNetworkKVORate",
          "PO/SYS_0.po PCA_Function.i::ha_1",
          "PO/SYS_0.po PCA_Function.i::ha_2");
    }

    verification <'V5.2.0(3)'> verify_reverse_flow : PCA_VCP[1] :> pump_cases {
      doc /* Stop the pump and raise the pressure on the patient's side.  actualValue:  the flow at
        * the drug outlet, negative if into the pump. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.reverse_flow; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
      }
    }


    // 5.3 Device Parameters
    verification <'V5.3.0(1)'> verify_device_parameters : PCA_VCP[1] :> pump_cases {
      doc /* Scan a prescription and compare each of the pump's parameters with it.  Expected:  they
        * agree.
        * Proved:  the VTBI, rates, minimum time between boluses and maximum drug per hour that
        * Prescription_Checker puts out are the prescription's, except the square bolus rate,
        * which is the drug record's, and are what the threads that use them assume. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.device_parameters; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PC.PC_correct",
          "Values.vtb_value_reaches",
          "Values.sbr_value_reaches",
          "Values.pbr_value_reaches",
          "Values.bar_value_reaches",
          "Values.mtbb_value_reaches",
          "Values.mdh_value_reaches");
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft",
          "PO/SYS_0.po Operation_Thread_Group.i::vtb_value",
          "PO/SYS_0.po Operation_Thread_Group.i::sbr_value",
          "PO/SYS_0.po Operation_Thread_Group.i::pbr_value",
          "PO/SYS_0.po Operation_Thread_Group.i::bar_value",
          "PO/SYS_0.po Operation_Thread_Group.i::mtbb_value",
          "PO/SYS_0.po Operation_Thread_Group.i::mdh_value");
    }


    // 5.4 Alarms
    verification <'V5.4.0(1)'> verify_issue_alarms_and_warnings : PCA_VCP[1] :> pump_cases {
      doc /* Raise in turn each condition of Table PCA Pump Alarm Priority and Alarm Pump Rate.
        * Expected:  its alarm or warning is issued each time.
        * Proved:  each transition Alarm_Thread takes on a condition sends the alarm or warning of
        * that condition.
        * By inspection:  it hears every condition in its one listening state, whatever alarm or
        * warning it has issued;  those a sensor or watcher reports repeatedly it issues once,
        * until the alarms are reset or the stop button is pressed.
        * Limits:  no power (neither battery nor supply usable) has no alarm of its own, only
        * those of its two parts. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.issue_alarms_and_warnings; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::md",
          "PO/AT_0.po Alarm_Thread.i::bw",
          "PO/AT_0.po Alarm_Thread.i::hlv",
          "PO/AT_0.po Alarm_Thread.i::dnl",
          "PO/AT_0.po Alarm_Thread.i::sec",
          "PO/AT_0.po Alarm_Thread.i::er",
          "PO/AT_0.po Alarm_Thread.i::lr",
          "PO/AT_0.po Alarm_Thread.i::pf",
          "PO/AT_0.po Alarm_Thread.i::ph",
          "PO/AT_0.po Alarm_Thread.i::d",
          "PO/AT_0.po Alarm_Thread.i::btlo",
          "PO/AT_0.po Alarm_Thread.i::voo",
          "PO/AT_0.po Alarm_Thread.i::psf",
          "PO/AT_0.po Alarm_Thread.i::bbu",
          "PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/AT_0.po Alarm_Thread.i::bub",
          "PO/AT_0.po Alarm_Thread.i::door",
          "PO/AT_0.po Alarm_Thread.i::ass",
          "PO/AT_0.po Alarm_Thread.i::lp",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/AT_0.po Alarm_Thread.i::basu",
          "PO/AT_0.po Alarm_Thread.i::bolu",
          "PO/AT_0.po Alarm_Thread.i::sbu");
    }

    verification <'V5.4.0(2)'> verify_basal_over_infusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* During basal infusion, make the delivered flow more than the setting by more than its
        * tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the alarm is
        * issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a basal over-infusion if every
        * sample over more than 5 minutes, the setting not changing, was more than 0.5 ml/hr plus
        * 1 % of the setting over it; and if it reports none, there is none.  When it is reported
        * to it, Alarm_Thread issues the alarm and asks for the KVO rate.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  Alarm_Thread announces it once, though it is reported at each period it
        * lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 5 [SI::min];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.basal_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::basal_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::basal_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/SYS_0.po PCA_Alarm_Process.i::baso");
    }

    verification <'V5.4.0(2)-immediate'> verify_basal_over_infusion_alarm_immediate : PCA_VCP[1]
        :> pump_cases {
      doc /* Let the pump go into free flow during basal infusion.  actualValue:  how long it has;
        * alarmed:  the alarm is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a basal over-infusion if the
        * measured flow is more than twice the setting, and over tolerance, the mode and setting
        * having been the same for 1 second; and if it reports none, there is none.  When it is
        * reported to it, Alarm_Thread issues the alarm and asks for the KVO rate.
        * Limits:  a flow is not taken to be free in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.basal_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::basal_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::basal_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/SYS_0.po PCA_Alarm_Process.i::baso");
    }

    verification <'V5.4.0(3)'> verify_basal_under_infusion_warning : PCA_VCP[1] :> pump_cases {
      doc /* During basal infusion, make the delivered flow less than the setting by more than its
        * tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the warning is
        * issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a basal under-infusion if every
        * sample over more than 5 minutes, the setting not changing, was more than 0.5 ml/hr plus
        * 1 % of the setting under it; and if it reports none, there is none.  When it is reported
        * to it, Alarm_Thread issues the warning.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  no flow is that far under a setting of about 0.5 ml/hr or less, for which
        * only a stopped flow is reported;  Alarm_Thread announces it once, though it is reported
        * at each period it lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 5 [SI::min];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.basal_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::basal_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::basal_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::basu",
          "PO/SYS_0.po PCA_Alarm_Process.i::basu");
    }

    verification <'V5.4.0(3)-immediate'> verify_basal_under_infusion_warning_immediate : PCA_VCP[1]
        :> pump_cases {
      doc /* Stop the flow during basal infusion.  actualValue:  how long it has;  alarmed:  the
        * warning is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a basal under-infusion if the
        * measured flow is none the sensor can tell, at most 0.1 ml/hr, when the setting is over
        * 0.2 ml/hr, the mode and setting having been the same for 1 second; and if it reports
        * none, there is none.  When it is reported to it, Alarm_Thread issues the warning.
        * Limits:  a flow is not taken to be stopped in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.basal_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.basal_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::basal_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::basal_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::basu",
          "PO/SYS_0.po PCA_Alarm_Process.i::basu");
    }

    verification <'V5.4.0(4)'> verify_bolus_over_infusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* During patient's bolus infusion, make the delivered flow more than the setting by more
        * than its tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the alarm
        * is issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a patient's bolus over-infusion
        * if every sample over more than 10 seconds, the setting not changing, was more than 0.5
        * ml/hr over the setting; and if it reports none, there is none.  When it is reported to
        * it, Alarm_Thread issues the alarm and asks for the KVO rate.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  Alarm_Thread announces it once, though it is reported at each period it
        * lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.bolus_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 10 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.bolus_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::bolus_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/SYS_0.po PCA_Alarm_Process.i::bolo");
    }

    verification <'V5.4.0(4)-immediate'> verify_bolus_over_infusion_alarm_immediate : PCA_VCP[1]
        :> pump_cases {
      doc /* Let the pump go into free flow during patient's bolus infusion.  actualValue:  how long
        * it has;  alarmed:  the alarm is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a patient's bolus over-infusion
        * if the measured flow is more than twice the setting, and over tolerance, the mode and
        * setting having been the same for 1 second; and if it reports none, there is none.  When
        * it is reported to it, Alarm_Thread issues the alarm and asks for the KVO rate.
        * Limits:  a flow is not taken to be free in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.bolus_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.bolus_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::bolus_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/SYS_0.po PCA_Alarm_Process.i::bolo");
    }

    verification <'V5.4.0(5)'> verify_bolus_under_infusion_warning : PCA_VCP[1] :> pump_cases {
      doc /* During patient's bolus infusion, make the delivered flow less than the setting by more
        * than its tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the
        * warning is issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a patient's bolus under-
        * infusion if every sample over more than 10 seconds, the setting not changing, was more
        * than 0.5 ml/hr plus 1 % of the setting under it; and if it reports none, there is none.
        * When it is reported to it, Alarm_Thread issues the warning.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  no flow is that far under a setting of about 0.5 ml/hr or less, for which
        * only a stopped flow is reported;  Alarm_Thread announces it once, though it is reported
        * at each period it lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.bolus_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 10 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.bolus_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::bolus_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::bolu",
          "PO/SYS_0.po PCA_Alarm_Process.i::bolu");
    }

    verification <'V5.4.0(5)-immediate'> verify_bolus_under_infusion_warning_immediate : PCA_VCP[1]
        :> pump_cases {
      doc /* Stop the flow during patient's bolus infusion.  actualValue:  how long it has;
        * alarmed: the warning is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a patient's bolus under-
        * infusion if the measured flow is none the sensor can tell, at most 0.1 ml/hr, when the
        * setting is over 0.2 ml/hr, the mode and setting having been the same for 1 second; and
        * if it reports none, there is none.  When it is reported to it, Alarm_Thread issues the
        * warning.
        * Limits:  a flow is not taken to be stopped in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.bolus_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.bolus_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::bolus_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::bolu",
          "PO/SYS_0.po PCA_Alarm_Process.i::bolu");
    }

    verification <'V5.4.0(6)'> verify_square_bolus_over_infusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* During clinician's bolus infusion, make the delivered flow more than the setting by
        * more than its tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the
        * alarm is issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a clinician's bolus over-
        * infusion if every sample over more than 1 minute, the setting not changing, was more
        * than 0.5 ml/hr plus 1 % of the setting over it; and if it reports none, there is none.
        * When it is reported to it, Alarm_Thread issues the alarm and asks for the KVO rate.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  Alarm_Thread announces it once, though it is reported at each period it
        * lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.square_bolus_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 1 [SI::min];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.square_bolus_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/SYS_0.po PCA_Alarm_Process.i::sbo");
    }

    verification <'V5.4.0(6)-immediate'> verify_square_bolus_over_infusion_alarm_immediate
        : PCA_VCP[1] :> pump_cases {
      doc /* Let the pump go into free flow during clinician's bolus infusion.  actualValue:  how
        * long it has;  alarmed:  the alarm is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a clinician's bolus over-
        * infusion if the measured flow is more than twice the setting, and over tolerance, the
        * mode and setting having been the same for 1 second; and if it reports none, there is
        * none.  When it is reported to it, Alarm_Thread issues the alarm and asks for the KVO
        * rate.
        * Limits:  a flow is not taken to be free in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.square_bolus_over_infusion_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.square_bolus_over_reaches", "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_over",
          "PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_much",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/SYS_0.po PCA_Alarm_Process.i::sbo");
    }

    verification <'V5.4.0(7)'> verify_square_bolus_under_infusion_warning : PCA_VCP[1]
        :> pump_cases {
      doc /* During clinician's bolus infusion, make the delivered flow less than the setting by
        * more than its tolerance, for ever longer times.  actualValue:  how long;  alarmed:  the
        * warning is issued.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a clinician's bolus under-
        * infusion if every sample over more than 1 minute, the setting not changing, was more
        * than 0.5 ml/hr plus 1 % of the setting under it; and if it reports none, there is none.
        * When it is reported to it, Alarm_Thread issues the warning.
        * Limits:  a test must allow for the sensor's tolerance, 1 % of the flow (R5.1.0(1)), and
        * two periods;  no flow is that far under a setting of about 0.5 ml/hr or less, for which
        * only a stopped flow is reported;  Alarm_Thread announces it once, though it is reported
        * at each period it lasts, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.square_bolus_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 1 [SI::min];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.square_bolus_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::sbu",
          "PO/SYS_0.po PCA_Alarm_Process.i::sbu");
    }

    verification <'V5.4.0(7)-immediate'> verify_square_bolus_under_infusion_warning_immediate
        : PCA_VCP[1] :> pump_cases {
      doc /* Stop the flow during clinician's bolus infusion.  actualValue:  how long it has;
        * alarmed:  the warning is issued, immediately.
        * Proved:  at each period, 5 ms, Flow_Rate_Checker reports a clinician's bolus under-
        * infusion if the measured flow is none the sensor can tell, at most 0.1 ml/hr, when the
        * setting is over 0.2 ml/hr, the mode and setting having been the same for 1 second; and
        * if it reports none, there is none.  When it is reported to it, Alarm_Thread issues the
        * warning.
        * Limits:  a flow is not taken to be stopped in the first second after the mode or setting
        * changes, for it takes time to follow (a design choice);  Alarm_Thread announces it once,
        * though it is reported at each period it lasts, until the alarms are reset or the stop
        * button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.square_bolus_under_infusion_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 0 [SI::s];
      }
      attribute :>> proof = ("FRC.FRC_correct", "FlowCheck.rate_reaches_check",
          "FlowCheck.mode_reaches_check", "FlowCheck.square_bolus_under_reaches", "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_under",
          "PO/FRC_0.po Flow_Rate_Checker.i::square_bolus_well",
          "PO/FRC_0.po Flow_Rate_Checker.i::same",
          "PO/FRC_0.po Flow_Rate_Checker.i::too_little",
          "PO/SYS_0.po PCA_Function.i::o_s_1_value",
          "PO/SYS_0.po PCA_Function.i::o_s_17_value",
          "PO/SYS_0.po PCA_Function.i::s_p_3_value",
          "PO/AT_0.po Alarm_Thread.i::sbu",
          "PO/SYS_0.po PCA_Alarm_Process.i::sbu");
    }

    verification <'V5.4.0(8)'> verify_pump_overheated_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Heat the pump.  actualValue:  its temperature, 55 degrees C being 328.15 K;  alarmed:
        * the pump overheated alarm is issued.
        * Proved:  when the pump reports it is too hot, Alarm_Thread issues the alarm and stops
        * the pump.  The temperature at which the pump does so is the hardware's, and only
        * tested. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.pump_overheated_alarm; }
      attribute :>> actualValue : ISQBase::ThermodynamicTemperatureValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::ThermodynamicTemperatureValue = 328.15 [SI::K];
      }
      attribute :>> proof = ("AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = "PO/AT_0.po Alarm_Thread.i::ph";
    }


    // 5.4.1 Alarm Priority
    verification <'V5.4.1(1)'> verify_alarm_priority : PCA_VCP[1] :> pump_cases {
      doc /* Inspect each alarm's and warning's priority against IEC 60601-1-8's Table 201.
        * Expected:  they agree. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.alarm_priority; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.4.1(2)'> verify_alarm_pump_rate : PCA_VCP[1] :> pump_cases {
      doc /* Raise in turn each alarm and warning of Table PCA Pump Alarm Priority and Alarm Pump
        * Rate.  Expected:  the pump goes to the table's rate each time.
        * Proved:  Alarm_Thread stops the pump for the alarms whose rate is off, and asks for the
        * KVO rate for over-infusion, maximum dose reached, low battery, low reservoir and long
        * pause;  Rate_Controller then commands it.
        * By inspection:  for the others, a patient's bolus withheld and an open door among them,
        * it sends no pump rate, and the rate goes on. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alarm_pump_rate; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "PCA.PCA_correct",
          "HazardsAnswered.every_hazard_answered",
          "HazardsAnswered.stops_within",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::er",
          "PO/AT_0.po Alarm_Thread.i::ph",
          "PO/AT_0.po Alarm_Thread.i::np",
          "PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/AT_0.po Alarm_Thread.i::bub",
          "PO/AT_0.po Alarm_Thread.i::ass",
          "PO/AT_0.po Alarm_Thread.i::md",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/AT_0.po Alarm_Thread.i::btlo",
          "PO/AT_0.po Alarm_Thread.i::lr",
          "PO/AT_0.po Alarm_Thread.i::lp",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_ButtonDuringSquare");
    }

    verification <'V5.4.1(3)'> verify_power_and_battery_failure : PCA_VCP[1] :> pump_cases {
      doc /* Fail the battery, the mains and both.  Expected:  the pump stops only when both have
        * failed, and otherwise goes on at its previous rate.
        * Proved:  Power_Control sends no_power only when the battery is defective and the
        * supply's voltage is out of range, and on it Alarm_Thread stops the pump.
        * By inspection:  on a defective battery, a supply failure or a supply voltage out of
        * range alone it sends no pump rate, so the rate goes on.
        * Limits:  a battery low but not defective takes the pump to the KVO rate, whatever the
        * supply, as Table PCA Pump Alarm Priority and Alarm Pump Rate has it;  Power_Control
        * samples once a minute. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.power_and_battery_failure; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::np",
          "PO/AT_0.po Alarm_Thread.i::d",
          "PO/AT_0.po Alarm_Thread.i::psf",
          "PO/AT_0.po Alarm_Thread.i::voo");
    }


    // 5.4.2 Alarm Visual
    verification <'V5.4.2(1)'> verify_visual_alarm_signal : PCA_VCP[1] :> pump_cases {
      doc /* Move away from an alarming pump.  actualValue:  the greatest distance at which the
        * visual alarm signal's priority is perceived correctly. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.visual_alarm_signal; }
      attribute :>> actualValue : ISQBase::LengthValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::LengthValue = 4 [SI::m];
      }
    }

    verification <'V5.4.2(2)-high_frequency'> verify_alarm_indicator_appearance_high_frequency
        : PCA_VCP[1] :> pump_cases {
      doc /* Measure the high-priority indicator's flashing frequency. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.alarm_indicator_appearance; }
      attribute :>> actualValue : ISQSpaceTime::FrequencyValue;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : ISQSpaceTime::FrequencyValue = 1.4 [SI::Hz];
        attribute :>> upperBound : ISQSpaceTime::FrequencyValue = 2.8 [SI::Hz];
      }
    }

    verification <'V5.4.2(2)-high_duty_cycle'> verify_alarm_indicator_appearance_high_duty_cycle
        : PCA_VCP[1] :> pump_cases {
      doc /* Measure the high-priority indicator's duty cycle, in percent. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.alarm_indicator_appearance; }
      attribute :>> actualValue : Real;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : Real = 20.0;
        attribute :>> upperBound : Real = 80.0;
      }
    }

    verification <'V5.4.2(2)-medium_frequency'> verify_alarm_indicator_appearance_medium_frequency
        : PCA_VCP[1] :> pump_cases {
      doc /* Measure the medium-priority indicator's flashing frequency. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.alarm_indicator_appearance; }
      attribute :>> actualValue : ISQSpaceTime::FrequencyValue;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : ISQSpaceTime::FrequencyValue = 0.4 [SI::Hz];
        attribute :>> upperBound : ISQSpaceTime::FrequencyValue = 0.8 [SI::Hz];
      }
    }

    verification <'V5.4.2(2)-medium_duty_cycle'> verify_alarm_indicator_appearance_medium_duty_cycle
        : PCA_VCP[1] :> pump_cases {
      doc /* Measure the medium-priority indicator's duty cycle, in percent. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.alarm_indicator_appearance; }
      attribute :>> actualValue : Real;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : Real = 20.0;
        attribute :>> upperBound : Real = 60.0;
      }
    }

    verification <'V5.4.2(2)-color'> verify_alarm_indicator_appearance_color : PCA_VCP[1]
        :> pump_cases {
      doc /* Look at the indicator at each priority.  Expected:  red for high, yellow for medium,
        * and cyan, constantly on, for low. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.alarm_indicator_appearance; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.4.2(3)'> verify_see_alarm_signal : PCA_VCP[1] :> pump_cases {
      doc /* Move away from an alarming pump.  actualValue:  the greatest distance at which the
        * signal naming the alarm condition and its priority is legible. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.see_alarm_signal; }
      attribute :>> actualValue : ISQBase::LengthValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::LengthValue = 1 [SI::m];
      }
    }

    verification <'V5.4.2(4)'> verify_alarm_symbols : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the visual alarms' symbols against IEC 60601-1-8's Table D.201.  Expected:
        * they agree. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.alarm_symbols; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 5.4.3 Alarm Audible
    verification <'V5.4.3(1)'> verify_audible_alarms_signals : PCA_VCP[1] :> pump_cases {
      doc /* Measure the audible alarm signals' pulses, bursts and harmonics.  Expected:  they meet
        * Tables 203 and 204 of IEC 60601-1-8. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.audible_alarms_signals; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.4.3(2)'> verify_auditory_volume : PCA_VCP[1] :> pump_cases {
      doc /* Measure the audible alarm signals' volume.  Expected:  it conforms to Section 201.3.3.2
        * of IEC 60601-1-8. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.auditory_volume; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.4.3(3)'> verify_alarm_melody : PCA_VCP[1] :> pump_cases {
      doc /* Listen to the alarm at each priority.  Expected:  C d g for medium, C d g - C d for
        * high, e c for warnings and low. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.alarm_melody; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.4.3(4)'> verify_harmonic_components : PCA_VCP[1] :> pump_cases {
      doc /* Analyze the spectrum of each tone of the melody.  actualValue:  the fewest harmonic
        * components a tone has between 300 Hz and 4000 Hz. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.harmonic_components; }
      attribute :>> actualValue : Natural;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : Natural = 4;
      }
    }

    verification <'V5.4.3(5)'> verify_paused_alarms_reactivate : PCA_VCP[1] :> pump_cases {
      doc /* Pause the audible alarms during an alarm.  actualValue:  the time until they sound
        * again.
        * Proved:  Alarm_Signal_Thread, 10 minutes after it paused the alarm signals, turns them
        * on again (Alarm_Pause_Duration_s).
        * Limits:  that the panel's sound follows the thread's signal is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.paused_alarms_reactivate; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : ISQBase::DurationValue = 10 [SI::min];
        attribute :>> tolerance : ISQBase::DurationValue {
          doc /* the Requirements give none:  to be chosen */ }
      }
      attribute :>> proof = "ASG.ASG_correct";
      attribute :>> po = ("PO/ASG_0.po Alarm_Signal_Thread.i::pause",
          "PO/ASG_0.po Alarm_Signal_Thread.i::pause_ends");
    }


    // 5.4.4 Alarms Networked
    verification <'V5.4.4(1)'> verify_alarms_in_order : PCA_VCP[1] :> pump_cases {
      doc /* Raise several alarms at known times.  Expected:  they are issued in the order they
        * occurred.
        * Proved:  each transition Alarm_Thread takes on a condition sends that condition's alarm
        * or warning.
        * By inspection:  it hears every condition in its one listening state, to which each such
        * transition returns, so none is missed for an earlier one;  it issues them in the order
        * it is dispatched on them.
        * Limits:  events that arrive at the same instant, at different ports, have no order. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alarms_in_order; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::md",
          "PO/AT_0.po Alarm_Thread.i::bw",
          "PO/AT_0.po Alarm_Thread.i::hlv",
          "PO/AT_0.po Alarm_Thread.i::dnl",
          "PO/AT_0.po Alarm_Thread.i::sec",
          "PO/AT_0.po Alarm_Thread.i::er",
          "PO/AT_0.po Alarm_Thread.i::lr",
          "PO/AT_0.po Alarm_Thread.i::pf",
          "PO/AT_0.po Alarm_Thread.i::ph",
          "PO/AT_0.po Alarm_Thread.i::d",
          "PO/AT_0.po Alarm_Thread.i::btlo",
          "PO/AT_0.po Alarm_Thread.i::voo",
          "PO/AT_0.po Alarm_Thread.i::psf",
          "PO/AT_0.po Alarm_Thread.i::bbu",
          "PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/AT_0.po Alarm_Thread.i::bub",
          "PO/AT_0.po Alarm_Thread.i::door",
          "PO/AT_0.po Alarm_Thread.i::ass",
          "PO/AT_0.po Alarm_Thread.i::lp",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/AT_0.po Alarm_Thread.i::basu",
          "PO/AT_0.po Alarm_Thread.i::bolu",
          "PO/AT_0.po Alarm_Thread.i::sbu");
    }

    verification <'V5.4.4(2)'> verify_network_loss_reactivates_alarms : PCA_VCP[1] :> pump_cases {
      doc /* Pause the alarms through the network interface, then disconnect the network.  Expected:
        * they sound again.
        * Proved:  Alarm_Signal_Thread, told that the network is lost, turns the alarm signals on
        * again if they were paused or silenced through the network.
        * By inspection:  iPCA_Network_Interface_Thread reports the network lost 30 seconds after
        * the last message from it (Network_Timeout_s, a design choice).
        * Gap:  nothing in the design yet sends that thread a message from the network, so it
        * never finds the network to lose. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.network_loss_reactivates_alarms; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "ASG.ASG_correct";
      attribute :>> po = ("PO/ASG_0.po Alarm_Signal_Thread.i::network_lost_paused",
          "PO/ASG_0.po Alarm_Signal_Thread.i::reactivate_paused",
          "PO/ASG_0.po Alarm_Signal_Thread.i::network_lost_silenced",
          "PO/ASG_0.po Alarm_Signal_Thread.i::reactivate_silenced");
    }


    // 5.5 Control Panel
    verification <'V5.5.0(1)'> verify_control_panel_display : PCA_VCP[1] :> pump_cases {
      doc /* Start an infusion.  Expected:  the control panel displays the patient's data, the
        * prescription and the infusion rate. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.control_panel_display; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(2)'> verify_start_button : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the pump.  Expected:  it has a start button. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.start_button; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(3)'> verify_start_infusion : PCA_VCP[1] :> pump_cases {
      doc /* Press the start button after priming.  actualValue:  the flow at the drug outlet.
        * Proved:  on begin_infusion after priming, Rate_Controller commands the basal rate, with
        * the prescription approved.  Boss_Thread infuses only by way of every step of UC1
        * (PowerOn.only_way), and what it sends on the way, begin_infusion when the prescription is
        * approved, begin_priming, end_priming, then begin_infusion on the start button, reaches
        * Rate_Controller, which, told them in that order, infuses at the basal rate
        * (PowerOn.start_up;  2026-12-29).
        * Assumed:  an event that arrives waits until it is heard, and nothing else arrives with
        * it. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.start_infusion; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate = prescription.basal_flow_rate;
        attribute :>> tolerance : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PowerOn.only_way",
          "PowerOn.start_up",
          "PowerOn.start_button_acts",
          "BT.BT_correct",
          "PCA.PCA_correct",
          "InfusionRate.rate_reaches_patient");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC1_9c",
          "PO/BT_0.po Boss_Thread.i::UC1_15",
          "PO/PCA_0.po Rate_Controller.i::sap",
          "PO/SYS_0.po Operation_Thread_Group.i::bi");
    }

    verification <'V5.5.0(4)'> verify_helpful_messages : PCA_VCP[1] :> pump_cases {
      doc /* Take the pump through each use case and exception case.  Expected:  each message tells
        * the clinician what happened and what to do. */
      @VerificationMethod { kind = VerificationMethodKind::demo; }
      objective { verify reqs.helpful_messages; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(5)'> verify_stop_button : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the pump.  Expected:  it has a stop button. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.stop_button; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(6)'> verify_stop_infusion : PCA_VCP[1] :> pump_cases {
      doc /* Press the stop button during infusion.  actualValue:  the flow at the drug outlet once
        * the current stroke is complete.
        * Proved:  in each state that infuses, when Boss_Thread's halt_infusion, on the stop button,
        * arrives, Rate_Controller may take a transition that commands 0 and halts (2026-12-28).
        * Boss_Thread sends it whenever it takes the stop button while infusing, it arrives, and if
        * Rate_Controller is listening and nothing else comes with it, that is the transition it
        * takes (PowerOn.stop_button_acts, 2026-12-29). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.stop_infusion; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
      }
      attribute :>> proof = ("StopButton.stop_ready",
          "StopButton.stop_commands_zero",
          "StopButton.stop_then",
          "PowerOn.stop_button_acts",
          "BT.BT_correct",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC1_16",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::stop_ButtonDuringSquare",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpKVORate",
          "PO/PCA_0.po Rate_Controller.i::stop_PumpNetworkKVORate");
    }

    verification <'V5.5.0(7)'> verify_clinician_bolus_request : PCA_VCP[1] :> pump_cases {
      doc /* Request a bolus and choose its duration at the control panel.  Expected:  both are
        * accepted. */
      @VerificationMethod { kind = VerificationMethodKind::demo; }
      objective { verify reqs.clinician_bolus_request; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(9)'> verify_soft_limit_confirmation : PCA_VCP[1] :> pump_cases {
      doc /* Scan a prescription outside a soft limit but within the hard ones.  Expected:  a
        * visible and audible warning, and no infusion until the clinician confirms.
        * Proved:  Prescription_Checker warns only of a soft limit violated, and approves such a
        * prescription only once the clinician has. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.soft_limit_confirmation; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "PC.PC_correct";
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::badsoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft",
          "PO/PC_0.po Prescription_Checker.i::nosoft",
          "PO/SYS_0.po PCA_Function.i::o_g_21",
          "PO/SYS_0.po PCA_Function.i::o_g_23");
    }

    verification <'V5.5.0(10)'> verify_hard_limit : PCA_VCP[1] :> pump_cases {
      doc /* Scan a prescription outside a hard limit.  Expected:  it is rejected, visibly and
        * audibly.
        * Proved:  no prescription outside a hard limit is approved, and the violation is reported
        * to Alarm_Thread, which issues its warning. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.hard_limit; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PC.PC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::okhard",
          "PO/PC_0.po Prescription_Checker.i::badhard",
          "PO/SYS_0.po PCA_Function.i::o_s_7",
          "PO/AT_0.po Alarm_Thread.i::hlv");
    }

    verification <'V5.5.0(11)'> verify_show_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Raise each alarm.  Expected:  the control panel shows it as Alarm Visual's requirements
        * have it. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.show_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(12)'> verify_sound_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Raise each alarm.  Expected:  the control panel sounds it as Alarm Audible's
        * requirements have it. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.sound_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(13)'> verify_stop_silences_alarms : PCA_VCP[1] :> pump_cases {
      doc /* Press the stop button during an alarm, and while alarms are inactivated.  Expected:
        * every alarm falls silent and the inactivation ends.
        * Proved:  on the stop button Alarm_Thread clears its alarm and warning, and
        * Alarm_Signal_Thread, if the alarm signals were paused or silenced, turns them on again.
        * Limits:  that the panel falls silent when the alarm is cleared is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.stop_silences_alarms; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "ASG.ASG_correct");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::clear",
          "PO/ASG_0.po Alarm_Signal_Thread.i::stop_paused",
          "PO/ASG_0.po Alarm_Signal_Thread.i::stop_silenced");
    }

    verification <'V5.5.0(14)'> verify_inactivate_audible_alarms_indefinitely : PCA_VCP[1]
        :> pump_cases {
      doc /* Inactivate the audible alarms indefinitely at the control panel, then raise an alarm.
        * Expected:  it is shown but not heard.
        * Proved:  Alarm_Signal_Thread, when the clinician chooses to turn the alarm signals off,
        * puts that out to the panel;  no time ends it.
        * Limits:  that the panel's sound follows the thread's signal is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.inactivate_audible_alarms_indefinitely; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "ASG.ASG_correct";
      attribute :>> po = "PO/ASG_0.po Alarm_Signal_Thread.i::turn_off";
    }

    verification <'V5.5.0(15)'> verify_inactivate_audible_alarms_temporarily : PCA_VCP[1]
        :> pump_cases {
      doc /* Pause the audible alarms at the control panel, then raise an alarm.  Expected:  it is
        * shown but not heard until the pause ends.
        * Proved:  Alarm_Signal_Thread, when the clinician chooses to pause the alarm signals,
        * puts that out to the panel, and 10 minutes later turns them on again.
        * Limits:  that the panel's sound follows the thread's signal is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.inactivate_audible_alarms_temporarily; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "ASG.ASG_correct";
      attribute :>> po = ("PO/ASG_0.po Alarm_Signal_Thread.i::pause",
          "PO/ASG_0.po Alarm_Signal_Thread.i::pause_ends");
    }

    verification <'V5.5.0(16)'> verify_cancel_alarm_signal_inactivation : PCA_VCP[1] :> pump_cases {
      doc /* Inactivate the audible alarms, then cancel it, during an alarm.  Expected:  the alarm
        * is heard again.
        * Proved:  Alarm_Signal_Thread, when the clinician chooses to turn the alarm signals on,
        * puts that out to the panel.
        * Limits:  that the panel's sound follows the thread's signal is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.cancel_alarm_signal_inactivation; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "ASG.ASG_correct";
      attribute :>> po = "PO/ASG_0.po Alarm_Signal_Thread.i::turn_on";
    }

    verification <'V5.5.0(17)'> verify_inactive_auditory_alarm_symbol : PCA_VCP[1] :> pump_cases {
      doc /* Inactivate the audible alarms.  Expected:  the control panel displays Table D.201's
        * inactive auditory alarm symbol. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.inactive_auditory_alarm_symbol; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(18)'> verify_alert_stop_start_sequence : PCA_VCP[1] :> pump_cases {
      doc /* Repeat the same alert, stop and start.  actualValue:  how many times in ten minutes;
        * alarmed:  infusion stops and an audible alarm sounds.
        * Proved:  Alert_Sequence_Watcher sends alert_stop_start only when the last three
        * sequences of alert, stop and start were completed within 10 minutes;  that event arrives
        * at Alarm_Thread, which issues its alarm and stops the pump.
        * Limits:  the sequences of any alerts are counted together, not only those of the same
        * one, so the pump may stop sooner than the requirement asks, never later. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.alert_stop_start_sequence; }
      attribute :>> actualValue : Natural;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : Natural = 2;
      }
      attribute :>> proof = ("ASW.ASW_correct",
          "AlertSequence.third_reaches",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/ASW_0.po Alert_Sequence_Watcher.i::third",
          "PO/ASW_0.po Alert_Sequence_Watcher.i::third_alerted",
          "PO/SYS_0.po PCA_Alarm_Process.i::sqs",
          "PO/AT_0.po Alarm_Thread.i::ass");
    }

    verification <'V5.5.0(19)'> verify_sound_of_audible_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump on.  Expected:  after its self-test the control panel sounds the audible
        * alarm. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.sound_of_audible_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(20)'> verify_display_of_visual_information : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump on.  Expected:  after its self-test the control panel displays visual
        * information. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.display_of_visual_information; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(21)'> verify_tactile_response : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump on and press a button when asked.  Expected:  the control panel
        * responds. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.tactile_response; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.5.0(22)'> verify_resume_infusion : PCA_VCP[1] :> pump_cases {
      doc /* Stop the infusion, then press the start button.  actualValue:  the flow at the drug
        * outlet.
        * Proved:  stopped while infusing at the basal or a bolus's rate, the pump waits for
        * begin_infusion, which Boss_Thread sends on the start button (its UC7), and then
        * Rate_Controller commands the basal rate.  Stopped at an alarm's or warning's KVO rate, or
        * if an alarm or warning whose pump rate is off or KVO comes while it is stopped, it stays
        * suspended (decided 2026-12-29), but for flushing (UC8), which 'start' does not follow.
        * At a KVO rate commanded over the network (UC5), start resumes the basal rate too;  at an
        * alarm's or warning's KVO rate it does not, whichever came first.  To be tested as well.
        * The network's KVO command changes nothing while the pump is stopped, and start then
        * resumes the basal rate:  the clinician's decision, as in UC5 (decided 2026-12-29).
        * Boss_Thread sends begin_infusion on the start button, and it reaches Rate_Controller
        * (PowerOn.start_button_acts, 2026-12-29). */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.resume_infusion; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::FlowRate = prescription.basal_flow_rate;
        attribute :>> tolerance : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("StopButton.stop_then",
          "StopButton.suspended_only_flushes",
          "NetworkKVO.resume_ready",
          "NetworkKVO.resume_sends_basal",
          "NetworkKVO.alarms_heard",
          "NetworkKVO.alarm_kvo_only_stops",
          "NetworkKVO.only_way_back",
          "PowerOn.start_button_acts",
          "BT.BT_correct",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC7",
          "PO/BT_0.po Boss_Thread.i::UC5",
          "PO/PCA_0.po Rate_Controller.i::sap",
          "PO/PCA_0.po Rate_Controller.i::resume_network_kvo",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely",
          "PO/PCA_0.po Rate_Controller.i::alarm_kvo_WaitForStart");
    }

    verification <'V5.5.0(23)'> verify_display_infusion_rate : PCA_VCP[1] :> pump_cases {
      doc /* Infuse at each of the pump's rates.  actualValue:  the rate displayed. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.display_infusion_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate;
      constraint :>> criterion : EqualCriterion {
        attribute :>> expected : iPCA_Types::FlowRate = commandedFlow;
      }
    }


    // 5.6 Logging
    verification <'V5.6.0(1)'> verify_event_log : PCA_VCP[1] :> pump_cases {
      doc /* Use the pump, then read its event log.  Expected:  every action and every sensed event
        * is there.
        * Proved:  Event_Logger_Thread's log has the last events it was sent, in order, at most
        * Event_Log_Size of them, and is what it puts out.
        * Gap:  its one source, Boss_Thread, sends a record of each step of the infusion and each
        * failure it handles, but nothing else does, so boluses, alarms, warnings and rate changes
        * are not logged. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.event_log; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "EL.EL_correct";
      attribute :>> po = ("PO/EL_0.po Event_Logger_Thread.i::elt1",
          "PO/EL_0.po Event_Logger_Thread.i::append",
          "PO/EL_0.po Event_Logger_Thread.i::overwrite",
          "PO/EL_0.po Event_Logger_Thread.i::elt2",
          "PO/SYS_0.po Operation_Process.i::le_value");
    }

    verification <'V5.6.0(2)'> verify_fault_log : PCA_VCP[1] :> pump_cases {
      doc /* Raise each fault, then read the fault log.  Expected:  each fault and its alarm or
        * alert are there.
        * Proved:  each transition of Alarm_Thread that issues an alarm or warning makes a fault
        * record with it.
        * By inspection:  it then sends the record, with the time, to the fault log;  the error
        * detector sends its own there.
        * Limits:  the log itself has no behavior in the design;  a fault reported repeatedly is
        * recorded once, until the alarms are reset or the stop button is pressed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.fault_log; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::md",
          "PO/AT_0.po Alarm_Thread.i::bw",
          "PO/AT_0.po Alarm_Thread.i::hlv",
          "PO/AT_0.po Alarm_Thread.i::dnl",
          "PO/AT_0.po Alarm_Thread.i::sec",
          "PO/AT_0.po Alarm_Thread.i::er",
          "PO/AT_0.po Alarm_Thread.i::lr",
          "PO/AT_0.po Alarm_Thread.i::pf",
          "PO/AT_0.po Alarm_Thread.i::ph",
          "PO/AT_0.po Alarm_Thread.i::d",
          "PO/AT_0.po Alarm_Thread.i::btlo",
          "PO/AT_0.po Alarm_Thread.i::voo",
          "PO/AT_0.po Alarm_Thread.i::psf",
          "PO/AT_0.po Alarm_Thread.i::bbu",
          "PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/AT_0.po Alarm_Thread.i::bub",
          "PO/AT_0.po Alarm_Thread.i::door",
          "PO/AT_0.po Alarm_Thread.i::ass",
          "PO/AT_0.po Alarm_Thread.i::lp",
          "PO/AT_0.po Alarm_Thread.i::baso",
          "PO/AT_0.po Alarm_Thread.i::bolo",
          "PO/AT_0.po Alarm_Thread.i::sbo",
          "PO/AT_0.po Alarm_Thread.i::basu",
          "PO/AT_0.po Alarm_Thread.i::bolu",
          "PO/AT_0.po Alarm_Thread.i::sbu");
    }

    verification <'V5.6.0(3)'> verify_time_stamp : PCA_VCP[1] :> pump_cases {
      doc /* Read the event and fault logs.  Expected:  every entry has the time it occurred. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.time_stamp; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.6.0(4)'> verify_prescription_retention : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump off and unplug it.  actualValue:  how long it retains the
        * prescription. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.prescription_retention; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 96 [SI::h];
      }
    }

    verification <'V5.6.0(5)'> verify_log_retention : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump off and unplug it.  actualValue:  how long it retains both logs. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.log_retention; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 1000 [SI::h];
      }
    }

    verification <'V5.6.0(6)'> verify_event_log_size : PCA_VCP[1] :> pump_cases {
      doc /* Log typical events, 50 a day.  actualValue:  the time covered by the log when it first
        * overwrites its oldest record.  The design keeps Event_Log_Size records, 1500 (decided
        * 2026-12-29), which is 30 days of 50.
        * Proved:  Event_Logger_Thread overwrites a record only when its log holds Event_Log_Size,
        * and then the oldest;  the log never holds more. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.event_log_size; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 30 [SI::d];
      }
      attribute :>> proof = "EL.EL_correct";
      attribute :>> po = ("PO/EL_0.po Event_Logger_Thread.i::append",
          "PO/EL_0.po Event_Logger_Thread.i::overwrite");
    }

    verification <'V5.6.0(7)'> verify_fault_log_size : PCA_VCP[1] :> pump_cases {
      doc /* Log faults.  actualValue:  how many are held when the oldest is first overwritten. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.fault_log_size; }
      attribute :>> actualValue : Natural;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : Natural = 1000;
      }
    }

    verification <'V5.6.0(7)-design'> verify_fault_log_size_design : PCA_VCP[1] :> pump_cases {
      doc /* The design's fault log holds enough records:  1000 (FaultLog's records are 0..1000
        * too), so this case passes. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.fault_log_size; }
      attribute :>> actualValue : Natural = props.Fault_Log_Size;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : Natural = 1000;
      }
    }

    verification <'V5.6.0(8)'> verify_real_time_clock : PCA_VCP[1] :> pump_cases {
      doc /* Compare time stamps with a reference clock's.  actualValue:  the greatest error, either
        * way. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.real_time_clock; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : ISQBase::DurationValue = 0.010 [SI::s];
      }
    }


    // 5.7 Network Interface
    verification <'V5.7.0(1)'> verify_network_operating_status : PCA_VCP[1] :> pump_cases {
      doc /* Watch the network as the pump's status and rate change.  Expected:  each is
        * transmitted. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.network_operating_status; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.7.0(2)'> verify_network_alarms : PCA_VCP[1] :> pump_cases {
      doc /* Watch the network while raising events, alarms and warnings.  Expected:  each is
        * transmitted. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.network_alarms; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.7.0(3)'> verify_network_bolus_duration : PCA_VCP[1] :> pump_cases {
      doc /* Set a clinician's bolus's duration at a clinician console.  Expected:  the bolus lasts
        * that long.
        * The network's duration goes to the same port of Rate_Controller as the control panel's.
        * Proved:  the bolus lasts the duration last chosen before it, if within its limits
        * (R4.3.0(5), (6)), as for R4.3.0(1).  A duration that comes while the pump infuses at any
        * but the basal rate, or is stopped, is not heard:  that of a clinician's bolus must not be
        * changed during the bolus (decided 2027-01-02), and is not.  Not proved:  that the duration set at
        * the console is the one that arrives (the port has no assertion to carry it). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.network_bolus_duration; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PCA.PCA_correct",
          "VolumeDelivered.duration_fixed",
          "VolumeDelivered.lasts_its_duration",
          "VolumeDelivered.a_bolus");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::choose_duration",
          "PO/PCA_0.po Rate_Controller.i::square_bolus",
          "PO/PCA_0.po Rate_Controller.i::square_delivered");
    }

    verification <'V5.7.0(4)'> verify_network_KVO_rate : PCA_VCP[1] :> pump_cases {
      doc /* Command KVO through the network interface during infusion.  actualValue:  the flow at
        * the drug outlet.  1.5 ml/hr is the KVO rate, 1, and its tolerance, 0.5
        * (R4.1.0(5)).
        * Proved:  from each state in which the pump infuses, Rate_Controller commands the KVO
        * rate when network_KVO_rate arrives, to which the network's command is connected. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.network_KVO_rate; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : RangeCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 1.0 [SI::mL/SI::h];
        attribute :>> upperBound : iPCA_Types::FlowRate = 1.5 [SI::mL/SI::h];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "NetworkKVO.network_kvo_then",
          "InfusionRate.rate_reaches_patient");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::network_kvo_PumpBasalRate",
          "PO/PCA_0.po Rate_Controller.i::network_kvo_PumpPatientButtonVTBI",
          "PO/PCA_0.po Rate_Controller.i::network_kvo_PumpCCBRate",
          "PO/PCA_0.po Rate_Controller.i::network_kvo_ButtonDuringSquare");
    }

    verification <'V5.7.0(6)'> verify_stand_alone : PCA_VCP[1] :> pump_cases {
      doc /* Repeat the infusion cases with no network, and lose the network during one.  Expected:
        * they pass as before. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.stand_alone; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.7.0(7)'> verify_network_inactivate_alarms : PCA_VCP[1] :> pump_cases {
      doc /* Inactivate the alarms through the network interface.  Expected:  they are
        * inactivated. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.network_inactivate_alarms; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 5.8 Drug Reservoir
    verification <'V5.8.0(1)'> verify_drug_reservoir : PCA_VCP[1] :> pump_cases {
      doc /* Load a drug container.  Expected:  the reservoir holds it. */
      @VerificationMethod { kind = VerificationMethodKind::demo; }
      objective { verify reqs.drug_reservoir; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.8.0(2)'> verify_reservoir_contents : PCA_VCP[1] :> pump_cases {
      doc /* Infuse from a full reservoir.  Expected:  the pump measures its contents throughout.
        * Proved:  from the vial's loading, Reservoir_Volume_Tracker keeps what the drug's label
        * says it holds, less the flow the upstream monitor measures every 5 ms since, priming's
        * too. Limits:  calculated, not measured;  the label is taken to be right. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.reservoir_contents; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "RVT.RVT_correct";
      attribute :>> po = ("PO/RVT_0.po Reservoir_Volume_Tracker.i::load",
          "PO/RVT_0.po Reservoir_Volume_Tracker.i::take",
          "PO/RVT_0.po Reservoir_Volume_Tracker.i::take_low",
          "PO/SYS_0.po PCA_Function.i::o_sa_7_value");
    }

    verification <'V5.8.0(3)'> verify_reservoir_tolerance : PCA_VCP[1] :> pump_cases {
      doc /* Compare the pump's measured volume with the reservoir's, from full to empty.
        * actualValue:  the volume the pump measures.  With nearly 30 ml used, it is within 0.4 ml:
        *  the low-reservoir warning, due at 1 ml measured, comes with 0.6 to 1.4 ml left, and the
        * empty-reservoir alarm, due at 0.5 ml, with 0.1 to 0.9.
        * Limits:  no theorem gives the error.  By calculation, it is up to 1 % of the drug used,
        * from the flow sensors' tolerance (R5.1.0(1)), and under 0.001 ml for each bolus at 600
        * ml/hr, from sampling the flow every 5 ms:  within the requirement for 100 boluses, if the
        * vial holds what its label says. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.reservoir_tolerance; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : iPCA_Types::DrugVolume = referenceVolume;
        attribute :>> tolerance : iPCA_Types::DrugVolume = 0.1 [SI::mL] + referenceDrugUsed * 0.01;
      }
    }

    verification <'V5.8.0(4)'> verify_drug_label : PCA_VCP[1] :> pump_cases {
      doc /* Inspect filled prescriptions.  Expected:  each label has every item the requirement
        * lists. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.drug_label; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.8.0(5)'> verify_enter_prescription : PCA_VCP[1] :> pump_cases {
      doc /* Load the reservoir without scanning the label.  Expected:  the pump does not infuse. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.enter_prescription; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.8.0(6)'> verify_prescription_confirmation : PCA_VCP[1] :> pump_cases {
      doc /* Follow the loading procedure.  Expected:  the clinician must confirm that the
        * prescription is the patient's. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.prescription_confirmation; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.8.0(8)'> verify_drug_in_library : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions whose drug code is, and is not, in the drug library.  Expected:
        * only the first is accepted.
        * Proved:  a prescription is approved only if its drug code, name and concentration match
        * those of the drug library's record. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.drug_in_library; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PC.PC_correct",
          "DL.DL_correct");
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::getrx",
          "PO/PC_0.po Prescription_Checker.i::getdr",
          "PO/PC_0.po Prescription_Checker.i::check",
          "PO/PC_0.po Prescription_Checker.i::badrx",
          "PO/PC_0.po Prescription_Checker.i::dnil",
          "PO/DL_0.po Drug_Library_Thread.i::dlt3",
          "PO/SYS_0.po Operation_Process.i::gdr_value",
          "PO/SYS_0.po Operation_Process.i::tdr",
          "PO/SYS_0.po Operation_Process.i::ndf_2");
    }

    verification <'V5.8.0(9)'> verify_low_reservoir_warning : PCA_VCP[1] :> pump_cases {
      doc /* Infuse until the reservoir is nearly empty.  actualValue:  the volume the reservoir
        * measures;  alarmed:  the low-reservoir warning is issued.
        * Proved:  when drug flows and Reservoir_Volume_Tracker calculates that less than 1 ml is
        * left, it tells Alarm_Thread, which issues the warning, and asks for the KVO rate.
        * Limits:  how far the volume calculated is from the reservoir's (V5.8.0(3)). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.low_reservoir_warning; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : AlarmBelowCriterion {
        attribute :>> threshold : iPCA_Types::DrugVolume = 1.0 [SI::mL];
      }
      attribute :>> proof = ("RVT.RVT_correct",
          "ReservoirVolume.told_in_time",
          "ReservoirVolume.low_reaches",
          "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/RVT_0.po Reservoir_Volume_Tracker.i::is_low",
          "PO/SYS_0.po PCA_Function.i::o_s_38",
          "PO/AT_0.po Alarm_Thread.i::lr");
    }

    verification <'V5.8.0(10)'> verify_empty_reservoir_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Infuse until the reservoir is empty.  actualValue:  the volume the reservoir measures;
        * alarmed:  the empty-reservoir alarm is issued and the pump stops.
        * Proved:  when drug flows and Reservoir_Volume_Tracker calculates that less than 0.5 ml is
        * left, it tells Alarm_Thread, which issues the alarm and stops the pump, and Boss_Thread,
        * which ends the infusion.
        * Limits:  how far the volume calculated is from the reservoir's (V5.8.0(3)). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.empty_reservoir_alarm; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : AlarmBelowCriterion {
        attribute :>> threshold : iPCA_Types::DrugVolume = 0.5 [SI::mL];
      }
      attribute :>> proof = ("RVT.RVT_correct",
          "ReservoirVolume.told_in_time",
          "ReservoirVolume.empty_reaches",
          "AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/RVT_0.po Reservoir_Volume_Tracker.i::is_empty",
          "PO/RVT_0.po Reservoir_Volume_Tracker.i::low_is_empty",
          "PO/SYS_0.po PCA_Function.i::o_s_40",
          "PO/AT_0.po Alarm_Thread.i::er");
    }


    // 5.9 Drug Library
    verification <'V5.9.0(1)'> verify_drug_library : PCA_VCP[1] :> pump_cases {
      doc /* Load a drug library through the pump's communication port.  Expected:  the pump then
        * uses it.
        * Proved:  once loaded, Drug_Library_Thread's library is the one loaded. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.drug_library; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "DL.DL_correct";
      attribute :>> po = ("PO/DL_0.po Drug_Library_Thread.i::dlt1",
          "PO/DL_0.po Drug_Library_Thread.i::dlt2");
    }

    verification <'V5.9.0(2)'> verify_drug_library_entry : PCA_VCP[1] :> pump_cases {
      doc /* Inspect drug library entries.  Expected:  each has every element of Table Data Elements
        * of a Drug Library Entry. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.drug_library_entry; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.9.0(3)'> verify_drug_library_checking : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions within and outside the drug library's limits.  Expected:  infusion
        * can start only with the first, or with a soft limit the clinician confirmed.
        * Proved:  prescription_okay is sent only with the prescription valid, within its hard
        * limits, and within its soft ones or approved by the clinician. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.drug_library_checking; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PC.PC_correct",
          "WholeSystem.OpenPCA_correct");
      attribute :>> po = ("PO/PC_0.po Prescription_Checker.i::check",
          "PO/PC_0.po Prescription_Checker.i::badrx",
          "PO/PC_0.po Prescription_Checker.i::okhard",
          "PO/PC_0.po Prescription_Checker.i::badhard",
          "PO/PC_0.po Prescription_Checker.i::oksoft",
          "PO/PC_0.po Prescription_Checker.i::badsoft",
          "PO/PC_0.po Prescription_Checker.i::yessoft",
          "PO/SYS_0.po Operation_Thread_Group.i::rxok",
          "PO/SYS_0.po Operation_Thread_Group.i::bi");
    }

    verification <'V5.9.0(4)'> verify_unknown_drug : PCA_VCP[1] :> pump_cases {
      doc /* Scan a prescription whose drug is not in the library.  Expected:  the user interface
        * says so, the fault log records it, and the pump remains stopped.
        * Proved:  no_drug_found is sent only when no record of the library has the drug's code,
        * and the prescription is then not approved;  told of it, Alarm_Thread issues the warning
        * and makes the fault record, which it sends to the fault log. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.unknown_drug; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("DL.DL_correct",
          "PC.PC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/DL_0.po Drug_Library_Thread.i::dlt3",
          "PO/PC_0.po Prescription_Checker.i::dnil",
          "PO/SYS_0.po Operation_Process.i::ndf_2",
          "PO/AT_0.po Alarm_Thread.i::dnl");
    }


    // 5.10 Scanner
    verification <'V5.10.0(1)'> verify_patients_wristband : PCA_VCP[1] :> pump_cases {
      doc /* Scan valid and invalid patient wristbands.  Expected:  only the valid are read and
        * authenticated. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.patients_wristband; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.10.0(2)'> verify_clinicians_badge : PCA_VCP[1] :> pump_cases {
      doc /* Scan valid and invalid clinician badges.  Expected:  only the valid are read and
        * authenticated. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.clinicians_badge; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V5.10.0(3)'> verify_drugs_package_label : PCA_VCP[1] :> pump_cases {
      doc /* Scan valid and invalid drug package labels.  Expected:  only the valid are read and
        * authenticated. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.drugs_package_label; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 6.1 Safety Architecture
    verification <'V6.1.0(1)'> verify_safety_architecture : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the architecture.  Expected:  fault detection and response (the safety
        * subsystem and the error detector) are separate from normal operation (the operation
        * subsystem). */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.safety_architecture; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 6.2 Anomaly Detection and Response
    verification <'V6.2.0(1)'> verify_complete_pump_stroke : PCA_VCP[1] :> pump_cases {
      doc /* Press the stop button in the middle of a pump stroke.  Expected:  the stroke is
        * completed, then the pump stops. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.complete_pump_stroke; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.2.0(2)'> verify_continuous_reverse_delivery : PCA_VCP[1] :> pump_cases {
      doc /* Repeat reverse_flow's case in normal use and with each single fault.  actualValue:  the
        * flow at the drug outlet, negative if into the pump. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.continuous_reverse_delivery; }
      attribute :>> actualValue : iPCA_Types::FlowRate = pump.act.drug_outlet.itm.value;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : iPCA_Types::FlowRate = 0.0 [SI::mL/SI::h];
      }
    }

    verification <'V6.2.0(3)'> verify_air_in_line_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Inject a detectable air bubble during infusion.  Expected:  the air-in-line alarm is
        * issued and the pump stops.
        * Proved:  when a bubble is reported to it, Alarm_Thread issues the alarm and stops the
        * pump.  That there is one when the monitor reports it is its contract, relied on;  that it
        * reports every bubble is not guaranteed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.air_in_line_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = "PO/AT_0.po Alarm_Thread.i::bub";
    }

    verification <'V6.2.0(4)'> verify_upstream_occlusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Occlude the tube on the reservoir's side ever more.  actualValue:  the occlusion's
        * pressure;  alarmed:  the upstream occlusion alarm is issued.
        * Proved:  when the occlusion is reported to it, Alarm_Thread issues the alarm and stops
        * the pump.  The pressure at which the monitor reports it is the hardware's, and only
        * tested. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.upstream_occlusion_alarm; }
      attribute :>> actualValue : ISQMechanics::PressureValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQMechanics::PressureValue = 1 [USCustomaryUnits::psi];
      }
      attribute :>> proof = ("AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = "PO/AT_0.po Alarm_Thread.i::uso";
    }

    verification <'V6.2.0(5)'> verify_downstream_occlusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Occlude the tube on the patient's side ever more.  actualValue:  the occlusion's
        * pressure;  alarmed:  the downstream occlusion alarm is issued.
        * Proved:  when the occlusion is reported to it, Alarm_Thread issues the alarm and stops
        * the pump.  The pressure at which the monitor reports it is the hardware's, and only
        * tested. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.downstream_occlusion_alarm; }
      attribute :>> actualValue : ISQMechanics::PressureValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQMechanics::PressureValue = 10 [USCustomaryUnits::psi];
      }
      attribute :>> proof = ("AT.AT_correct",
          "StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = "PO/AT_0.po Alarm_Thread.i::dso";
    }

    verification <'V6.2.0(6)'> verify_occlusion_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Occlude the tube in the middle of a pump stroke.  Expected:  the pump stops at once,
        * without completing the stroke.
        * Proved:  Alarm_Thread's stop reaches the pump.  No theorem bounds how soon, nor speaks
        * of strokes. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.occlusion_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::uso",
          "PO/AT_0.po Alarm_Thread.i::dso",
          "PO/SYS_0.po PCA_Function.i::ha_1");
    }

    verification <'V6.2.0(7)'> verify_empty_reservoir_completes_stroke : PCA_VCP[1] :> pump_cases {
      doc /* Empty the reservoir in the middle of a pump stroke.  Expected:  the stroke is
        * completed, then the pump stops.
        * Proved:  Alarm_Thread's stop reaches the pump.  Nothing in the design tells the pump to
        * complete this stroke but not an occluded one. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.empty_reservoir_completes_stroke; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("StopPump.alarm_thread_halts",
          "HazardsAnswered.stops_within");
      attribute :>> po = ("PO/AT_0.po Alarm_Thread.i::er",
          "PO/SYS_0.po PCA_Function.i::ha_1");
    }

    verification <'V6.2.0(8)'> verify_open_door_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Open the reservoir door during infusion.  Expected:  the open door alarm is issued.
        * Proved:  when the reservoir reports its door opened, and the pump is not off,
        * Alarm_Thread issues the alarm.
        * By inspection:  it sends no pump rate, so the rate goes on (decided 2026-12-29).
        * Limits:  that the reservoir reports every opening is not guaranteed. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.open_door_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = "PO/AT_0.po Alarm_Thread.i::door";
    }


    // 6.3 Power Supply
    verification <'V6.3.0(1)'> verify_battery_backup : PCA_VCP[1] :> pump_cases {
      doc /* Interrupt the mains during infusion with a charged battery.  actualValue:  how long
        * infusion goes on, in all, within an hour. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.battery_backup; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 10 [SI::min];
      }
    }

    verification <'V6.3.0(1)-design'> verify_battery_backup_design : PCA_VCP[1] :> pump_cases {
      doc /* The design's battery duration is enough. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.battery_backup; }
      attribute :>> actualValue : ISQBase::DurationValue = props.Battery_Power_Duration;
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 10 [SI::min];
      }
    }

    verification <'V6.3.0(2)'> verify_remaining_battery_minutes : PCA_VCP[1] :> pump_cases {
      doc /* Interrupt the mains during infusion.  Expected:  the user interface shows that the pump
        * is on battery, and the minutes left.
        * Proved:  Power_Control's Using_Battery_Power is true exactly when the battery supplies
        * current, and its remaining time is REMAINING_BATTERY_TIME, by assumption (AXIOM_RBT) the
        * time it computes. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.remaining_battery_minutes; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = "PWC.PWC_correct";
      attribute :>> po = "PO/PWC_0.po Power_Control.i::bbc1";
    }

    verification <'V6.3.0(3)'> verify_remaining_battery_accuracy : PCA_VCP[1] :> pump_cases {
      doc /* Run the pump on battery until it stops.  actualValue:  at each sample, the time it
        * estimated was left. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.remaining_battery_accuracy; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : ToleranceCriterion {
        attribute :>> nominal : ISQBase::DurationValue = referenceTime;
        attribute :>> tolerance : ISQBase::DurationValue = 0.25 * referenceTime;
      }
    }

    verification <'V6.3.0(4)'> verify_low_battery_warning : PCA_VCP[1] :> pump_cases {
      doc /* Run the pump on battery until it stops.  actualValue:  the estimated battery life left;
        * alarmed:  the low-battery warning is issued.
        * Proved:  Power_Control, each period, warns only when the battery's voltage is below
        * Low_Battery_Voltage and it is not defective, and Alarm_Thread issues the alarm.  That
        * this voltage means 3 minutes left is the case low_battery_warning_design's. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.low_battery_warning; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmBelowCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 3 [SI::min];
      }
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "HazardsAnswered.slows_within");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::btlo");
    }

    verification <'V6.3.0(4)-design'> verify_low_battery_warning_design : PCA_VCP[1] :> pump_cases {
      doc /* The battery life left at the design's Low_Battery_Voltage, taking life to be in
        * proportion to voltage as iPCA_Properties does, is at least the warning's 3 minutes. */
      @VerificationMethod { kind = VerificationMethodKind::analyze; }
      objective { verify reqs.low_battery_warning; }
      attribute :>> actualValue : ISQBase::DurationValue = props.Battery_Power_Duration *
        (props.Low_Battery_Voltage / props.Full_Battery_Voltage);
      constraint :>> criterion : MinimumCriterion {
        attribute :>> lowerBound : ISQBase::DurationValue = 3 [SI::min];
      }
    }

    verification <'V6.3.0(5)'> verify_battery_failure_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Install a failed battery.  Expected:  the battery failure alarm is issued.
        * Proved:  Power_Control reports a defective battery only when its voltage is below
        * Defective_Battery_Voltage, and Alarm_Thread issues the alarm. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.battery_failure_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::d");
    }

    verification <'V6.3.0(6)'> verify_voltage_out_of_range_warning : PCA_VCP[1] :> pump_cases {
      doc /* Vary the power supply's voltage.  actualValue:  that voltage;  alarmed:  the voltage
        * out-of-range warning is issued and the pump switches to battery.  The Requirements give
        * no range:  these are the design's.
        * Proved:  Power_Control sends voltage_oor only when the power supply's voltage is out of
        * range, and Alarm_Thread issues the warning.
        * Limits:  that the pump switches to its battery is hardware's, not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.voltage_out_of_range_warning; }
      attribute :>> actualValue : Physical_Types::Voltage;
      constraint :>> criterion : AlarmOutsideCriterion {
        attribute :>> lowerBound : Physical_Types::Voltage = props.Minimum_Power_Voltage;
        attribute :>> upperBound : Physical_Types::Voltage = props.Maximum_Power_Voltage;
      }
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::voo");
    }

    verification <'V6.3.0(7)'> verify_leakage_current : PCA_VCP[1] :> pump_cases {
      doc /* Measure the pump's leakage current;  150 microA is 0.000150 A. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.leakage_current; }
      attribute :>> actualValue : Physical_Types::Current;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : Physical_Types::Current = 0.000150 [SI::A];
      }
    }

    verification <'V6.3.0(8)'> verify_component_failure : PCA_VCP[1] :> pump_cases {
      doc /* Fail each component in turn.  Expected:  at worst the pump stops. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.component_failure; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.3.0(9)'> verify_electromagnetically_compatible : PCA_VCP[1] :> pump_cases {
      doc /* Test the pump to IEC 60601-1-2.  Expected:  it passes. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.electromagnetically_compatible; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.3.0(10)'> verify_electrostatic_discharge : PCA_VCP[1] :> pump_cases {
      doc /* Discharge static electricity to the pump during infusion.  Expected:  it goes on
        * infusing. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.electrostatic_discharge; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.3.0(11)'> verify_filter_power_interference : PCA_VCP[1] :> pump_cases {
      doc /* Put interference on the mains during infusion.  Expected:  it goes on infusing. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.filter_power_interference; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 6.4 Diagnostics and Fail-Stop
    verification <'V6.4.0(1)'> verify_power_on_self_test : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump on with each fault its self-test looks for.  Expected:  the POST alarm,
        * no infusion, a fault log record, and the reason displayed. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.power_on_self_test; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.4.0(2)'> verify_periodic_self_tests : PCA_VCP[1] :> pump_cases {
      doc /* Run the pump for a long time, introducing each fault its self-tests look for.
        * Expected: the self-test alarm, the pump stopped, a fault log record, and the reason
        * displayed. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.periodic_self_tests; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.4.0(3)'> verify_continuous_fault_detection : PCA_VCP[1] :> pump_cases {
      doc /* Introduce faults during infusion:  a thread's missed heartbeat, memory errors.
        * Expected:  each is masked or detected.
        * Proved:  the error detector's halt arrives at the pump, and Rate_Controller commands 0
        * on hw_detected_failure.  That the error detector, hardware, detects each fault is relied
        * on. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.continuous_fault_detection; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("StopPump.error_detector_halts",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/SYS_0.po PCA_Function.i::ha_2",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure");
    }

    verification <'V6.4.0(4)'> verify_single_event_upsets : PCA_VCP[1] :> pump_cases {
      doc /* Inject single-event upsets.  Expected:  each is masked, or detected and the pump
        * stops. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.single_event_upsets; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.4.0(5)'> verify_masked_faults : PCA_VCP[1] :> pump_cases {
      doc /* Introduce faults that are masked.  Expected:  each is in the fault log, and no alarm is
        * raised. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.masked_faults; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.4.0(6)'> verify_hardware_detected_faults : PCA_VCP[1] :> pump_cases {
      doc /* Introduce hardware faults that are not masked, stopping every thread among them.
        * Expected:  the pump stopped, the indicator lit, and a fault log record.
        * Proved:  the error detector's halt arrives at the pump, through no thread, and the LED is
        * lit when the error detector's event, which says that hardware has failed, arrives at it.  If
        * it is still running, Rate_Controller commands 0 too.  That the error detector, hardware,
        * detects each fault, and sends that event, is relied on.
        * By inspection:  the error detector tells the fault log itself, device to device. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.hardware_detected_faults; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("StopPump.error_detector_halts",
          "FL.FL_correct",
          "SYS.Safety_i.Safety_i_correct",
          "SYS.iPCA_Safety_i.iPCA_Safety_i_correct",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/SYS_0.po PCA_Function.i::ha_2",
          "PO/FL_0.po Failure_LED.i::led1",
          "PO/SYS_0.po Safety.i::i",
          "PO/SYS_0.po iPCA_Safety.i::i",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure");
    }

    verification <'V6.4.0(7)'> verify_hardware_fault_indicator : PCA_VCP[1] :> pump_cases {
      doc /* Introduce hardware faults that disable the control panel, and some that don't.
        * Expected: the indicator lights for each.
        * Proved:  the LED is dark at first, and lit once the error detector's event, which says that
        * hardware has failed, is heard;  and it is lit only if hardware has failed (2027-01-01:
        * before, its port took no events, and it was never lit).
        * To be measured:  how soon.  That the event is sent for each fault, and arrives, is relied
        * on. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.hardware_fault_indicator; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("FL.FL_correct",
          "SYS.Safety_i.Safety_i_correct",
          "SYS.iPCA_Safety_i.iPCA_Safety_i_correct");
      attribute :>> po = ("PO/FL_0.po Failure_LED.i::led1",
          "PO/SYS_0.po Safety.i::i",
          "PO/SYS_0.po iPCA_Safety.i::i");
    }


    // 6.5 Tamper-Resistant Door
    verification <'V6.5.0(1)'> verify_tamper_resistant_door : PCA_VCP[1] :> pump_cases {
      doc /* Try to reach the drug reservoir, and to change the prescription, during infusion
        * without the key.  Expected:  neither is possible. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.tamper_resistant_door; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.5.0(2)'> verify_door_closed_and_locked : PCA_VCP[1] :> pump_cases {
      doc /* Try to start infusion with the door open, and closed but unlocked.  Expected:  the pump
        * does not infuse. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.door_closed_and_locked; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.5.0(3)'> verify_door_key : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the hospital's key-handling procedures.  Expected:  only the attending
        * clinician has access to the key. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.door_key; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.5.0(4)'> verify_pump_case : PCA_VCP[1] :> pump_cases {
      doc /* Try to breach the case and the door.  Expected:  the case is at least as difficult. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.pump_case; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 6.6 Biocompatibility
    verification <'V6.6.0(1)'> verify_biocompatible : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the material certificates of every part that contacts fluid.  Expected:  each
        * is biocompatible. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.biocompatible; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V6.6.0(2)'> verify_cleaned_and_disinfected : PCA_VCP[1] :> pump_cases {
      doc /* Clean and disinfect a used pump by its instructions.  Expected:  it is clean,
        * disinfected and undamaged. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.cleaned_and_disinfected; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 6.7 Mechanical
    verification <'V6.7.0(1)'> verify_minimize_drug_leakage : PCA_VCP[1] :> pump_cases {
      doc /* Infuse a full reservoir into a container.  actualValue:  the volume that leaks. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.minimize_drug_leakage; }
      attribute :>> actualValue : iPCA_Types::DrugVolume;
      constraint :>> criterion : MaximumCriterion {
        attribute :>> upperBound : iPCA_Types::DrugVolume {
          doc /* the Requirements give none:  to be chosen */ }
      }
    }


    // 7.1 Authentication
    verification <'V7.1.0(1)'> verify_clinician_authentication : PCA_VCP[1] :> pump_cases {
      doc /* Try to operate the pump as an authorized clinician, as an unauthorized one and with no
        * badge.  Expected:  only the first can. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.clinician_authentication; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.1.0(2)'> verify_patient_authentication : PCA_VCP[1] :> pump_cases {
      doc /* Scan wristbands of an admitted patient and of others.  Expected:  only the first is
        * accepted. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.patient_authentication; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.1.0(3)'> verify_prescription_authentication : PCA_VCP[1] :> pump_cases {
      doc /* Scan prescriptions valid for the patient, for another patient, and forged.  Expected:
        * only the first is accepted. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.prescription_authentication; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.1.0(4)'> verify_drug_library_authentication : PCA_VCP[1] :> pump_cases {
      doc /* Load authentic and altered drug libraries.  Expected:  only the authentic is
        * accepted. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.drug_library_authentication; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 7.2 Confidentiality
    verification <'V7.2.0(1)'> verify_confidentiality : PCA_VCP[1] :> pump_cases {
      doc /* Try to read patient information from the pump, its network traffic and its storage
        * without authorization.  Expected:  none can be read. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.confidentiality; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // 7.3 Provisioning
    verification <'V7.3.0(1)'> verify_provisioning_jack : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the pump, and try to provision keys other than through the jack.  Expected:
        * the jack is distinct from those of normal operation, and nothing else works. */
      @VerificationMethod {
        kind = (VerificationMethodKind::inspect, VerificationMethodKind::test);
      }
      objective { verify reqs.provisioning_jack; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.3.0(2)'> verify_protected_jack : PCA_VCP[1] :> pump_cases {
      doc /* Inspect the pump.  Expected:  only authorized technical personnel can reach the
        * jack. */
      @VerificationMethod { kind = VerificationMethodKind::inspect; }
      objective { verify reqs.protected_jack; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.3.0(3)'> verify_provisioning_channel_disjointness : PCA_VCP[1] :> pump_cases {
      doc /* Try to provision and re-provision keys through the network.  Expected:  neither is
        * possible. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.provisioning_channel_disjointness; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }

    verification <'V7.3.0(4)'> verify_provisioning_unitarily : PCA_VCP[1] :> pump_cases {
      doc /* Provision keys, and interrupt it.  Expected:  they are transferred in a single block,
        * all or none. */
      @VerificationMethod { kind = VerificationMethodKind::test; }
      objective { verify reqs.provisioning_unitarily; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
    }


    // Added requirements, not numbered in the Requirements
    verification <'VA(1)'> verify_prime_pump : PCA_VCP[1] :> pump_cases {
      doc /* Prime the pump, pressing the stop button within 6 seconds.  Expected:  drug flows from
        * the start button until the stop button, and no air is left in the tube and needle.
        * Proved:  on begin_priming, Rate_Controller commands the priming rate, and on end_priming,
        * 0.  Boss_Thread sends them on the buttons, and they arrive (2026-12-29). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.prime_pump; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PowerOn.begin_priming_reaches",
          "PowerOn.end_priming_reaches",
          "BT.BT_correct",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC1_12",
          "PO/BT_0.po Boss_Thread.i::UC1_13",
          "PO/PCA_0.po Rate_Controller.i::rxpri",
          "PO/PCA_0.po Rate_Controller.i::prd_end_priming");
    }

    verification <'VA(2)'> verify_priming_failure_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Prime the pump, pressing the stop button after ever longer times, or never.
        * actualValue: the time from the start of priming to the stop button;  alarmed:  the pump
        * stops, the priming failure alarm is issued and recorded, and the start button does not
        * infuse.
        * Proved:  6 seconds after begin_priming, without end_priming, Rate_Controller commands
        * 0;  on priming_failure Alarm_Thread issues its warning and makes the fault record, which
        * it sends to the fault log. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.priming_failure_alarm; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 6 [SI::s];
      }
      attribute :>> proof = ("PCA.PCA_correct",
          "PrimeTimeout.takes_prd_timeout",
          "BT.BT_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PCA_0.po Rate_Controller.i::prd_timeout",
          "PO/BT_0.po Boss_Thread.i::EC6",
          "PO/SYS_0.po PCA_Function.i::o_s_3",
          "PO/AT_0.po Alarm_Thread.i::pf");
    }

    verification <'VA(3)'> verify_flush_pump : PCA_VCP[1] :> pump_cases {
      doc /* Stop infusion, remove the needle and tube, replace the drug with flushing liquid, and
        * press the flush button.  Expected:  the liquid flows until the stop button is pressed.
        * Proved:  once the pump is stopped, when Boss_Thread's begin_flushing, on the flush button,
        * arrives, Rate_Controller may take a transition that commands the prime rate;  while
        * flushing, on end_flushing, sent on the stop button, or an alarm that stops the pump, one
        * that commands 0;  and once it has flushed, it never infuses again, whatever button is
        * pressed, until it is turned off.  Boss_Thread conforms to UC1 (BossConformance), whose
        * flushing its states UC8_2_display_replace_vial and UC8_5_flushing carry out.
        * Boss_Thread sends them on the buttons, and they reach Rate_Controller, which acts on them
        * if listening and nothing else comes with them (PowerOn.flush_button_acts, 2026-12-29).
        * Limits:  nothing checks that the reservoir holds flushing liquid, not drug.  At the prime
        * rate, Max_Drug_Per_Hour_Watcher counts the flushing liquid as drug, so a maximum dose
        * warning may sound;  the flushing goes on.  After a failure before the prescription is
        * approved, the pump does not flush, though the control panel says it does. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.flush_pump; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("Flushing.flush_ready",
          "Flushing.flush_commands_prime_rate",
          "Flushing.flush_ends",
          "Flushing.flush_end_commands_zero",
          "Flushing.never_infuses_after",
          "PowerOn.flush_button_acts",
          "BT.BT_correct",
          "PCA.PCA_correct");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC8_4",
          "PO/BT_0.po Boss_Thread.i::UC8_5",
          "PO/PCA_0.po Rate_Controller.i::flush_WaitForStart",
          "PO/PCA_0.po Rate_Controller.i::flush_PumpingSuspended",
          "PO/PCA_0.po Rate_Controller.i::end_flush",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure",
          "PO/PCA_0.po Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely");
    }

    verification <'VA(4)-initialization'> verify_inactivity_timeout_initialization : PCA_VCP[1]
        :> pump_cases {
      doc /* Pause for ever longer times between the clinician's authentication and the start of
        * infusion, at each step that waits for the clinician:  scanning the wristband, scanning the
        * label, answering a soft limit, inserting the vial, priming, and starting.  actualValue:
        * the pause;  alarmed:  the long pause warning is issued, "inactivity timeout" is displayed
        * for 3 seconds, the clinician must be authenticated again, and the step is then asked for
        * again. Press start, close the door and scan a label meanwhile:  none has an effect.
        * Proved:  Boss_Thread sends long_pause 3 minutes after it asked for the step, to
        * Alarm_Thread, which issues the warning, and to Clinician_Reauthenticator;  from then only
        * authentication_pass gets it going again, whatever else it hears, and infusion still comes
        * only by every step of UC1.
        * By inspection:  Clinician_Reauthenticator displays "inactivity timeout" for 3 seconds,
        * and has the badge scanned and authenticated until it passes.
        * Limits:  the control panel's thread has no behavior, so that it displays what it is told
        * is not modeled. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.inactivity_timeout; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 3 [SI::min];
      }
      attribute :>> proof = ("Inactivity.pause_reaches",
          "Inactivity.out_only_by_pass",
          "Inactivity.locked_does_not_infuse",
          "PowerOn.only_way",
          "BT.BT_correct",
          "CRA.CRA_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::EC24_wristband_pause",
          "PO/BT_0.po Boss_Thread.i::EC24_label_pause",
          "PO/BT_0.po Boss_Thread.i::EC24_check_pause",
          "PO/BT_0.po Boss_Thread.i::EC24_vial_pause",
          "PO/BT_0.po Boss_Thread.i::EC24_prime_pause",
          "PO/BT_0.po Boss_Thread.i::EC24_needle_pause",
          "PO/SYS_0.po PCA_Function.i::o_s_36",
          "PO/SYS_0.po Operation_Thread_Group.i::relp",
          "PO/AT_0.po Alarm_Thread.i::lp");
    }

    verification <'VA(4)-bolus'> verify_inactivity_timeout_bolus : PCA_VCP[1] :> pump_cases {
      doc /* Pause for ever longer times between the clinician's authentication for a bolus and its
        * start.  actualValue:  the pause;  alarmed:  the long pause warning is issued,
        * "inactivity timeout" is displayed for 3 seconds, and the clinician must be authenticated
        * again.
        * Proved:  Clinician_Bolus_Authorizer sends long_pause only 3 minutes after the clinician
        * was authenticated for a bolus, the start button not having been pressed;  Alarm_Thread
        * then issues the warning and asks for the KVO rate (decided 2026-12-29).
        * By inspection:  the authorizer then displays "inactivity timeout" for 3 seconds and
        * drops the request, so that the clinician must be authenticated again. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.inactivity_timeout; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 3 [SI::min];
      }
      attribute :>> proof = ("CBA.CBA_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/CBA_0.po Clinician_Bolus_Authorizer.i::stall",
          "PO/SYS_0.po PCA_Function.i::o_s_34",
          "PO/AT_0.po Alarm_Thread.i::lp");
    }

    verification <'VA(5)'> verify_power_supply_failure_alarm : PCA_VCP[1] :> pump_cases {
      doc /* Fail the power supply.  Expected:  the power supply failure alarm is issued.
        * Proved:  Power_Control sends supply_failure only when the supply's voltage is below
        * Power_Failure_Voltage (1 V, a design choice), and Alarm_Thread issues the alarm. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.power_supply_failure_alarm; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::psf");
    }

    verification <'VA(6)'> verify_battery_backup_warning : PCA_VCP[1] :> pump_cases {
      doc /* Interrupt the mains during infusion.  Expected:  the battery-backup warning is issued,
        * and the infusion rate does not change.
        * Proved:  Power_Control sends battery_backup only when the battery supplies current, and
        * Alarm_Thread issues the warning.
        * By inspection:  it sends no pump rate, so the rate goes on. */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.battery_backup_warning; }
      attribute :>> actualValue : Boolean;
      constraint :>> criterion : ObservedCriterion;
      attribute :>> proof = ("PWC.PWC_correct",
          "AT.AT_correct",
          "HazardsAnswered.every_hazard_answered");
      attribute :>> po = ("PO/PWC_0.po Power_Control.i::bbc1",
          "PO/AT_0.po Alarm_Thread.i::bbu");
    }

    verification <'VA(7)'> verify_badge_scan_timeout : PCA_VCP[1] :> pump_cases {
      doc /* Turn the pump on and scan no badge, then the same with the scanner disconnected.
        * actualValue:  how long none is scanned;  alarmed:  the control panel asks to scan the
        * badge or check the scanner.
        * By inspection:  Boss_Thread displays that 1 minute after it asked for the scan, and asks
        * the scanner again;  so does Clinician_Reauthenticator (EC24). */
      @VerificationMethod {
        kind = (VerificationMethodKind::analyze, VerificationMethodKind::test);
      }
      objective { verify reqs.badge_scan_timeout; }
      attribute :>> actualValue : ISQBase::DurationValue;
      constraint :>> criterion : AlarmAboveCriterion {
        attribute :>> threshold : ISQBase::DurationValue = 1 [SI::min];
      }
      attribute :>> proof = ("BT.BT_correct",
          "CRA.CRA_correct");
      attribute :>> po = ("PO/BT_0.po Boss_Thread.i::UC1_3_rescan",
          "PO/CRA_0.po Clinician_Reauthenticator.i::check_scanner");
    }
  }
}
