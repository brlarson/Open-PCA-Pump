//PCARequirements.sysml
//the Open PCA Pump's requirements, from the Open PCA Pump Requirements
//(artifact-requirements:  OpenPCArequirements.tex, tex/overview.tex, function.tex, interfaces.tex,
//safety.tex, security.tex, nonfunctional.tex and architecture.tex)
package PCARequirements {
  doc
  /*
   * The requirements of the Open PCA Pump (Requirements Part II, Requirements, and the
   * environmental constraints of 2.5), each a requirement usage of PCA_Requirement, whose subject
   * is the PCA pump system.  They are in a requirement def, Open_PCA_Pump_Requirements, not
   * directly in the package (2026-12-30), so that they are all about one pump, its subject, and are
   * met together.
   * Another element refers to them through a reference to the requirements of its own pump,
   * reqs : Open_PCA_Pump_Requirements, by a feature chain (verify reqs.basal_flow_rate).
   *
   * A requirement's short name is its number as the Requirements number it
   * (R<section>.<subsection>.<subsubsection>(<paragraph>), as the built document's index has it),
   * its name the Requirements' name for it, its doc the Requirements' text, verbatim, with the
   * tables it refers to written out.  Where the Requirements cite use or exception cases, a comment
   * says so.  As the Requirements have them:
   *   - R4.2.0(1), R4.3.0(1), R5.4.3(5), R5.4.4(1) and R5.4.4(2) are numbered but not named:  named
   *     here (patient_bolus_VTBI, square_bolus, paused_alarms_reactivate, alarms_in_order,
   *     network_loss_reactivates_alarms);  R5.5.0(8) and R5.8.0(7) are "(removed)", and left out;
   *     R5.7.0(5), resuming infusion over the network, the Requirements have, but was removed here
   *     (2026-12-28):  infusion is resumed only at the pump, by the start button (R5.5.0(22));
   *     R4.1.0(5), minimum KVO flow rate, is given a tolerance here (2026-12-29), basal infusion's;
   *     and R5.8.0(3), reservoir tolerance, is 0.1 ml plus 1 percent of the drug used, not 1 ml
   *     (2026-12-29, 2026-12-30);
   *     R6.4.0(6) and (7), hardware-detected faults and their indicator, are reworded (2026-12-30);
   *     R5.1.0(1), measure drug flow, has a tolerance of 1 percent of the flow, not 0.1 ml/hr
   *     (2026-12-30);
   *   - two requirements are named max dose warning (R4.2.0(5), R4.3.0(7)), and two empty-reservoir
   *     alarm (R5.8.0(10), R6.2.0(7)):  named here for the bolus and for what each says.
   *
   * Decomposition.  A requirement met by several lower-level requirements requires them
   * (require r;  a reference to a requirement usage beside it in the def), so one
   * requirement may be required by several.  g0_safe_pain_relief is the root;  it requires the
   * other system goals (Requirements 2.8), each framing its PCAStakeholder concern (G1 .. G8), and
   * every requirement here is reached from it.  The goals require the requirements that meet
   * them, read from the use cases and exception cases each requirement comes from (whose goals
   * the Requirements list).  Below the goals, the decomposition is the Requirements' own:
   *   - where a requirement says so:  issue alarms and warnings is met by each alarm and warning
   *     (Table PCA Pump Alarm Priority and Alarm Pump Rate lists them), show alarm and sound alarm
   *     by Alarm Visual's and Alarm Audible's requirements ("as described in Section"), alarm pump
   *     rate by each "Any alarm stops ... as defined in Table";  patient_bolus_VTBI's "(Subject to
   *     safety constraints.)" by the rest of 4.2;  drug library checking by the drug library, its
   *     entries and its hard and soft limits;
   *   - where a requirement needs another's measure:  each over- or under-infusion alarm requires
   *     measure drug flow, each occlusion and air-in-line alarm its detection, the reservoir's
   *     warnings its contents, each authentication its scan;
   *   - where unnumbered prose states what its section's requirements meet, the prose is a
   *     requirement here, without a number:  4 PCA Pump Function, 5.4.3's alarm inactivation, 5.5's
   *     "The Control Panel confirms operation after power-on self-test of", 6.3 Power Supply, 6.4
   *     Diagnostics and Fail-Stop, 7 Security, and 8 Labeling's two paragraphs (labeling, and the
   *     electrical requirements "upheld by the design").
   *
   * Use cases.  Each requirement refers to the use case steps (PCAUseCase) it bears on, by the SFS
   * library's Assert metadata:
   *   - @Satisfies:  the steps that carry out what the requirement demands (clinician
   *     authentication:  UC1.4, UC3.2, EC14.1);
   *   - @Upholds:  the steps the requirement constrains, which must keep it true while they run
   *     (minimum KVO flow rate:  UC1.15, infusion).
   * The steps are actions of the use case and exception case defs, nested ones (EC7's
   * ec7_1::ec7_1a, its item (a)) and included use cases (UC1::ec18:  EC18 has no steps).  Where a
   * requirement's subrequirements carry its steps (show alarm's, sound alarm's), they are not
   * repeated on them.
   * Requirements of the pump's environment, labeling and electrical design bear on no step.
   *
   * Architecture.  Requirement_Allocation allocates each requirement to the components of
   * 'PCA_Pump_System.i' the Requirements allocate it to (9 Functional Architecture, Allocated
   * Requirements, by the requirement's name:  their numbers for prescription confirmation, hard
   * limit and soft limit, R5.5.0(8), R5.9.0(5) and R5.9.0(6), are stale), then those they leave
   * out.  The control panel is the GUI subsystem (gui_subsystem);  the network bus adaptor the
   * communication subsystem's NIC;  the security thread the security process's controller.
   * Labeling's requirements are allocated to labeling, not to the architecture, so nothing here.
   *
   * What reading the Requirements against the use cases found (only the citations
   * are corrected here, in each requirement's steps and the comment above them):
   *   - R4.1.0(3) cites UC1.12 (priming):  it bears on UC1.14-15, basal infusion;  R5.8.0(9) and
   *     (10) cite EC2 and EC3:  they are EC20 and EC21;  R6.2.0(8) cites EC23b:  it is EC22b;
   *     (R5.4.1(3)'s EC22 is right, its item a);  this model had left that item out);
   *   - over- and under-infusion timing:  R5.4.0(4) and (5) said 1 minute for a patient-requested
   *     bolus, EC7 and EC8 10 seconds;  R5.4.0(6) and (7) 5 minutes for a clinician-requested
   *     bolus, EC7 and EC8 1 minute.  Decided (2026-12-29):  EC7's and EC8's, 10 seconds and 1
   *     minute, which these four now say;  and free flow, which the Requirements don't define, is a
   *     flow over twice the setting (iPCA_Properties::Free_Flow_Factor);
   *   - hard limit (R5.5.0(10)) rejects the prescription;  EC3.3 uses the drug library's typical
   *     value;  so does EC2.4 when the clinician rejects a soft limit;  the use case maps fail
   *     initialization in both;
   *   - a clinician's bolus whose duration is outside its limits (R4.3.0(5), (6)):  nothing says
   *     what the pump does.  Decided (2026-12-29):  it is refused, basal infusion goes on, and the
   *     control panel says so;
   *   - nor what it does with a duration chosen during a clinician's bolus (R4.3.0(1), R5.7.0(3)).
   *     Decided (2027-01-02):  the duration must not be changed during the bolus, and the clinician
   *     is not told;
   *   - alert-stop-start sequence (R5.5.0(18), EC23) stops infusion;  the alarm table's pump rate
   *     for it was KVO, and is off here (2026-12-29);  low-reservoir warning's is KVO, EC20.3's was
   *     basal.  Decided (2026-12-29):  KVO, which EC20 now says;  EC7 requires infusion halted,
   *     EC7.3 and the table KVO;
   *   - hardware-detected faults (R6.4.0(6)) raised a fault alarm.  Decided (2026-12-30):  none, as
   *     threads, which issue alarms, cannot be assumed to be operating;  hardware alone stops the
   *     pump, lights the indicator and logs the fault.  So the alarms for RAM, ROM, CPU and thread
   *     monitor failures are removed from the alarm table and EC5;
   *   - the open door alarm (R6.2.0(8), EC22b) is not in the alarm table.  Decided (2026-12-29):
   *     the infusion goes on at its rate, and the table has a row for it;
   *   - the alarm table's power supply failure alarm, battery-backup warning and long pause
   *     warning have no requirement;  nor do EC6 (Pump Priming Failure) and EC24 (Inactivity
   *     Timeout), nor priming and flushing (UC8, UC9) beyond the buttons and pumping drug.
   *     Written here (2026-12-29), RA(1) .. RA(6), and RA(7) since
   *     (2026-12-30), A for added:  no number of the Requirements'.
   */
  private import iPCA_Medical_Device::PCA_Pump_System;
  private import Assert::Satisfies;
  private import Assert::Upholds;
  private alias UC1 for PCAUseCase::Normal_Operation;
  private alias UC2 for PCAUseCase::Patient_Requested_Bolus;
  private alias UC3 for PCAUseCase::Clinician_Requested_Bolus;
  private alias UC4 for PCAUseCase::Externally_Detected_Hazard;
  private alias UC5 for PCAUseCase::Resume_After_Externally_Detected_Hazard;
  private alias UC6 for PCAUseCase::Audible_Alarm_Inactivation;
  private alias UC7 for PCAUseCase::Resume_Infusion;
  private alias UC8 for PCAUseCase::Flush_Pump;
  private alias UC9 for PCAUseCase::Prime_Pump;
  private alias EC1 for PCAUseCase::Bolus_Request_Too_Soon;
  private alias EC2 for PCAUseCase::Drug_Library_Soft_Limit;
  private alias EC3 for PCAUseCase::Drug_Library_Hard_Limit;
  private alias EC4 for PCAUseCase::Power_On_Self_Test_Failure;
  private alias EC5 for PCAUseCase::Internal_Electronic_Failure;
  private alias EC6 for PCAUseCase::Pump_Priming_Failure;
  private alias EC7 for PCAUseCase::Over_Flow_Rate_Alarm;
  private alias EC8 for PCAUseCase::Under_Flow_Rate_Warning;
  private alias EC9 for PCAUseCase::Pump_Overheating;
  private alias EC10 for PCAUseCase::Downstream_Occlusion;
  private alias EC11 for PCAUseCase::Upstream_Occlusion;
  private alias EC12 for PCAUseCase::Air_In_Line_Embolism;
  private alias EC13 for PCAUseCase::Maximum_Safe_Dose;
  private alias EC14 for PCAUseCase::Clinician_Authentication_Failure;
  private alias EC15 for PCAUseCase::Patient_Authentication_Failure;
  private alias EC16 for PCAUseCase::Prescription_Authentication_Failure;
  private alias EC17 for PCAUseCase::Sound_Failure;
  private alias EC19 for PCAUseCase::Drug_Library_Not_Present_Or_Corrupted;
  private alias EC20 for PCAUseCase::Reservoir_Low;
  private alias EC21 for PCAUseCase::Reservoir_Empty;
  private alias EC22 for PCAUseCase::Diagnostic_Detected_Hazards;
  private alias EC23 for PCAUseCase::Alert_Stop_Start_Sequence;
  private alias EC24 for PCAUseCase::Inactivity_Timeout;

  requirement def PCA_Requirement {
    doc /* a requirement of the Open PCA Pump */
    subject pump : PCA_Pump_System;
  }

  requirement def Open_PCA_Pump_Requirements {
    doc /* the requirements of one Open PCA Pump, its subject:  each is about that pump, and required,
      * so a pump that meets them all meets this */
    subject pump : PCA_Pump_System;

    // the system goals (Requirements 2.8), each framing its PCAStakeholder concern

    requirement g0_safe_pain_relief : PCA_Requirement[1] {
      doc /* The pump will safely infuse drugs intravenously for pain relief:  met by the other
        * goals, the safety architecture, and what labeling and the design must uphold. */
      frame concern : PCAStakeholder::Safe_Pain_Relief;
      require g1_enough_drug;
      require g2_not_too_much_drug;
      require g3_hazards_notified;
      require g4_air_in_line_halts;
      require g5_safe_on_failure;
      require g6_as_prescribed;
      require g7_health_information_private;
      require g8_status_visible;
      require safety_architecture;
      require labeling;
      require electrical_design;
      require biocompatible;
      require minimize_drug_leakage;
      require flush_pump;
    }

    requirement g1_enough_drug : PCA_Requirement[1] {
      doc /* The patient should receive enough drug to reduce his pain. */
      frame concern : PCAStakeholder::Enough_Drug;
      require pca_pump_function;
      require device_parameters;
      require start_infusion;
      require resume_infusion;
      require basal_under_infusion_warning;
      require bolus_under_infusion_warning;
      require square_bolus_under_infusion_warning;
      require power_supply;
      require low_reservoir_warning;
      require empty_reservoir_alarm;
    }

    requirement g2_not_too_much_drug : PCA_Requirement[1] {
      doc /* The patient should not receive so much drug that makes him unaware, or is harmful. */
      frame concern : PCAStakeholder::Not_Too_Much_Drug;
      require minimum_time_between_patient_requested_bolus;
      require maximum_VTBI;
      require patient_bolus_max_dose_warning;
      require clinician_bolus_max_dose_warning;
      require drug_library_checking;
      require basal_over_infusion_alarm;
      require bolus_over_infusion_alarm;
      require square_bolus_over_infusion_alarm;
      require alarm_pump_rate;
      require network_KVO_rate;
      require stop_infusion;
      require alert_stop_start_sequence;
    }

    requirement g3_hazards_notified : PCA_Requirement[1] {
      doc /* Clinician(s) should be notified upon occurrence of hazardous conditions, unless alarms
        * have been inactivated. */
      frame concern : PCAStakeholder::Hazards_Notified;
      require issue_alarms_and_warnings;
      require control_panel_confirms_operation;
      require stand_alone;
    }

    requirement g4_air_in_line_halts : PCA_Requirement[1] {
      doc /* The PCA pump should detect the smallest-possible air-in-line embolism (bubble) and
        * halt the infusion drug. */
      frame concern : PCAStakeholder::Air_In_Line_Halts;
      require air_in_line_alarm;
      require halt_pumping;
      require prime_pump;
    }

    requirement g5_safe_on_failure : PCA_Requirement[1] {
      doc /* The PCA pump should infuse safely when failures occur or hazards are detected. */
      frame concern : PCAStakeholder::Safe_On_Failure;
      require alarm_pump_rate;
      require safety_architecture;
      require diagnostics_and_fail_stop;
      require power_supply;
      require upstream_occlusion_alarm;
      require downstream_occlusion_alarm;
      require occlusion_alarm;
      require pump_overheated_alarm;
      require empty_reservoir_completes_stroke;
      require continuous_reverse_delivery;
      require complete_pump_stroke;
      require stand_alone;
      require component_failure;
      require priming_failure_alarm;
    }

    requirement g6_as_prescribed : PCA_Requirement[1] {
      doc /* Patients should receive the drug as prescribed by their physician, administered by
        * appropriate clinicians. */
      frame concern : PCAStakeholder::As_Prescribed;
      require device_parameters;
      require security;
      require drug_library_checking;
      require tamper_resistant_door;
      require drug_reservoir;
    }

    requirement g7_health_information_private : PCA_Requirement[1] {
      doc /* Patient's health information should be available to those caring for the patient, and
        * only those. */
      frame concern : PCAStakeholder::Health_Information_Private;
      require security;
    }

    requirement g8_status_visible : PCA_Requirement[1] {
      doc /* PCA pump operational status should be visible. */
      frame concern : PCAStakeholder::Status_Visible;
      require control_panel_display;
      require helpful_messages;
      require display_infusion_rate;
      require network_operating_status;
      require remaining_battery_minutes;
      require event_log;
      require fault_log;
      require show_alarm;
      require hardware_fault_indicator;
    }

    // statements of the Requirements' unnumbered prose, each met by the requirements it requires

    // 2.5 Environmental Constraints
    requirement environmental_constraints : PCA_Requirement[1] {
      doc /* The PCA pump's environmental constraints (These environmental requirements pertain to
        * the use of the PCA pump, not its design or function.) */
      require temperature_range;
      require atmospheric_pressure;
      require relative_humidity;
      require splashing;
    }

    // 4 PCA Pump Function
    requirement pca_pump_function : PCA_Requirement[1] {
      doc /* The PCA pump infuses at prescribed basal, bolus, or KVO rates. */
      require basal_flow_rate;
      require basal_infusion_flow_range;
      require basal_infusion_flow_tolerance;
      require alarm_stops_basal_rate;
      require minimum_KVO_flow_rate;
      require patient_bolus_VTBI;
      require square_bolus;
      require pump_drug;
    }

    // 5.4.3 Alarm Audible
    requirement alarm_inactivation : PCA_Requirement[1] {
      doc /* The Control Panel panel, Section Control Panel, and the network interface, Section
        * Network Interface, allows audible alarm inactivation. (UC6) */
      @Satisfies {
        steps = (UC6::uc6_1 meta SysML::Usage, UC6::uc6_3 meta SysML::Usage,
          UC6::uc6_4 meta SysML::Usage, UC6::uc6_6 meta SysML::Usage,
          UC6::uc6_5a meta SysML::Usage);
      }
      require stop_silences_alarms;
      require inactivate_audible_alarms_indefinitely;
      require inactivate_audible_alarms_temporarily;
      require cancel_alarm_signal_inactivation;
      require inactive_auditory_alarm_symbol;
      require paused_alarms_reactivate;
      require network_inactivate_alarms;
      require network_loss_reactivates_alarms;
    }

    // 5.5 Control Panel
    requirement control_panel_confirms_operation : PCA_Requirement[1] {
      doc /* The Control Panel confirms operation after power-on self-test of sound of audible
        * alarm, display of visual information, and tactile response (button press). */
      @Satisfies { steps = UC1::uc1_2 meta SysML::Usage; }
      require sound_of_audible_alarm;
      require display_of_visual_information;
      require tactile_response;
    }

    // 6.3 Power Supply
    requirement power_supply : PCA_Requirement[1] {
      doc /* Many crucial medical devices continue to operate on battery backup when mains
        * electricity supply fails. */
      require battery_backup;
      require battery_failure_alarm;
      require voltage_out_of_range_warning;
      require power_and_battery_failure;
      require power_supply_failure_alarm;
      require battery_backup_warning;
    }

    // 6.4 Diagnostics and Fail-Stop
    requirement diagnostics_and_fail_stop : PCA_Requirement[1] {
      doc /* Correct operation depends on system (hardware) integrity. Typically this is assured by
        * power-on-self-tests, periodic self-tests, and continuous fault-detection and masking.
        * These requirements demand assurance; how that assurance is achieved is left up to the
        * designer. */
      require power_on_self_test;
      require periodic_self_tests;
      require continuous_fault_detection;
    }

    // 7 Security
    requirement security : PCA_Requirement[1] {
      doc /* The PCA pump uses security processes, sparingly, to minimize erroneous usage and
        * control access to patient information. These security processes include encryption (for
        * confidentiality), hashing (for authentication), key generation, and key repository. */
      require clinician_authentication;
      require patient_authentication;
      require prescription_authentication;
      require drug_library_authentication;
      require confidentiality;
      require provisioning_jack;
      require provisioning_channel_disjointness;
      require provisioning_unitarily;
      require inactivity_timeout;
      require badge_scan_timeout;
    }

    // 8 Labeling of Nonfunctional Requirements
    requirement labeling : PCA_Requirement[1] {
      doc /* Requirements for temperature range, atmospheric pressure, humidity, and splashing must
        * be met by the user as listed in device labeling. Drug containers must be labeled with
        * patient name, drug code, name of drug, concentration, initial volume in container,
        * prescribed basal flow rate, VTBI, minimum time between bolus, date of filling,
        * prescribing physician, and pharmacist's name. Clinicians using the device must be
        * trained; only trained clinicians may be authenticated. */
      require environmental_constraints;
      require drug_label;
      require cleaned_and_disinfected;
    }

    // 8 Labeling of Nonfunctional Requirements
    requirement electrical_design : PCA_Requirement[1] {
      doc /* Non-functional electrical requirements that must be upheld by the design. */
      require leakage_current;
      require component_failure;
      require electromagnetically_compatible;
      require electrostatic_discharge;
      require filter_power_interference;
    }

    // 2.5 Environmental Constraints

    requirement <'R2.5.0(1)'> temperature_range : PCA_Requirement[1] {
      doc /* The PCA pump must be able to operate within a temperature range of T_lo = 10C to
        * T_hi = 50C. (These environmental requirements pertain to the use of the PCA pump, not its
        * design or function.) */
    }

    requirement <'R2.5.0(2)'> atmospheric_pressure : PCA_Requirement[1] {
      doc /* The pump must be able to withstand and operate under atmospheric pressure ranging from
        * P_min = 20 inches Hg to P_max = 35 inches Hg. */
    }

    requirement <'R2.5.0(3)'> relative_humidity : PCA_Requirement[1] {
      doc /* The (external) pump must be able to operate at relative humidity ranging from
        * H_min = 0 percent to H_max = 100 percent (non-condensing). */
    }

    requirement <'R2.5.0(4)'> splashing : PCA_Requirement[1] {
      doc /* The PCA pump shall withstand splashing (but not immersion) with water or bodily
        * fluids. */
    }

    // 4.1 Basal Flow Rate

    requirement <'R4.1.0(1)'> basal_flow_rate : PCA_Requirement[1] {
      doc /* The basal flow rate, F_basal, is prescribed by a physician, and entered into the PCA
        * pump by scanning the prescription from the drug container label as it is loaded into the
        * reservoir. */
      // the Requirements cite UC1.7
      @Satisfies { steps = UC1::uc1_7 meta SysML::Usage; }
    }

    requirement <'R4.1.0(2)'> basal_infusion_flow_range : PCA_Requirement[1] {
      doc /* The pump shall be able to deliver basal infusion at flows throughout the basal
        * infusion flow range of F_basal_min = 1 to F_basal_max = 10 ml/hr. */
      // the Requirements cite UC1
      @Upholds { steps = (UC1::uc1_14 meta SysML::Usage, UC1::uc1_15 meta SysML::Usage); }
    }

    requirement <'R4.1.0(3)'> basal_infusion_flow_tolerance : PCA_Requirement[1] {
      doc /* The pump shall deliver basal infusion at the prescribed basal rate within a basal
        * infusion flow tolerance of F_basal_tol = 0.5 ml/hr of the prescribed basal rate. */
      // the Requirements cite UC1.12, priming, by mistake for UC1.14 and UC1.15, basal infusion
      @Upholds { steps = (UC1::uc1_14 meta SysML::Usage, UC1::uc1_15 meta SysML::Usage); }
    }

    requirement <'R4.1.0(4)'> alarm_stops_basal_rate : PCA_Requirement[1] {
      doc /* Any alarm stops basal rate delivery either halting pump or switching to KVO rate as
        * defined in Table PCA Pump Alarm Priority and Alarm Pump Rate. */
      // the Requirements cite many EC
      @Satisfies {
        steps = (EC4::s4 meta SysML::Usage, EC5::s4 meta SysML::Usage, EC6::ec6_4 meta SysML::Usage,
          EC7::ec7_3 meta SysML::Usage, EC9::s3 meta SysML::Usage, EC10::s3 meta SysML::Usage,
          EC11::s3 meta SysML::Usage, EC12::s3 meta SysML::Usage, EC13::ec13_3 meta SysML::Usage,
          EC19::s2 meta SysML::Usage, EC20::ec20_3 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage,
          EC23::s1 meta SysML::Usage);
      }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    requirement <'R4.1.0(5)'> minimum_KVO_flow_rate : PCA_Requirement[1] {
      doc /* The pump shall maintain a minimum KVO flow rate of F_KVO = 1 ml/hr at all times during
        * infusion, even during alarms, unless the alarm also stops flow, or the stop button is
        * pressed. Table PCA Pump Alarm Priority and Alarm Pump Rate defines which alarms also stop
        * drug flow completely.  The flow delivered may differ from F_KVO by a KVO flow tolerance of
        * F_KVO_tol = 0.5 ml/hr. */
      // the Requirements cite EC7.4;  its last sentence, the tolerance, is added here (2026-12-29)
      @Satisfies {
        steps = (EC7::ec7_3 meta SysML::Usage, EC13::ec13_3 meta SysML::Usage,
          UC4::uc4_4 meta SysML::Usage);
      }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    // 4.2 Patient-Requested Bolus

    requirement <'R4.2.0(1)'> patient_bolus_VTBI : PCA_Requirement[1] {
      doc /* Upon patient's press of the PCA pump's patient-button, a prescribed bolus
        * volume-to-be-infused, VTBI, of the drug loaded in the pump shall be delivered to the
        * patient. (Subject to safety constraints.) */
      // the Requirements cite UC2
      @Satisfies { steps = (UC2::uc2_3 meta SysML::Usage, UC2::uc2_4 meta SysML::Usage); }
      require patient_requested_bolus;
      require minimum_time_between_patient_requested_bolus;
      require maximum_VTBI;
      require patient_bolus_max_dose_warning;
      require alarm_stops_patient_requested_bolus;
    }

    requirement <'R4.2.0(2)'> patient_requested_bolus : PCA_Requirement[1] {
      doc /* A patient-requested bolus shall be delivered at its prescribed rate, F_bolus, in
        * addition to the prescribed basal flow rate, F_basal, but no more than the maximum flow
        * rate for the pump, F_max. */
      // the Requirements cite UC2.3
      @Satisfies { steps = UC2::uc2_3 meta SysML::Usage; }
    }

    requirement <'R4.2.0(3)'> minimum_time_between_patient_requested_bolus : PCA_Requirement[1] {
      doc /* Patient-requested bolus shall not be delivered more often than a prescribed minimum
        * time between patient-requested bolus, Delta_prb. */
      // the Requirements cite UC2.2
      @Satisfies { steps = (UC2::uc2_2 meta SysML::Usage, EC1::ec1_1 meta SysML::Usage); }
    }

    requirement <'R4.2.0(4)'> maximum_VTBI : PCA_Requirement[1] {
      doc /* Prescribed VTBI and rate shall not exceed the maximum VTBI limit set by the drug
        * library from the hospital pharmacy for the drug loaded in the PCA pump. */
      // the Requirements cite EC3
      @Satisfies { steps = (UC1::uc1_9 meta SysML::Usage, EC3::s1 meta SysML::Usage); }
    }

    requirement <'R4.2.0(5)'> patient_bolus_max_dose_warning : PCA_Requirement[1] {
      doc /* Patient-requested bolus shall not be delivered if infusing prescribed VTBI will exceed
        * hard limits retrieved from the drug library for the volume of drug infused over a period
        * of time. A max dose warning shall be issued, and the pump shall go on at its current rate,
        * basal or clinician-requested bolus. If the volume infused reaches the limit, the pump rate
        * shall be reduced to KVO and a max dose warning be issued; infusion at KVO goes on until the
        * clinician presses the stop button, so the volume can then pass the limit. */
      // the Requirements cite EC13.  Changed here (decided 2026-12-29):  the Requirements reduce the
      // rate to KVO, "Pump rate shall be reduced to KVO and a max dose warning be issued", when the
      // bolus is withheld too.  Until the stop button is pressed:  decided 2026-12-31
      @Satisfies {
        steps = (EC13::ec13_1 meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC13::ec13_3 meta SysML::Usage, EC13::ec13_5 meta SysML::Usage,
          UC2::uc2_withheld meta SysML::Usage);
      }
      @Upholds { steps = UC2::uc2_3 meta SysML::Usage; }
    }

    requirement <'R4.2.0(6)'> alarm_stops_patient_requested_bolus : PCA_Requirement[1] {
      doc /* Any alarm stops patient-requested bolus delivery either halting pump or switching to
        * KVO rate as defined in Table PCA Pump Alarm Priority and Alarm Pump Rate. */
      // the Requirements cite many EC
      @Satisfies {
        steps = (EC4::s4 meta SysML::Usage, EC5::s4 meta SysML::Usage, EC6::ec6_4 meta SysML::Usage,
          EC7::ec7_3 meta SysML::Usage, EC9::s3 meta SysML::Usage, EC10::s3 meta SysML::Usage,
          EC11::s3 meta SysML::Usage, EC12::s3 meta SysML::Usage, EC13::ec13_3 meta SysML::Usage,
          EC19::s2 meta SysML::Usage, EC20::ec20_3 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage,
          EC23::s1 meta SysML::Usage);
      }
      @Upholds { steps = UC2::uc2_3 meta SysML::Usage; }
    }

    // 4.3 Clinician-Requested Bolus

    requirement <'R4.3.0(1)'> square_bolus : PCA_Requirement[1] {
      doc /* A clinician observing the discomfort of the patient may command the PCA pump to
        * deliver a square bolus of the same volume-to-be-infused, VTBI, as patient-requested bolus
        * over a period of time chosen by the clinician. (The prescription is determined by a
        * physician. Duration for clinician-requested bolus is one of the few parameters chosen by
        * the clinician.) */
      // the Requirements cite UC3
      @Satisfies {
        steps = (UC3::uc3_1_or_not::uc3_1 meta SysML::Usage, UC3::uc3_2 meta SysML::Usage,
          UC3::uc3_3 meta SysML::Usage);
      }
      require clinician_requested_bolus;
      require patient_requested_bolus_takes_precedence;
      require alarm_halts_clinician_requested_bolus;
      require maximum_clinician_chosen_duration;
      require minimum_clinician_chosen_duration;
      require clinician_bolus_max_dose_warning;
      require clinician_bolus_request;
      require network_bolus_duration;
    }

    requirement <'R4.3.0(2)'> clinician_requested_bolus : PCA_Requirement[1] {
      doc /* A clinician-requested bolus shall be delivered at the rate, F_ccb, of VTBI divided by
        * the duration chosen by the clinician, Delta_ccb, in addition to the prescribed basal flow
        * rate, F_basal, but no more than the maximum flow rate for the pump, F_max. */
      // the Requirements cite UC3.3
      @Satisfies { steps = UC3::uc3_3 meta SysML::Usage; }
    }

    requirement <'R4.3.0(3)'> patient_requested_bolus_takes_precedence : PCA_Requirement[1] {
      doc /* A patient-requested bolus takes precedence over a clinician-requested bolus. The
        * clinician-requested bolus shall be suspended while the patient-requested bolus dose is
        * administered, and resumed afterward. */
      // the Requirements cite UC3.3
      @Satisfies { steps = UC3::uc3_3 meta SysML::Usage; }
    }

    requirement <'R4.3.0(4)'> alarm_halts_clinician_requested_bolus : PCA_Requirement[1] {
      doc /* Any alarm halts clinician-requested bolus delivery either halting pump or switching to
        * KVO rate as defined in Table PCA Pump Alarm Priority and Alarm Pump Rate. */
      // the Requirements cite many EC
      @Satisfies {
        steps = (EC4::s4 meta SysML::Usage, EC5::s4 meta SysML::Usage, EC6::ec6_4 meta SysML::Usage,
          EC7::ec7_3 meta SysML::Usage, EC9::s3 meta SysML::Usage, EC10::s3 meta SysML::Usage,
          EC11::s3 meta SysML::Usage, EC12::s3 meta SysML::Usage, EC13::ec13_3 meta SysML::Usage,
          EC19::s2 meta SysML::Usage, EC20::ec20_3 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage,
          EC23::s1 meta SysML::Usage);
      }
      @Upholds { steps = UC3::uc3_3 meta SysML::Usage; }
    }

    requirement <'R4.3.0(5)'> maximum_clinician_chosen_duration : PCA_Requirement[1] {
      doc /* The maximum clinician-chosen duration for a clinician-requested bolus shall be
        * Delta_ccb_max = 6 hours. */
      @Upholds { steps = UC3::uc3_1_or_not::uc3_1 meta SysML::Usage; }
    }

    requirement <'R4.3.0(6)'> minimum_clinician_chosen_duration : PCA_Requirement[1] {
      doc /* The minimum clinician-chosen duration for a clinician-requested bolus shall be the
        * prescribed minimum number of minutes between consecutive patient-requested bolus
        * deliveries, Delta_prb. */
      @Upholds { steps = UC3::uc3_1_or_not::uc3_1 meta SysML::Usage; }
    }

    requirement <'R4.3.0(7)'> clinician_bolus_max_dose_warning : PCA_Requirement[1] {
      doc /* Clinician-commanded bolus shall be halted when continuing to infuse exceeds prescribed
        * volume of drug infused over a period of time (ml/hr). Pump rate shall be reduced to KVO
        * and a max dose warning be issued. */
      // the Requirements cite EC13
      @Satisfies {
        steps = (EC13::ec13_1 meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC13::ec13_3 meta SysML::Usage);
      }
      @Upholds { steps = UC3::uc3_3 meta SysML::Usage; }
    }

    // 5.1 Sensors

    requirement <'R5.1.0(1)'> measure_drug_flow : PCA_Requirement[1] {
      doc /* The PCA pump shall measure drug flow within a tolerance of F_mdf_tol = 1 percent of
        * the flow. */
      // F_mdf_tol was 0.1 ml/hr (changed 2026-12-30)
      // the Requirements cite many EC
      @Satisfies { steps = (EC7::ec7_1 meta SysML::Usage, EC8::ec8_1 meta SysML::Usage); }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    requirement <'R5.1.0(2)'> detect_downstream_occlusion : PCA_Requirement[1] {
      doc /* The PCA pump shall detect downstream occlusion. */
      // the Requirements cite EC10
      @Satisfies { steps = EC10::ec10_1 meta SysML::Usage; }
    }

    requirement <'R5.1.0(3)'> detect_upstream_occlusion : PCA_Requirement[1] {
      doc /* The PCA pump shall detect upstream occlusion. */
      // the Requirements cite EC11
      @Satisfies { steps = EC11::ec11_1 meta SysML::Usage; }
    }

    requirement <'R5.1.0(4)'> detect_air_in_line_embolism : PCA_Requirement[1] {
      doc /* The PCA pump shall detect air-in-line embolism (bubble). */
      // the Requirements cite EC12
      @Satisfies { steps = EC12::ec12_1 meta SysML::Usage; }
    }

    // 5.2 Actuators

    requirement <'R5.2.0(1)'> pump_drug : PCA_Requirement[1] {
      doc /* The mechanical pump shall pump drug at prescribed flow rates for basal, bolus, and KVO
        * infusion when commanded. */
      // the Requirements cite UC1 UC2 UC3
      @Satisfies {
        steps = (UC1::uc1_14 meta SysML::Usage, UC2::uc2_3 meta SysML::Usage,
          UC3::uc3_3 meta SysML::Usage, UC4::uc4_4 meta SysML::Usage, UC5::uc5_5 meta SysML::Usage,
          UC7::s2 meta SysML::Usage, UC8::uc8_5 meta SysML::Usage, UC9::uc9_3 meta SysML::Usage);
      }
    }

    requirement <'R5.2.0(2)'> halt_pumping : PCA_Requirement[1] {
      doc /* The mechanical pump shall halt pumping when commanded, or caused in response to an
        * alarm condition. */
      // the Requirements cite many EC
      @Satisfies {
        steps = (UC1::uc1_16 meta SysML::Usage, UC9::uc9_5 meta SysML::Usage,
          EC4::s4 meta SysML::Usage, EC9::s3 meta SysML::Usage, EC10::s3 meta SysML::Usage,
          EC11::s3 meta SysML::Usage, EC12::s3 meta SysML::Usage, EC19::s2 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage);
      }
    }

    requirement <'R5.2.0(3)'> reverse_flow : PCA_Requirement[1] {
      doc /* The mechanical pump shall not allow reverse flow from the patient into the pump.
        * (Infusion Pumps Total Product Life Cycle: Guidance for Industry and FDA Staff Table
        * 3-Operational Sources, Retrograde Flow of Infusate) */
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    // 5.3 Device Parameters

    requirement <'R5.3.0(1)'> device_parameters : PCA_Requirement[1] {
      doc /* The PCA pump shall use a physician's prescription as device parameters. */
      // the Requirements cite UC1 UC2 UC3
      @Satisfies { steps = UC1::uc1_7 meta SysML::Usage; }
      @Upholds {
        steps = (UC1::uc1_14 meta SysML::Usage, UC2::uc2_3 meta SysML::Usage,
          UC3::uc3_3 meta SysML::Usage);
      }
      require basal_flow_rate;
      require drug_label;
      require enter_prescription;
      require drugs_package_label;
      require prescription_confirmation;
      require prescription_retention;
    }

    // 5.4 Alarms

    requirement <'R5.4.0(1)'> issue_alarms_and_warnings : PCA_Requirement[1] {
      doc /* The PCA pump shall issue alarms and warnings that require clinician attention. */
      // the Requirements cite many EC
      @Satisfies {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
      require basal_over_infusion_alarm;
      require basal_under_infusion_warning;
      require bolus_over_infusion_alarm;
      require bolus_under_infusion_warning;
      require square_bolus_over_infusion_alarm;
      require square_bolus_under_infusion_warning;
      require pump_overheated_alarm;
      require patient_bolus_max_dose_warning;
      require clinician_bolus_max_dose_warning;
      require low_reservoir_warning;
      require empty_reservoir_alarm;
      require air_in_line_alarm;
      require upstream_occlusion_alarm;
      require downstream_occlusion_alarm;
      require open_door_alarm;
      require low_battery_warning;
      require battery_failure_alarm;
      require voltage_out_of_range_warning;
      require power_on_self_test;
      require periodic_self_tests;
      require alert_stop_start_sequence;
      require soft_limit_confirmation;
      require hard_limit;
      require alarm_priority;
      require alarms_in_order;
      require show_alarm;
      require sound_alarm;
      require network_alarms;
      require alarm_inactivation;
      require priming_failure_alarm;
      require power_supply_failure_alarm;
      require battery_backup_warning;
      require inactivity_timeout;
      require badge_scan_timeout;
    }

    requirement <'R5.4.0(2)'> basal_over_infusion_alarm : PCA_Requirement[1] {
      doc /* If delivered basal flow rate exceeds the prescribed basal rate setting by more than
        * its allowed tolerance over a period of more than 5 minutes, or immediately if the pump
        * goes into free flow, the pump shall issue an basal over-infusion alarm (EC7). */
      // the Requirements cite EC7
      @Satisfies {
        steps = (EC7::ec7_1::ec7_1a meta SysML::Usage, EC7::ec7_1::ec7_1b meta SysML::Usage);
      }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(3)'> basal_under_infusion_warning : PCA_Requirement[1] {
      doc /* If delivered basal flow rate is less than the prescribed basal rate setting by more
        * than its allowed tolerance over a period of more than 5 minutes, or immediately if the
        * flow stops, the pump shall issue an basal under-infusion warning (EC8). */
      // the Requirements cite EC8
      @Satisfies { steps = EC8::ec8_1::ec8_1a meta SysML::Usage; }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(4)'> bolus_over_infusion_alarm : PCA_Requirement[1] {
      doc /* If delivered patient-requested bolus flow rate exceeds the prescribed
        * patient-requested bolus rate setting by more than its allowed tolerance over a period of
        * more than 10 seconds, or immediately if the pump goes into free flow, the pump shall issue
        * a bolus over-infusion alarm (EC7). */
      // the Requirements cite EC7;  they say 1 minute (EC7's 10 seconds, decided 2026-12-29)
      @Satisfies {
        steps = (EC7::ec7_1::ec7_1c meta SysML::Usage, EC7::ec7_1::ec7_1d meta SysML::Usage);
      }
      @Upholds { steps = UC2::uc2_3 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(5)'> bolus_under_infusion_warning : PCA_Requirement[1] {
      doc /* If delivered patient-requested bolus flow rate is less than the prescribed bolus rate
        * setting by more than its allowed tolerance over a period of more than 10 seconds, or
        * immediately if the flow stops, the pump shall issue a bolus under-infusion warning
        * (EC8). */
      // the Requirements cite EC8;  they say 1 minute (EC8's 10 seconds, decided 2026-12-29)
      @Satisfies { steps = EC8::ec8_1::ec8_1b meta SysML::Usage; }
      @Upholds { steps = UC2::uc2_3 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(6)'> square_bolus_over_infusion_alarm : PCA_Requirement[1] {
      doc /* If delivered clinician-requested bolus flow rate exceeds the calculated square bolus
        * rate by more than its allowed tolerance over a period of more than 1 minute, or
        * immediately if the pump goes into free flow, the pump shall issue a square bolus
        * over-infusion alarm (EC7). */
      // the Requirements cite EC7;  they say 5 minutes (EC7's 1 minute, decided 2026-12-29)
      @Satisfies {
        steps = (EC7::ec7_1::ec7_1e meta SysML::Usage, EC7::ec7_1::ec7_1f meta SysML::Usage);
      }
      @Upholds { steps = UC3::uc3_3 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(7)'> square_bolus_under_infusion_warning : PCA_Requirement[1] {
      doc /* If delivered clinician-requested bolus flow rate is less than the calculated square
        * bolus rate by more than its allowed tolerance over a period of more than 1 minute, or
        * immediately if the flow stops, the pump shall issue a square bolus under-infusion warning
        * (EC8). */
      // the Requirements cite EC8;  they say 5 minutes (EC8's 1 minute, decided 2026-12-29)
      @Satisfies { steps = EC8::ec8_1::ec8_1c meta SysML::Usage; }
      @Upholds { steps = UC3::uc3_3 meta SysML::Usage; }
      require measure_drug_flow;
    }

    requirement <'R5.4.0(8)'> pump_overheated_alarm : PCA_Requirement[1] {
      doc /* If the pump gets overheated to more than T_poh = 55 C, the pump shall issue an pump
        * overheated alarm (EC9). */
      // the Requirements cite EC9
      @Satisfies { steps = EC9::ec9_1 meta SysML::Usage; }
    }

    // 5.4.1 Alarm Priority

    requirement <'R5.4.1(1)'> alarm_priority : PCA_Requirement[1] {
      doc /* Alarm's and warning's priority shall be determined in accordance with standard IEC
        * 60601-1-8 Medical electrical equipment - Part 1-8: General requirements for safety -
        * Collateral standard: Alarm systems - General requirements, tests and guidance for alarm
        * systems in medical electrical equipment and medical electrical systems. Table 201 - Alarm
        * Condition Priorities is reproduced as Table Alarm Condition Priorities for
        * convenience:  Table Alarm Condition Priorities (potential result of failure to respond to
        * the cause of alarm condition:  onset of potential harm immediate, prompt, delayed):
        * death or irreversible injury:  HIGH, HIGH, MEDIUM;
        * reversible injury:  HIGH, MEDIUM, LOW;
        * minor injury or discomfort:  MEDIUM, LOW, LOW or no ALARM SIGNAL. */
      // (IEC 60601-1-8)
      @Upholds {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
    }

    requirement <'R5.4.1(2)'> alarm_pump_rate : PCA_Requirement[1] {
      doc /* Priority for alarms and warnings is shown in Table PCA Pump Alarm Priority and Alarm
        * Pump Rate; warnings are low-priority alarms. The last column show the alarm pump rate to
        * be used while the alarm is in effect. For "special" flow rates for power malfunctions see
        * Section Power Supply.  Table PCA Pump Alarm Priority and Alarm Pump Rate
        * (alarm:  potential harm, harm onset, priority, pump rate):
        * basal over-infusion alarm:  death, immediate, HIGH, KVO;
        * bolus over-infusion alarm:  death, immediate, HIGH, KVO;
        * square bolus over-infusion alarm:  death, immediate, HIGH, KVO;
        * alert-stop-start sequence:  discomfort, immediate, MEDIUM, off;
        * air-in-line alarm:  minor injury, immediate, MEDIUM, off;
        * empty-reservoir alarm:  discomfort, immediate, MEDIUM, off;
        * pump overheated alarm:  discomfort, immediate, MEDIUM, off;
        * downstream occlusion alarm:  discomfort, immediate, MEDIUM, off;
        * upstream occlusion alarm:  discomfort, immediate, MEDIUM, off;
        * POST failure alarm:  discomfort, delayed, LOW, off;
        * battery failure alarm:  discomfort, delayed, LOW, special;
        * voltage out-of-range alarm:  discomfort, delayed, LOW, special;
        * power supply failure alarm:  discomfort, delayed, LOW, special;
        * open door alarm:  discomfort, delayed, LOW, current;
        * max dose warning, limit reached:  discomfort, delayed, LOW, KVO;
        * max dose warning, patient's bolus withheld:  discomfort, delayed, LOW, current;
        * basal under-infusion warning:  discomfort, delayed, LOW, basal;
        * bolus under-infusion warning:  discomfort, delayed, LOW, bolus;
        * square bolus under-infusion warning:  discomfort, delayed, LOW, bolus;
        * battery-backup warning:  discomfort, delayed, LOW, previous;
        * low-battery warning:  discomfort, delayed, LOW, KVO;
        * low-reservoir warning:  discomfort, delayed, LOW, KVO;
        * long pause warning:  discomfort, delayed, LOW, KVO. */
      // the rows for a patient's bolus withheld (R4.2.0(5)) and an open door (R6.2.0(8)) are added
      // here (2026-12-29);  the open door's harm and priority, given nowhere, are put as the least;
      // the alert-stop-start sequence's pump rate was KVO:  R5.5.0(18) and EC23 stop the infusion;
      // the rows for RAM, ROM, CPU and thread monitor failures are removed (2026-12-30):  hardware
      // stops the pump for them, with no alarm (R6.4.0(6))
      @Satisfies {
        steps = (EC4::s4 meta SysML::Usage, EC5::s4 meta SysML::Usage, EC6::ec6_4 meta SysML::Usage,
          EC7::ec7_3 meta SysML::Usage, EC9::s3 meta SysML::Usage, EC10::s3 meta SysML::Usage,
          EC11::s3 meta SysML::Usage, EC12::s3 meta SysML::Usage, EC13::ec13_3 meta SysML::Usage,
          EC19::s2 meta SysML::Usage, EC20::ec20_3 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage,
          EC23::s1 meta SysML::Usage);
      }
      require alarm_stops_basal_rate;
      require alarm_stops_patient_requested_bolus;
      require alarm_halts_clinician_requested_bolus;
      require minimum_KVO_flow_rate;
      require power_and_battery_failure;
      require occlusion_alarm;
      require empty_reservoir_completes_stroke;
      require empty_reservoir_alarm;
      require patient_bolus_max_dose_warning;
      require clinician_bolus_max_dose_warning;
      require alert_stop_start_sequence;
      require halt_pumping;
    }

    requirement <'R5.4.1(3)'> power_and_battery_failure : PCA_Requirement[1] {
      doc /* Because with either working battery or power supply can operate the pump, if the
        * battery failure alarm and either the voltage out-of-range or the power supply failure
        * alarms, then the pump rate will be off, otherwise the pump rate will continue at its
        * previous value. */
      // the Requirements cite EC22
      @Satisfies { steps = (EC22::sa meta SysML::Usage, EC5::s4 meta SysML::Usage); }
    }

    // 5.4.2 Alarm Visual

    requirement <'R5.4.2(1)'> visual_alarm_signal : PCA_Requirement[1] {
      doc /* If a visual indicator is necessary for the clinician to identify the equipment or part
        * of the equipment that requires clinician response or awareness, at least one visual alarm
        * signal shall be provided that:;  indicates the priority of the highest priority alarm
        * condition; and;  can be perceived correctly at a distance of 4 m from the PCA pump. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.2(2)'> alarm_indicator_appearance : PCA_Requirement[1] {
      doc /* The alarm indicator appearance shall comply with color, flashing frequency, and duty
        * cycle given in Table Alarm Indicator Appearance (alarm category:  indicator color,
        * flashing frequency, duty cycle):
        * HIGH:  Red, 1.4 Hz to 2.8 Hz, 20% to 80% on;
        * MEDIUM:  Yellow, 0.4 Hz to 0.8 Hz, 20% to 60% on;
        * LOW:  Cyan, constant (on), 100%. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.2(3)'> see_alarm_signal : PCA_Requirement[1] {
      doc /* At least one visual alarm signal shall be provided that identifies the specific alarm
        * condition and its priority. This signal shall be perceived correctly (be legible) at a
        * distance of 1 m from the equipment or part of the equipment or from the clinician's
        * position. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.2(4)'> alarm_symbols : PCA_Requirement[1] {
      doc /* Visual alarms shall display alarm symbols from Table D.201 Graphical symbols for ALARM
        * SYSTEMS of standard IEC 60601-1-8. */
      // (IEC 60601-1-8)
    }

    // 5.4.3 Alarm Audible

    requirement <'R5.4.3(1)'> audible_alarms_signals : PCA_Requirement[1] {
      doc /* Alarms shall cause audible alarms signals that meet the requirements of Tables 203 and
        * 204 of standard IEC 60601-1-8 for alarm pulses, bursts, and harmonics. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.3(2)'> auditory_volume : PCA_Requirement[1] {
      doc /* The auditory volume of audible alarms signals shall conform to Section 201.3.3.2
        * Volume of auditory ALARM SIGNALS and INFORMATION SIGNALS of standard IEC 60601-1-8. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.3(3)'> alarm_melody : PCA_Requirement[1] {
      doc /* The alarm melody of audible alarms signals shall conform to Table AAA.1 of standard
        * IEC 60601-1-8 for drug or fluid delivery. "C d g" shall be used for medium priority
        * alarms; "C d g - C d" shall be used for high priority alarms; "e c" shall be used for
        * warnings and low priority alarms. (The characters c, d, e, g, C refer to relative musical
        * pitches and C is one octave above c.) */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.3(4)'> harmonic_components : PCA_Requirement[1] {
      doc /* Each tone in the alarm melody shall be composed of a minimum of 4 harmonic components
        * in the range 300 Hz to 4000 Hz comprising an inverted 9th jazz chord. */
      // (IEC 60601-1-8)
    }

    requirement <'R5.4.3(5)'> paused_alarms_reactivate : PCA_Requirement[1] {
      doc /* Temporarily paused alarms shall reactivate alarm pause duration Delta_ap = 10 minutes
        * after inactivation. */
      // the Requirements cite UC6.5
      @Satisfies { steps = UC6::uc6_6 meta SysML::Usage; }
    }

    // 5.4.4 Alarms Networked

    requirement <'R5.4.4(1)'> alarms_in_order : PCA_Requirement[1] {
      doc /* Alarms shall be issued in order of occurrence. */
      @Upholds {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
    }

    requirement <'R5.4.4(2)'> network_loss_reactivates_alarms : PCA_Requirement[1] {
      doc /* If alarms are inactivated or paused through the network interface, they shall be
        * reactivated upon loss of connection to the network. */
      // the Requirements cite EC18
      @Satisfies { steps = UC1::ec18 meta SysML::Usage; }
    }

    // 5.5 Control Panel

    requirement <'R5.5.0(1)'> control_panel_display : PCA_Requirement[1] {
      doc /* The control panel must display currently-programmed patient data, physician's
        * prescription, and current infusion rate. */
      // the Requirements cite G8
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    requirement <'R5.5.0(2)'> start_button : PCA_Requirement[1] {
      doc /* The PCA pump shall have a start button. */
      // the Requirements cite UC1.14 UC7.1
      @Satisfies {
        steps = (UC1::uc1_14 meta SysML::Usage, UC7::s1 meta SysML::Usage,
          UC9::uc9_2 meta SysML::Usage);
      }
    }

    requirement <'R5.5.0(3)'> start_infusion : PCA_Requirement[1] {
      doc /* Upon the clinician's pressing of the start button, start infusion prescribed. */
      // the Requirements cite UC1.14 UC7.1
      @Satisfies { steps = (UC1::uc1_14 meta SysML::Usage, UC7::s1 meta SysML::Usage); }
      require start_button;
    }

    requirement <'R5.5.0(4)'> helpful_messages : PCA_Requirement[1] {
      doc /* The control panel shall display helpful messages. */
      // the Requirements cite G8
      @Satisfies {
        steps = (UC1::uc1_2 meta SysML::Usage, UC1::uc1_12 meta SysML::Usage,
          UC4::uc4_6 meta SysML::Usage, UC8::uc8_2 meta SysML::Usage, UC8::uc8_6 meta SysML::Usage,
          UC9::uc9_1 meta SysML::Usage, UC9::uc9_6 meta SysML::Usage);
      }
    }

    requirement <'R5.5.0(5)'> stop_button : PCA_Requirement[1] {
      doc /* The PCA pump shall have a stop button. */
      // the Requirements cite UC1.16
      @Satisfies {
        steps = (UC1::uc1_16 meta SysML::Usage, UC8::uc8_1 meta SysML::Usage,
          UC8::uc8_5 meta SysML::Usage, UC9::uc9_4 meta SysML::Usage);
      }
    }

    requirement <'R5.5.0(6)'> stop_infusion : PCA_Requirement[1] {
      doc /* Upon the clinician's pressing of the stop button, stop infusion. */
      // the Requirements cite UC1.16
      @Satisfies { steps = UC1::uc1_16 meta SysML::Usage; }
      require stop_button;
      require complete_pump_stroke;
    }

    requirement <'R5.5.0(7)'> clinician_bolus_request : PCA_Requirement[1] {
      doc /* The control panel shall allow clinician bolus request and choice of duration. */
      // the Requirements cite UC3.1
      @Satisfies { steps = (UC3::uc3_1_or_not::uc3_1 meta SysML::Usage, UC3::uc3_2 meta SysML::Usage); }
    }

    requirement <'R5.5.0(9)'> soft_limit_confirmation : PCA_Requirement[1] {
      doc /* Prescriptions that violate the soft limits of the drug in the drug library shall issue
        * a visible and audible warning requiring a soft limit confirmation by the clinician. */
      // the Requirements cite EC2
      @Satisfies { steps = (EC2::ec2_2 meta SysML::Usage, EC2::ec2_4 meta SysML::Usage); }
    }

    requirement <'R5.5.0(10)'> hard_limit : PCA_Requirement[1] {
      doc /* Prescriptions that violate a hard limit of the drug in the drug library shall be
        * rejected with visible and audible indication when confirmation is attempted by the
        * clinician. */
      // the Requirements cite EC3
      @Satisfies { steps = (EC3::s1 meta SysML::Usage, EC3::s2 meta SysML::Usage); }
    }

    requirement <'R5.5.0(11)'> show_alarm : PCA_Requirement[1] {
      doc /* The Control Panel shall show alarm condition as described in Section Alarm Visual. */
      // (IEC 60601-1-8)
      @Satisfies {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
      require visual_alarm_signal;
      require alarm_indicator_appearance;
      require see_alarm_signal;
      require alarm_symbols;
      require inactive_auditory_alarm_symbol;
    }

    requirement <'R5.5.0(12)'> sound_alarm : PCA_Requirement[1] {
      doc /* The Control Panel shall audibly sound alarm condition as described in Section Alarm
        * Audible. */
      // (IEC 60601-1-8)
      @Satisfies {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
      require audible_alarms_signals;
      require auditory_volume;
      require alarm_melody;
      require harmonic_components;
    }

    requirement <'R5.5.0(13)'> stop_silences_alarms : PCA_Requirement[1] {
      doc /* Pressing the stop button silences all alarms and terminates any alarm signal
        * inactivation. */
      // the Requirements cite UC6
      @Satisfies { steps = UC1::uc1_16 meta SysML::Usage; }
    }

    requirement <'R5.5.0(14)'> inactivate_audible_alarms_indefinitely : PCA_Requirement[1] {
      doc /* The Control Panel shall provide means to inactivate audible alarms indefinitely. */
      // the Requirements cite UC6
      @Satisfies { steps = (UC6::uc6_1 meta SysML::Usage, UC6::uc6_3 meta SysML::Usage); }
    }

    requirement <'R5.5.0(15)'> inactivate_audible_alarms_temporarily : PCA_Requirement[1] {
      doc /* The Control Panel shall provide means to inactivate audible alarms temporarily for a
        * predefined period of time. */
      // the Requirements cite UC6.5
      @Satisfies {
        steps = (UC6::uc6_1 meta SysML::Usage, UC6::uc6_3 meta SysML::Usage,
          UC6::uc6_6 meta SysML::Usage);
      }
    }

    requirement <'R5.5.0(16)'> cancel_alarm_signal_inactivation : PCA_Requirement[1] {
      doc /* The Control Panel shall provide means to cancel alarm signal inactivation. */
      // the Requirements cite UC6.5
      @Satisfies { steps = UC6::uc6_5a meta SysML::Usage; }
    }

    requirement <'R5.5.0(17)'> inactive_auditory_alarm_symbol : PCA_Requirement[1] {
      doc /* When auditory alarms are inactive the control panel shall display an inactive auditory
        * alarm symbol from Table D.201 Graphical symbols for ALARM SYSTEMS of standard IEC
        * 60601-1-8. */
      // (IEC 60601-1-8)
      @Satisfies { steps = UC6::uc6_4 meta SysML::Usage; }
    }

    requirement <'R5.5.0(18)'> alert_stop_start_sequence : PCA_Requirement[1] {
      doc /* If the same alert-stop-start sequence occurs 3 or more times in ten minutes, infusion
        * will be stopped, and an audible alarm sounded. */
      // the Requirements cite EC23
      @Satisfies { steps = EC23::s1 meta SysML::Usage; }
    }

    requirement <'R5.5.0(19)'> sound_of_audible_alarm : PCA_Requirement[1] {
      doc /* The Control Panel confirms operation after power-on self-test of ... sound of audible
        * alarm, */
      // the Requirements cite UC1.2 EC17
      @Satisfies { steps = (UC1::uc1_2 meta SysML::Usage, EC17::s1 meta SysML::Usage); }
    }

    requirement <'R5.5.0(20)'> display_of_visual_information : PCA_Requirement[1] {
      doc /* The Control Panel confirms operation after power-on self-test of ... display of visual
        * information, and */
      // the Requirements cite UC1.2
      @Satisfies { steps = UC1::uc1_2 meta SysML::Usage; }
    }

    requirement <'R5.5.0(21)'> tactile_response : PCA_Requirement[1] {
      doc /* The Control Panel confirms operation after power-on self-test of ... tactile response
        * (button press). */
      // the Requirements cite UC1.2 EC17
      @Satisfies { steps = UC1::uc1_2 meta SysML::Usage; }
    }

    requirement <'R5.5.0(22)'> resume_infusion : PCA_Requirement[1] {
      doc /* The PCA pump shall resume prescribed infusion when the Start button is pressed, unless an
        * alarm or warning has stopped it or reduced its rate to KVO. */
      // the Requirements cite UC7, and have no exception:  decided for the maximum drug per hour (EC13)
      // 2026-12-31, and for the others with it.  A KVO rate commanded over the network is not an alarm's
      // (UC5)
      @Satisfies {
        steps = (UC7::s1 meta SysML::Usage, UC7::s2 meta SysML::Usage,
          UC5::uc5_4 meta SysML::Usage, UC5::uc5_5 meta SysML::Usage);
      }
      require start_button;
    }

    requirement <'R5.5.0(23)'> display_infusion_rate : PCA_Requirement[1] {
      doc /* The PCA pump shall display infusion rate currently pumping. */
      // the Requirements cite UC1.15
      @Satisfies { steps = UC4::uc4_6 meta SysML::Usage; }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    // 5.6 Logging

    requirement <'R5.6.0(1)'> event_log : PCA_Requirement[1] {
      doc /* The PCA pump shall maintain an electronic event log to record each action taken by the
        * pump and each event sensed of its environment. */
      // (no UC or EC specific to logging)
      @Satisfies {
        steps = (EC2::ec2_3 meta SysML::Usage, EC2::ec2_5_approved meta SysML::Usage,
          EC2::ec2_5_rejected meta SysML::Usage, EC13::ec13_4 meta SysML::Usage);
      }
      require time_stamp;
      require log_retention;
      require event_log_size;
    }

    requirement <'R5.6.0(2)'> fault_log : PCA_Requirement[1] {
      doc /* The PCA pump shall maintain an electronic fault log to record each fault condition,
        * and the associated alarm and/or alert issued. */
      @Satisfies {
        steps = (EC1::ec1_3 meta SysML::Usage, EC3::s4 meta SysML::Usage, EC4::s3 meta SysML::Usage,
          EC5::s3 meta SysML::Usage, EC6::ec6_3 meta SysML::Usage, EC7::ec7_4 meta SysML::Usage,
          EC8::ec8_3 meta SysML::Usage, EC9::s4 meta SysML::Usage, EC10::s4 meta SysML::Usage,
          EC11::s4 meta SysML::Usage, EC12::s4 meta SysML::Usage, EC13::ec13_4 meta SysML::Usage,
          EC19::s3 meta SysML::Usage, EC20::ec20_4 meta SysML::Usage,
          EC21::ec21_4 meta SysML::Usage);
      }
      require time_stamp;
      require log_retention;
      require fault_log_size;
    }

    requirement <'R5.6.0(3)'> time_stamp : PCA_Requirement[1] {
      doc /* Each log entry shall have a time stamp with its time of occurrence. */
      require real_time_clock;
    }

    requirement <'R5.6.0(4)'> prescription_retention : PCA_Requirement[1] {
      doc /* The patient's prescription shall be retained for at least Delta_data = 96 hours after
        * the PCA pump is turned-off and unplugged. */
      @Upholds { steps = UC1::uc1_19 meta SysML::Usage; }
    }

    requirement <'R5.6.0(5)'> log_retention : PCA_Requirement[1] {
      doc /* Information in event and Fault Logs shall be retained for at least Delta_log = 1000
        * hours after the PCA pump is turned-off and unplugged. */
    }

    requirement <'R5.6.0(6)'> event_log_size : PCA_Requirement[1] {
      doc /* The event log shall record 30 days of typical events before overwriting oldest event
        * records first. */
      // the Requirements do not say how many events are typical:  the design's 1500 records, kept
      // (decided 2026-12-29), take it to be at most 50 a day
    }

    requirement <'R5.6.0(7)'> fault_log_size : PCA_Requirement[1] {
      doc /* The fault log shall record at least 1000 faults before overwriting oldest fault
        * records first. */
    }

    requirement <'R5.6.0(8)'> real_time_clock : PCA_Requirement[1] {
      doc /* A real-time clock must produce timestamps accurate to 10 ms. */
    }

    // 5.7 Network Interface

    requirement <'R5.7.0(1)'> network_operating_status : PCA_Requirement[1] {
      doc /* The Network Interface shall transmit current operating status and infusion rate. */
      @Satisfies { steps = (UC4::uc4_5 meta SysML::Usage, UC5::uc5_6 meta SysML::Usage); }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    requirement <'R5.7.0(2)'> network_alarms : PCA_Requirement[1] {
      doc /* The Network Interface shall transmit events, alarms, and warnings to the network. */
      @Satisfies {
        steps = (EC1::ec1_2 meta SysML::Usage, EC2::ec2_2 meta SysML::Usage,
          EC3::s2 meta SysML::Usage, EC4::s2 meta SysML::Usage, EC5::s2 meta SysML::Usage,
          EC6::ec6_2 meta SysML::Usage, EC7::ec7_2 meta SysML::Usage, EC8::ec8_2 meta SysML::Usage,
          EC9::ec9_2 meta SysML::Usage, EC10::ec10_2_control_panel meta SysML::Usage,
          EC10::ec10_2_clinician_console meta SysML::Usage,
          EC11::ec11_2_control_panel meta SysML::Usage,
          EC11::ec11_2_clinician_console meta SysML::Usage,
          EC12::ec12_2_control_panel meta SysML::Usage,
          EC12::ec12_2_clinician_console meta SysML::Usage, EC13::ec13_2 meta SysML::Usage,
          EC19::s1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage,
          EC21::ec21_2 meta SysML::Usage);
      }
    }

    requirement <'R5.7.0(3)'> network_bolus_duration : PCA_Requirement[1] {
      doc /* The Network Interface shall allow a clinician to set the duration of
        * clinician-requested boluses through a clinician console. */
      // the Requirements cite UC3.1
      @Satisfies { steps = UC3::uc3_1_or_not::uc3_1 meta SysML::Usage; }
    }

    requirement <'R5.7.0(4)'> network_KVO_rate : PCA_Requirement[1] {
      doc /* The PCA pump shall switch to KVO infusion rate when commanded through its Network
        * Interface. */
      // the Requirements cite UC4.4
      @Satisfies { steps = (UC4::uc4_3 meta SysML::Usage, UC4::uc4_4 meta SysML::Usage); }
    }

    // R5.7.0(5), network_resume_infusion, was removed 2026-12-28

    requirement <'R5.7.0(6)'> stand_alone : PCA_Requirement[1] {
      doc /* When the PCA pump is not connected to a network, or the network connection fails, the
        * PCA pump shall operate as a singular, stand-alone device. */
      @Satisfies { steps = UC1::ec18 meta SysML::Usage; }
    }

    requirement <'R5.7.0(7)'> network_inactivate_alarms : PCA_Requirement[1] {
      doc /* The Network Interface may inactivate alarms. */
      // the Requirements cite UC6
      @Satisfies { steps = (UC6::uc6_1 meta SysML::Usage, UC6::uc6_3 meta SysML::Usage); }
    }

    // 5.8 Drug Reservoir

    requirement <'R5.8.0(1)'> drug_reservoir : PCA_Requirement[1] {
      doc /* The drug reservoir holds liquid pain-killer supplied by the hospital pharmacy and
        * loaded into the PCA pump by the clinician. */
      // the Requirements cite UC1.10
      @Satisfies { steps = UC1::uc1_10 meta SysML::Usage; }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
    }

    requirement <'R5.8.0(2)'> reservoir_contents : PCA_Requirement[1] {
      doc /* The drug reservoir shall measure its contents. */
      // the Requirements cite EC20 EC21;  in the design nothing in the reservoir measures them, and
      // Reservoir_Volume_Tracker calculates them (2026-12-30), as EC20's "measured or determined" allows
      @Satisfies { steps = (EC20::ec20_1 meta SysML::Usage, EC21::ec21_1 meta SysML::Usage); }
      require reservoir_tolerance;
    }

    requirement <'R5.8.0(3)'> reservoir_tolerance : PCA_Requirement[1] {
      doc /* The measured drug volume shall be within V_rt = 0.1 ml, plus 1 percent of the drug used
        * since the reservoir was loaded, of the actual drug volume. */
      // V_rt is 1 ml in the Requirements;  narrowed here (2026-12-29), as that is no less than the
      // volumes of the low-reservoir warning, V_lra = 1 ml, and empty-reservoir alarm, V_ers = 0.5 ml;
      // the 1 percent, added 2026-12-30, is the flow sensors' tolerance (R5.1.0(1)), by whose flow the
      // volume is calculated.  Within it the alarm comes before the reservoir is empty if no more than
      // 40 ml is used
      require measure_drug_flow;
    }

    requirement <'R5.8.0(4)'> drug_label : PCA_Requirement[1] {
      doc /* All filled prescriptions (liquid, narcotic pain-killer dispensed by the hospital
        * pharmacy) must be labeled at least visibly with;  Patient name;  Drug code;  Name of
        * drug;  Concentration;  Initial volume of drug;  Basal flow rate;  VTBI;  Minimum time
        * between bolus;  Date prescription filled;  Prescribing physician's name;  Pharmacist
        * name */
      @Upholds { steps = UC1::uc1_7 meta SysML::Usage; }
    }

    requirement <'R5.8.0(5)'> enter_prescription : PCA_Requirement[1] {
      doc /* Prior to, or coincident with, loading the drug reservoir must also enter prescription
        * on the drug container's label using the scanner. */
      // the Requirements cite UC1.7
      @Satisfies { steps = UC1::uc1_7 meta SysML::Usage; }
    }

    requirement <'R5.8.0(6)'> prescription_confirmation : PCA_Requirement[1] {
      doc /* A clinician must personally confirm the prescription is for the patient to be infused.
        * The routine procedures by which clinicians load the drug reservoir must ensure that the
        * prescription filled by the hospital pharmacy is meant for the patient (to be) connected
        * to the PCA pump. (This involves clinicians checking wristbands with names attached to
        * filled prescriptions by the hospital pharmacy. This is a requirement placed by the PCA
        * pump on its environment so that the pump may safely perform the prescription determined
        * by the physician.) */
      // the Requirements cite UC1.7
      @Satisfies { steps = (UC1::uc1_7 meta SysML::Usage, UC1::uc1_8 meta SysML::Usage); }
    }

    requirement <'R5.8.0(8)'> drug_in_library : PCA_Requirement[1] {
      doc /* The drug loaded into the reservoir must also be found in the PCA pump's drug in
        * library. The drug code of the prescription must match the drug code of a drug library
        * entry. */
      // the Requirements cite UC1.9
      @Satisfies { steps = UC1::uc1_9 meta SysML::Usage; }
    }

    requirement <'R5.8.0(9)'> low_reservoir_warning : PCA_Requirement[1] {
      doc /* If the drug volume in the reservoir measures less than V_lra = 1 ml, and an infusion
        * is in progress, a low-reservoir warning shall be issued. */
      // the Requirements cite EC2 by mistake for EC20
      @Satisfies { steps = (EC20::ec20_1 meta SysML::Usage, EC20::ec20_2 meta SysML::Usage); }
      require reservoir_contents;
    }

    requirement <'R5.8.0(10)'> empty_reservoir_alarm : PCA_Requirement[1] {
      doc /* If the drug volume in the reservoir measures less than V_ers = 0.5 ml, and an infusion
        * is in progress, an empty-reservoir alarm shall be issued stopping the pump. */
      // the Requirements cite EC3 by mistake for EC21
      @Satisfies {
        steps = (EC21::ec21_1 meta SysML::Usage, EC21::ec21_2 meta SysML::Usage,
          EC21::ec21_3 meta SysML::Usage);
      }
      require reservoir_contents;
    }

    // 5.9 Drug Library

    requirement <'R5.9.0(1)'> drug_library : PCA_Requirement[1] {
      doc /* The drug library can be thought of as a lookup table that, given a drug name and a
        * location, provides typical and safe limits of different infusion parameters. The drug
        * library shall be determined by the hospital pharmacist, and loaded into the PCA pump via
        * its communication port. */
      @Upholds { steps = UC1::uc1_9 meta SysML::Usage; }
    }

    requirement <'R5.9.0(2)'> drug_library_entry : PCA_Requirement[1] {
      doc /* For each drug that may be infused with a PCA pump, the drug library entry for that
        * drug shall have data elements listed in Table Data Elements of a Drug Library Entry.
        * (This table of elements of drug library entries removes hard and soft limits upon drug
        * concentration from the drug library entries in "PCA Pump Model.doc"; each different
        * concentration of the same drug dispensed by the hospital pharmacy must have its own entry
        * in the drug library.)  Table Data Elements of a Drug Library Entry:
        * Drug Code (unique identifier of the drug and its concentration);
        * Drug Name;
        * Location (context of drug application);
        * Dose Rate Unit (for example milliliters/hour);
        * VTBI Unit (for example milliliter);
        * Amount (the weight of the drug dissolved in the diluent);
        * Concentration (as prescribed);
        * VTBI Lower Soft, Lower Hard, Typical, Upper Soft, Upper Hard;
        * Basal Rate Lower Soft, Lower Hard, Typical, Upper Soft, Upper Hard;
        * Patient Bolus Rate Upper Soft, Upper Hard;
        * Bolus Typical (typical value of bolus volume);
        * Bolus Time Typical (typical duration of clinician commanded bolus). */
      // Patient Bolus Rate is added here (2026-12-29), not in the Requirements' table:  R4.2.0(4)
      // limits the prescribed rate, for which the library had no limit
      @Upholds { steps = UC1::uc1_9 meta SysML::Usage; }
    }

    requirement <'R5.9.0(3)'> drug_library_checking : PCA_Requirement[1] {
      doc /* Before commencing infusion, the values of VTBI, F_basal and the patient's bolus rate
        * are checked against the drug library entry of the drug to be infused. */
      // the patient's bolus rate is added here (2026-12-29), for R4.2.0(4)
      // the Requirements cite UC1.9
      @Satisfies {
        steps = (UC1::uc1_9 meta SysML::Usage, EC2::ec2_1 meta SysML::Usage,
          EC3::s1 meta SysML::Usage);
      }
      require drug_library;
      require drug_library_entry;
      require drug_in_library;
      require unknown_drug;
      require maximum_VTBI;
      require soft_limit_confirmation;
      require hard_limit;
      require drug_library_authentication;
    }

    requirement <'R5.9.0(4)'> unknown_drug : PCA_Requirement[1] {
      doc /* If the drug loaded into the drug reservoir is not present in the drug library, that
        * the drug is unknown is indicated by the user interface, and recorded in the Fault Log.
        * Pump remains stopped. */
      // the Requirements cite UC1.9
      @Satisfies { steps = UC1::uc1_9 meta SysML::Usage; }
    }

    // 5.10 Scanner

    requirement <'R5.10.0(1)'> patients_wristband : PCA_Requirement[1] {
      doc /* The scanner shall read and authenticate information from the patient's wristband. */
      // the Requirements cite UC1.5 UC1.6
      @Satisfies { steps = (UC1::uc1_5 meta SysML::Usage, UC1::uc1_6 meta SysML::Usage); }
    }

    requirement <'R5.10.0(2)'> clinicians_badge : PCA_Requirement[1] {
      doc /* The scanner shall read and authenticate information from the clinician's badge. */
      // the Requirements cite UC1.3 UC1.4
      @Satisfies {
        steps = (UC1::uc1_3 meta SysML::Usage, UC1::uc1_4 meta SysML::Usage,
          UC3::s1 meta SysML::Usage, UC3::s2 meta SysML::Usage);
      }
    }

    requirement <'R5.10.0(3)'> drugs_package_label : PCA_Requirement[1] {
      doc /* The scanner shall read and authenticate information from the drug's package label. */
      // the Requirements cite UC1.7 UC1.8
      @Satisfies {
        steps = (UC1::uc1_7 meta SysML::Usage, UC1::uc1_8 meta SysML::Usage,
          UC8::s4 meta SysML::Usage);
      }
    }

    // 6.1 Safety Architecture

    requirement <'R6.1.0(1)'> safety_architecture : PCA_Requirement[1] {
      doc /* The PCA pump shall implement a safety architecture that separates normal operation
        * from fault detection and response. */
      // (reference to Safety Architecture paper)
    }

    // 6.2 Anomaly Detection and Response

    requirement <'R6.2.0(1)'> complete_pump_stroke : PCA_Requirement[1] {
      doc /* When the stop button is pressed, the current pump stroke shall be completed prior to
        * stopping the pump. */
      // (applicable to metering pumps, https://en.wikipedia.org/wiki/Metering_pump)
      @Satisfies { steps = UC1::uc1_16 meta SysML::Usage; }
    }

    requirement <'R6.2.0(2)'> continuous_reverse_delivery : PCA_Requirement[1] {
      doc /* During normal use and/or single fault condition of the equipment, continuous reverse
        * delivery shall not be possible. */
      // (IEC 60601-2-24)
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require reverse_flow;
    }

    requirement <'R6.2.0(3)'> air_in_line_alarm : PCA_Requirement[1] {
      doc /* An air-in-line alarm shall be triggered by the pump if detectable air bubbles are
        * infused into the patient. (Detecting the smallest-possible air bubble is a goal, not a
        * requirement.) */
      // the Requirements cite EC12
      @Satisfies { steps = (EC12::ec12_1 meta SysML::Usage, EC12::s3 meta SysML::Usage); }
      require detect_air_in_line_embolism;
    }

    requirement <'R6.2.0(4)'> upstream_occlusion_alarm : PCA_Requirement[1] {
      doc /* An upstream occlusion alarm shall be triggered when the pump senses an upstream (drug
        * reservoir side) occlusion exceeding P_uo = 1 psi. */
      // the Requirements cite EC11
      @Satisfies { steps = EC11::ec11_1 meta SysML::Usage; }
      require detect_upstream_occlusion;
    }

    requirement <'R6.2.0(5)'> downstream_occlusion_alarm : PCA_Requirement[1] {
      doc /* A downstream occlusion alarm shall be triggered if the pump senses a downstream
        * (patient side) occlusion exceeding P_do = 10 psi. */
      // the Requirements cite EC10
      @Satisfies { steps = EC10::ec10_1 meta SysML::Usage; }
      require detect_downstream_occlusion;
    }

    requirement <'R6.2.0(6)'> occlusion_alarm : PCA_Requirement[1] {
      doc /* When an occlusion alarm occurs, the pump shall be stopped immediately without
        * completing the current pump stroke. (If the mechanical pump chosen has a pump stroke.) */
      // the Requirements cite EC10 EC11
      @Satisfies { steps = (EC10::s3 meta SysML::Usage, EC11::s3 meta SysML::Usage); }
    }

    requirement <'R6.2.0(7)'> empty_reservoir_completes_stroke : PCA_Requirement[1] {
      doc /* When an empty-reservoir alarm occurs, the current pump stroke shall be completed prior
        * to stopping the pump. (If the mechanical pump chosen has a pump stroke.) */
      // the Requirements cite EC21
      @Satisfies { steps = EC21::ec21_3 meta SysML::Usage; }
    }

    requirement <'R6.2.0(8)'> open_door_alarm : PCA_Requirement[1] {
      doc /* An open door alarm shall be triggered when the reservoir door is opened while the pump
        * is not stopped. */
      // the Requirements cite EC23b by mistake for EC22b
      @Satisfies { steps = EC22::sb meta SysML::Usage; }
    }

    // 6.3 Power Supply

    requirement <'R6.3.0(1)'> battery_backup : PCA_Requirement[1] {
      doc /* The PCA pump shall continue to infuse for 10 minutes during interruption of mains
        * electricity supply using battery backup, either continuously or spread over an hour.
        * (Five minutes to recharge per minute using battery.) */
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require remaining_battery_minutes;
      require low_battery_warning;
    }

    requirement <'R6.3.0(2)'> remaining_battery_minutes : PCA_Requirement[1] {
      doc /* The user interface must show that the PCA pump is working on battery backup, and an
        * estimate of the number of minutes of battery-powered infusion remain. */
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require remaining_battery_accuracy;
    }

    requirement <'R6.3.0(3)'> remaining_battery_accuracy : PCA_Requirement[1] {
      doc /* The estimate of remaining battery energy must be accurate to within X_btty = 25
        * percent. */
    }

    requirement <'R6.3.0(4)'> low_battery_warning : PCA_Requirement[1] {
      doc /* If the estimated battery life remaining is less than Delta_lba = 3 minutes, the pump
        * shall issue a low-battery warning. */
    }

    requirement <'R6.3.0(5)'> battery_failure_alarm : PCA_Requirement[1] {
      doc /* The PCA pump shall detect battery failure and issue a battery failure alarm. */
      @Satisfies { steps = EC5::s1 meta SysML::Usage; }
    }

    requirement <'R6.3.0(6)'> voltage_out_of_range_warning : PCA_Requirement[1] {
      doc /* The PCA pump shall detect power supply voltage out-of-range, issue a voltage
        * out-of-range warning, and switch to battery backup when out-of-range. */
      @Satisfies { steps = EC5::s1 meta SysML::Usage; }
    }

    requirement <'R6.3.0(7)'> leakage_current : PCA_Requirement[1] {
      doc /* The PCA pump must not leak current greater than 150 microA. */
      // (UL 60601-1 for Class II device in patient-care area)
    }

    requirement <'R6.3.0(8)'> component_failure : PCA_Requirement[1] {
      doc /* Component failure must not harm patient (beyond stopping function). */
    }

    requirement <'R6.3.0(9)'> electromagnetically_compatible : PCA_Requirement[1] {
      doc /* The PCA pump must be electromagnetically compatible according to IEC 60601-1-2 (2001)
        * Medical Electrical Equipment, Part 1: General Requirements for Safety, 2. Collateral
        * Standard: Electromagnetic Compatibility - Requirements and Tests. */
      // (IEC 60601-1-2)
    }

    requirement <'R6.3.0(10)'> electrostatic_discharge : PCA_Requirement[1] {
      doc /* The PCA pump must withstand electrostatic discharge. */
    }

    requirement <'R6.3.0(11)'> filter_power_interference : PCA_Requirement[1] {
      doc /* The PCA pump must filter power interference from mains. */
    }

    // 6.4 Diagnostics and Fail-Stop

    requirement <'R6.4.0(1)'> power_on_self_test : PCA_Requirement[1] {
      doc /* The PCA pump shall perform a power-on self-test (POST) to assure system integrity
        * after being turned on, yet before any infusion begins. Failure of POST shall raise a POST
        * alarm, stop pump, record it in the Fault Log, and display the reason for failure on the
        * user interface. */
      // the Requirements cite EC4
      @Satisfies {
        steps = (UC1::uc1_1 meta SysML::Usage, EC4::s1 meta SysML::Usage, EC4::s2 meta SysML::Usage,
          EC4::s3 meta SysML::Usage, EC4::s4 meta SysML::Usage);
      }
    }

    requirement <'R6.4.0(2)'> periodic_self_tests : PCA_Requirement[1] {
      doc /* The PCA pump shall perform periodic self-tests to assure system integrity during long
        * periods of use. Failure of a self-test shall raise a self-test alarm, stop pump, record
        * it in the Fault Log, and display the reason for failure on the user interface. */
      // the Requirements cite EC22c
      @Satisfies { steps = EC22::sc meta SysML::Usage; }
    }

    requirement <'R6.4.0(3)'> continuous_fault_detection : PCA_Requirement[1] {
      doc /* The PCA pump shall have continuous fault-detection and masking. Hardware monitors of
        * thread heartbeat, memory error correction codes are examples. */
      // the Requirements cite EC22d
      @Satisfies { steps = EC22::sd meta SysML::Usage; }
      require single_event_upsets;
      require masked_faults;
      require hardware_detected_faults;
      require hardware_fault_indicator;
    }

    requirement <'R6.4.0(4)'> single_event_upsets : PCA_Requirement[1] {
      doc /* Occurrence of unavoidable single-event upsets caused by cosmic-ray-induced high- and
        * thermal-energy neutrons must be either masked, or detected to fail-stop. */
      // the Requirements cite EC22d
      @Satisfies { steps = EC22::sd meta SysML::Usage; }
    }

    requirement <'R6.4.0(5)'> masked_faults : PCA_Requirement[1] {
      doc /* Successfully masked faults shall be recorded in the Fault Log, but not raise an
        * alarm. */
      // the Requirements cite EC22e
      @Satisfies { steps = EC22::se meta SysML::Usage; }
    }

    requirement <'R6.4.0(6)'> hardware_detected_faults : PCA_Requirement[1] {
      doc /* All unmasked hardware-detected faults shall stop the pump, illuminate the hardware
        * fault indicator, and be recorded in the Fault Log, by hardware alone. Threads cannot be
        * assumed to be operating, so no alarm is required. */
      // the Requirements cite EC22;  they ask for a fault alarm, and the reason displayed on the user
      // interface (reworded, decided 2026-12-30), so EC5.2, alarm sounded and displayed, isn't its
      @Satisfies {
        steps = (EC5::s1 meta SysML::Usage, EC5::s3 meta SysML::Usage, EC5::s4 meta SysML::Usage);
      }
    }

    requirement <'R6.4.0(7)'> hardware_fault_indicator : PCA_Requirement[1] {
      doc /* Unmasked hardware-detected faults, whether or not they prevent operation of the Control
        * Panel, shall illuminate a hardware fault indicator (light-emitting diode). */
      // the Requirements cite EC22f;  they say only faults that prevent operation of the Control
      // Panel (reworded, decided 2026-12-30)
      @Satisfies { steps = (EC22::sf meta SysML::Usage, EC5::s1 meta SysML::Usage); }
    }

    // 6.5 Tamper-Resistant Door

    requirement <'R6.5.0(1)'> tamper_resistant_door : PCA_Requirement[1] {
      doc /* Because the drugs used for analgesia are often narcotic, requiring Drug Enforcement
        * Agency (DEA) tracking if used in the United States, the drug reservoir and means to
        * change prescriptions during infusion must be inhibited with a locked, tamper-resistant
        * door. */
      @Satisfies { steps = UC1::uc1_10 meta SysML::Usage; }
      @Upholds { steps = UC1::uc1_15 meta SysML::Usage; }
      require door_closed_and_locked;
      require door_key;
      require pump_case;
      require open_door_alarm;
    }

    requirement <'R6.5.0(2)'> door_closed_and_locked : PCA_Requirement[1] {
      doc /* Before infusion, the door must be closed and locked. */
      // the Requirements cite UC1.10
      @Satisfies { steps = UC1::uc1_10 meta SysML::Usage; }
    }

    requirement <'R6.5.0(3)'> door_key : PCA_Requirement[1] {
      doc /* Hospital procedures must endow the attending clinician access to the door key, yet
        * prevent other persons' access. Key-handling processes are beyond the scope of these
        * requirements, but much depends on the attending clinician: it's the right drug, in the
        * right patient, with the right prescription from a physician authorized to prescribe
        * narcotics for those suffering great pain. */
      @Upholds {
        steps = (UC1::uc1_10 meta SysML::Usage, UC1::s18 meta SysML::Usage,
          UC8::uc8_3_remove meta SysML::Usage);
      }
    }

    requirement <'R6.5.0(4)'> pump_case : PCA_Requirement[1] {
      doc /* The PCA pump case must be at least difficult to breech as its tamper-resistant door.
        * Breaking the case shall not be easier to access the drug reservoir than breeching the
        * door. */
    }

    // 6.6 Biocompatibility

    requirement <'R6.6.0(1)'> biocompatible : PCA_Requirement[1] {
      doc /* All materials that contact fluid shall be biocompatible. */
    }

    requirement <'R6.6.0(2)'> cleaned_and_disinfected : PCA_Requirement[1] {
      doc /* The PCA pump shall be cleaned and disinfected after use. */
    }

    // 6.7 Mechanical

    requirement <'R6.7.0(1)'> minimize_drug_leakage : PCA_Requirement[1] {
      doc /* The PCA pump shall minimize drug leakage. */
    }

    // 7.1 Authentication

    requirement <'R7.1.0(1)'> clinician_authentication : PCA_Requirement[1] {
      doc /* Clinicians authorization to operate the PCA pump must be authenticated. */
      // the Requirements cite UC1.4
      @Satisfies {
        steps = (UC1::uc1_4 meta SysML::Usage, UC3::s2 meta SysML::Usage,
          EC14::s1 meta SysML::Usage);
      }
      require clinicians_badge;
    }

    requirement <'R7.1.0(2)'> patient_authentication : PCA_Requirement[1] {
      doc /* Patient's identity and admittance to the hospital must be authenticated. */
      // the Requirements cite UC1.6
      @Satisfies { steps = (UC1::uc1_6 meta SysML::Usage, EC15::s1 meta SysML::Usage); }
      require patients_wristband;
    }

    requirement <'R7.1.0(3)'> prescription_authentication : PCA_Requirement[1] {
      doc /* Drug container must have a valid prescription for the particular patient to be infused
        * by the PCA pump. */
      // the Requirements cite UC1.8
      @Satisfies { steps = (UC1::uc1_8 meta SysML::Usage, EC16::s1 meta SysML::Usage); }
      require drugs_package_label;
      require prescription_confirmation;
    }

    requirement <'R7.1.0(4)'> drug_library_authentication : PCA_Requirement[1] {
      doc /* Drug library information shall be authenticated before it is accepted. */
      @Satisfies { steps = EC19::s1 meta SysML::Usage; }
      @Upholds { steps = UC1::uc1_9 meta SysML::Usage; }
    }

    // 7.2 Confidentiality

    requirement <'R7.2.0(1)'> confidentiality : PCA_Requirement[1] {
      doc /* Patient information must be restricted to those providing care for the patient, and
        * the patient. */
    }

    // 7.3 Provisioning

    requirement <'R7.3.0(1)'> provisioning_jack : PCA_Requirement[1] {
      doc /* Provisioning of initial security keys which form a root of trust must require physical
        * connection to a jack distinct from normal operation. */
      require protected_jack;
    }

    requirement <'R7.3.0(2)'> protected_jack : PCA_Requirement[1] {
      doc /* The provisioning jack must be physically inaccessible, except to authorized technical
        * personnel. */
    }

    requirement <'R7.3.0(3)'> provisioning_channel_disjointness : PCA_Requirement[1] {
      doc /* Provisioning (or re-provisioning) shall not be possible through a network. */
    }

    requirement <'R7.3.0(4)'> provisioning_unitarily : PCA_Requirement[1] {
      doc /* Provisioning shall be a single, unitary block-transfer. */
    }

    // Added (2026-12-29):  not in the Requirements as requirements, but in their use cases, exception
    // cases or alarm table

    requirement <'RA(1)'> prime_pump : PCA_Requirement[1] {
      doc /* After the prescription is approved and the infusion tube is attached, and before the
        * needle is inserted, the pump shall pump drug through the tube and needle, from the
        * clinician's pressing of the start button until the clinician presses the stop button, to
        * expel any residual air. */
      // from UC9
      @Satisfies {
        steps = (UC9::uc9_2 meta SysML::Usage, UC9::uc9_3 meta SysML::Usage,
          UC9::uc9_4 meta SysML::Usage, UC9::uc9_5 meta SysML::Usage);
      }
      require priming_failure_alarm;
    }

    requirement <'RA(2)'> priming_failure_alarm : PCA_Requirement[1] {
      doc /* If the stop button is not pressed within Delta_prime = 6 seconds of the start of
        * priming, the pump shall stop pumping, issue a priming failure alarm, record it in the
        * Fault Log, and not infuse. */
      // from EC6;  the 6 seconds are the design's (iPCA_Properties::Prime_Time), to be validated.
      // The alarm table has no priority for it;  the design makes it a warning, so LOW
      @Satisfies {
        steps = (EC6::ec6_1 meta SysML::Usage, EC6::ec6_2 meta SysML::Usage,
          EC6::ec6_3 meta SysML::Usage, EC6::ec6_4 meta SysML::Usage);
      }
    }

    requirement <'RA(3)'> flush_pump : PCA_Requirement[1] {
      doc /* After infusion is stopped, the needle and infusion tube are removed, and flushing
        * liquid replaces the drug in the reservoir, the pump shall pump the flushing liquid from
        * the clinician's pressing of the flush button until the clinician presses the stop
        * button. */
      // from UC8.  It gives no rate:  flushing is at the prime rate (iPCA_Properties::Prime_Rate)
      @Satisfies {
        steps = (UC8::uc8_4 meta SysML::Usage, UC8::uc8_5 meta SysML::Usage);
      }
    }

    requirement <'RA(4)'> inactivity_timeout : PCA_Requirement[1] {
      doc /* If the clinician, once authenticated, does nothing for Delta_to = 3 minutes before
        * infusion starts, or before a clinician-requested bolus commences, the pump shall issue a
        * long pause warning, display "inactivity timeout" for Delta_dt = 3 seconds, and require new
        * clinician authentication.  Before infusion starts, once the clinician is authenticated
        * again, the pump shall ask again for the step that was awaited, and disregard what was done
        * meanwhile. */
      // from EC24, whose summary is "long pause after authentication":  the alarm table's long pause
      // warning (R5.4.1(2):  LOW, KVO) is this timeout's, so a bolus not begun in time takes the pump
      // to the KVO rate (both decided 2026-12-29);  before infusion starts nothing is pumped, and the
      // rate stays off.  The last sentence was added 2026-12-30
      @Satisfies {
        steps = (EC24::s1 meta SysML::Usage, EC24::s2 meta SysML::Usage, EC24::s3 meta SysML::Usage,
          EC24::s4 meta SysML::Usage, EC24::s4_failed meta SysML::Usage, EC24::s5 meta SysML::Usage,
          EC24::s6 meta SysML::Usage);
      }
    }

    requirement <'RA(5)'> power_supply_failure_alarm : PCA_Requirement[1] {
      doc /* The PCA pump shall detect failure of its power supply and issue a power supply failure
        * alarm. */
      // from the alarm table (R5.4.1(2):  LOW, special pump rate, R5.4.1(3)'s) and EC22a
      @Satisfies { steps = EC22::sa meta SysML::Usage; }
    }

    requirement <'RA(6)'> battery_backup_warning : PCA_Requirement[1] {
      doc /* While the battery supplies the pump, it shall issue a battery-backup warning, and
        * infuse at its previous rate. */
      // from the alarm table (R5.4.1(2):  LOW, previous pump rate)
    }

    requirement <'RA(7)'> badge_scan_timeout : PCA_Requirement[1] {
      doc /* If no badge is scanned within Delta_bs = 1 minute of being asked for, the pump shall
        * ask to scan the badge or check the scanner, and scan again. */
      // added 2026-12-30:  EC24 follows the clinician's authentication, so it does not find a scanner
      // that has not worked since the pump was turned on.  The minute is a design choice, the one the
      // BLESS annex had, to be validated
      @Satisfies {
        steps = (UC1::uc1_3_timer meta SysML::Usage, UC1::uc1_3_rescan meta SysML::Usage,
          EC24::badge_scan_timer meta SysML::Usage, EC24::s3_rescan meta SysML::Usage);
      }
    }
  }

  // the requirements' allocation to the architecture (Requirements 9, Functional Architecture)

  part def Requirement_Allocation {
    doc /* each requirement allocated to the components of the PCA pump that meet it */
    ref part pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    ref requirement reqs : Open_PCA_Pump_Requirements {
      doc /* that pump's requirements */
      subject :>> pump = Requirement_Allocation::pump;
    }

    // the Requirements' allocations (9 Functional Architecture)

    // drug library thread
    allocate reqs.drug_in_library to pump.func.operation_subsystem.operation_process.drug_library;
    allocate reqs.drug_library to pump.func.operation_subsystem.operation_process.drug_library;
    allocate reqs.drug_library_entry to
      pump.func.operation_subsystem.operation_process.drug_library;
    allocate reqs.drug_library_checking to
      pump.func.operation_subsystem.operation_process.drug_library;
    allocate reqs.unknown_drug to pump.func.operation_subsystem.operation_process.drug_library;

    // event logger thread
    allocate reqs.event_log to pump.func.operation_subsystem.operation_process.event_logger;
    allocate reqs.time_stamp to pump.func.operation_subsystem.operation_process.event_logger;
    allocate reqs.log_retention to pump.func.operation_subsystem.operation_process.event_logger;
    allocate reqs.event_log_size to pump.func.operation_subsystem.operation_process.event_logger;

    // rate controller thread
    allocate reqs.basal_flow_rate to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.minimum_KVO_flow_rate to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.patient_requested_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.alarm_stops_basal_rate to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.alarm_stops_patient_requested_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.clinician_requested_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.patient_requested_bolus_takes_precedence to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.alarm_halts_clinician_requested_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.clinician_bolus_max_dose_warning to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.halt_pumping to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.start_infusion to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.stop_infusion to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.door_closed_and_locked to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;

    // prescription checker thread
    allocate reqs.maximum_VTBI to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.maximum_clinician_chosen_duration to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.minimum_clinician_chosen_duration to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.device_parameters to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.hard_limit to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.prescription_confirmation to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.soft_limit_confirmation to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.prescription_retention to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;

    // max drug per hour thread
    allocate reqs.patient_bolus_max_dose_warning to
      pump.func.operation_subsystem.operation_process.operation_threads.max_drug_watcher;

    // patient bolus checker
    allocate reqs.minimum_time_between_patient_requested_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.patient_bolus_checker;

    // scanner
    allocate reqs.basal_flow_rate to pump.func.operation_subsystem.scanner;
    allocate reqs.device_parameters to pump.func.operation_subsystem.scanner;
    allocate reqs.enter_prescription to pump.func.operation_subsystem.scanner;
    allocate reqs.patients_wristband to pump.func.operation_subsystem.scanner;
    allocate reqs.clinicians_badge to pump.func.operation_subsystem.scanner;
    allocate reqs.drugs_package_label to pump.func.operation_subsystem.scanner;

    // safety subsystem
    allocate reqs.safety_architecture to pump.func.safety_subsystem;

    // failure led
    allocate reqs.hardware_fault_indicator to pump.func.safety_subsystem.led;
    allocate reqs.hardware_detected_faults to pump.func.safety_subsystem.led;

    // error detector
    allocate reqs.power_on_self_test to pump.func.safety_subsystem.error_detect;
    allocate reqs.periodic_self_tests to pump.func.safety_subsystem.error_detect;
    allocate reqs.continuous_fault_detection to pump.func.safety_subsystem.error_detect;
    allocate reqs.single_event_upsets to pump.func.safety_subsystem.error_detect;

    // fault logger
    allocate reqs.fault_log to pump.func.safety_subsystem.fault_log;
    allocate reqs.time_stamp to pump.func.safety_subsystem.fault_log;
    allocate reqs.log_retention to pump.func.safety_subsystem.fault_log;
    allocate reqs.masked_faults to pump.func.safety_subsystem.fault_log;
    allocate reqs.hardware_detected_faults to pump.func.safety_subsystem.fault_log;
    allocate reqs.fault_log_size to pump.func.safety_subsystem.fault_log;
    allocate reqs.real_time_clock to pump.func.safety_subsystem.fault_log;

    // alarm thread
    allocate reqs.issue_alarms_and_warnings to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.basal_over_infusion_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.basal_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.bolus_over_infusion_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.bolus_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.square_bolus_over_infusion_alarm to
      pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.square_bolus_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.pump_overheated_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.alarm_priority to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.alarm_pump_rate to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.hard_limit to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.soft_limit_confirmation to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.air_in_line_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.upstream_occlusion_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.downstream_occlusion_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.occlusion_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.empty_reservoir_completes_stroke to
      pump.func.safety_subsystem.alarm_process.alarm_thr;

    // flow rate checker
    allocate reqs.basal_over_infusion_alarm to pump.func.safety_subsystem.alarm_process.flow_rate;
    allocate reqs.basal_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.flow_rate;
    allocate reqs.bolus_over_infusion_alarm to pump.func.safety_subsystem.alarm_process.flow_rate;
    allocate reqs.bolus_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.flow_rate;
    allocate reqs.square_bolus_over_infusion_alarm to
      pump.func.safety_subsystem.alarm_process.flow_rate;
    allocate reqs.square_bolus_under_infusion_warning to
      pump.func.safety_subsystem.alarm_process.flow_rate;

    // power supply
    allocate reqs.voltage_out_of_range_warning to pump.func.power_subsystem.vcc;

    // battery
    allocate reqs.battery_backup to pump.func.power_subsystem.btty;

    // power control
    allocate reqs.power_and_battery_failure to pump.func.power_subsystem.pwr;
    allocate reqs.remaining_battery_minutes to pump.func.power_subsystem.pwr;
    allocate reqs.remaining_battery_accuracy to pump.func.power_subsystem.pwr;
    allocate reqs.low_battery_warning to pump.func.power_subsystem.pwr;
    allocate reqs.battery_failure_alarm to pump.func.power_subsystem.pwr;
    allocate reqs.voltage_out_of_range_warning to pump.func.power_subsystem.pwr;

    // fluid subsystem
    allocate reqs.biocompatible to pump.func.sensors_actuators;

    // patient button
    allocate reqs.patient_requested_bolus to pump.func.sensors_actuators.button;

    // pump
    allocate reqs.basal_infusion_flow_range to pump.func.sensors_actuators.pump;
    allocate reqs.basal_infusion_flow_tolerance to pump.func.sensors_actuators.pump;
    allocate reqs.pump_drug to pump.func.sensors_actuators.pump;
    allocate reqs.halt_pumping to pump.func.sensors_actuators.pump;
    allocate reqs.pump_overheated_alarm to pump.func.sensors_actuators.pump;
    allocate reqs.complete_pump_stroke to pump.func.sensors_actuators.pump;
    allocate reqs.continuous_reverse_delivery to pump.func.sensors_actuators.pump;
    allocate reqs.occlusion_alarm to pump.func.sensors_actuators.pump;
    allocate reqs.reverse_flow to pump.func.sensors_actuators.pump;

    // upstream monitor
    allocate reqs.measure_drug_flow to pump.func.sensors_actuators.upstream;
    allocate reqs.detect_upstream_occlusion to pump.func.sensors_actuators.upstream;

    // downstream monitor
    allocate reqs.measure_drug_flow to pump.func.sensors_actuators.downstream;
    allocate reqs.detect_downstream_occlusion to pump.func.sensors_actuators.downstream;
    allocate reqs.detect_air_in_line_embolism to pump.func.sensors_actuators.downstream;

    // drug reservoir
    allocate reqs.drug_reservoir to pump.func.sensors_actuators.reservoir;
    // (the Requirements allocate its contents' to it too;  here to what calculates them, 2026-12-30)
    allocate reqs.reservoir_contents to
      pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
    allocate reqs.reservoir_tolerance to
      pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
    allocate reqs.low_reservoir_warning to
      pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
    allocate reqs.empty_reservoir_alarm to
      pump.func.operation_subsystem.operation_process.operation_threads.reservoir_tracker;
    allocate reqs.tamper_resistant_door to pump.func.sensors_actuators.reservoir;
    allocate reqs.door_key to pump.func.sensors_actuators.reservoir;
    allocate reqs.pump_case to pump.func.sensors_actuators.reservoir;
    allocate reqs.open_door_alarm to pump.func.sensors_actuators.reservoir;

    // network thread
    allocate reqs.network_operating_status to
      pump.func.communication_subsystem.network_controller.nit;
    allocate reqs.network_alarms to pump.func.communication_subsystem.network_controller.nit;
    allocate reqs.network_bolus_duration to
      pump.func.communication_subsystem.network_controller.nit;
    allocate reqs.network_KVO_rate to pump.func.communication_subsystem.network_controller.nit;
    allocate reqs.stand_alone to pump.func.communication_subsystem.network_controller.nit;
    allocate reqs.network_inactivate_alarms to
      pump.func.communication_subsystem.network_controller.nit;

    // network bus adaptor
    allocate reqs.issue_alarms_and_warnings to pump.func.communication_subsystem.nic;
    allocate reqs.network_operating_status to pump.func.communication_subsystem.nic;
    allocate reqs.network_alarms to pump.func.communication_subsystem.nic;
    allocate reqs.network_bolus_duration to pump.func.communication_subsystem.nic;
    allocate reqs.network_KVO_rate to pump.func.communication_subsystem.nic;
    allocate reqs.provisioning_channel_disjointness to pump.func.communication_subsystem.nic;

    // maintenance processor
    allocate reqs.provisioning_jack to pump.func.communication_subsystem.maintenance_processor;
    allocate reqs.protected_jack to pump.func.communication_subsystem.maintenance_processor;

    // security subsystem
    allocate reqs.clinician_authentication to pump.func.security_subsystem;
    allocate reqs.patient_authentication to pump.func.security_subsystem;
    allocate reqs.prescription_authentication to pump.func.security_subsystem;
    allocate reqs.drug_library_authentication to pump.func.security_subsystem;
    allocate reqs.confidentiality to pump.func.security_subsystem;
    allocate reqs.provisioning_channel_disjointness to pump.func.security_subsystem;
    allocate reqs.provisioning_unitarily to pump.func.security_subsystem;

    // security thread
    allocate reqs.clinician_authentication to
      pump.func.security_subsystem.security_process.controller;
    allocate reqs.patient_authentication to
      pump.func.security_subsystem.security_process.controller;
    allocate reqs.prescription_authentication to
      pump.func.security_subsystem.security_process.controller;
    allocate reqs.drug_library_authentication to
      pump.func.security_subsystem.security_process.controller;

    // control panel
    allocate reqs.issue_alarms_and_warnings to pump.func.gui_subsystem;
    allocate reqs.visual_alarm_signal to pump.func.gui_subsystem;
    allocate reqs.alarm_indicator_appearance to pump.func.gui_subsystem;
    allocate reqs.see_alarm_signal to pump.func.gui_subsystem;
    allocate reqs.alarm_symbols to pump.func.gui_subsystem;
    allocate reqs.audible_alarms_signals to pump.func.gui_subsystem;
    allocate reqs.auditory_volume to pump.func.gui_subsystem;
    allocate reqs.alarm_melody to pump.func.gui_subsystem;
    allocate reqs.harmonic_components to pump.func.gui_subsystem;
    allocate reqs.control_panel_display to pump.func.gui_subsystem;
    allocate reqs.start_button to pump.func.gui_subsystem;
    allocate reqs.stop_button to pump.func.gui_subsystem;
    allocate reqs.clinician_bolus_request to pump.func.gui_subsystem;
    allocate reqs.prescription_confirmation to pump.func.gui_subsystem;
    allocate reqs.soft_limit_confirmation to pump.func.gui_subsystem;
    allocate reqs.show_alarm to pump.func.gui_subsystem;
    allocate reqs.sound_alarm to pump.func.gui_subsystem;
    allocate reqs.stop_silences_alarms to pump.func.gui_subsystem;
    allocate reqs.inactivate_audible_alarms_indefinitely to pump.func.gui_subsystem;
    allocate reqs.inactivate_audible_alarms_temporarily to pump.func.gui_subsystem;
    allocate reqs.cancel_alarm_signal_inactivation to pump.func.gui_subsystem;
    allocate reqs.inactive_auditory_alarm_symbol to pump.func.gui_subsystem;
    allocate reqs.alert_stop_start_sequence to pump.func.gui_subsystem;
    allocate reqs.sound_of_audible_alarm to pump.func.gui_subsystem;
    allocate reqs.display_of_visual_information to pump.func.gui_subsystem;
    allocate reqs.tactile_response to pump.func.gui_subsystem;
    allocate reqs.resume_infusion to pump.func.gui_subsystem;
    allocate reqs.display_infusion_rate to pump.func.gui_subsystem;
    allocate reqs.hard_limit to pump.func.gui_subsystem;

    // allocations the Requirements leave out

    // rate controller thread
    allocate reqs.patient_bolus_VTBI to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.square_bolus to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;

    // boss thread
    allocate reqs.start_infusion to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.stop_infusion to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.resume_infusion to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;

    // alarm thread
    allocate reqs.alarms_in_order to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.open_door_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.voltage_out_of_range_warning to
      pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.power_and_battery_failure to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.unknown_drug to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.fault_log to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.stop_silences_alarms to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.empty_reservoir_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.low_reservoir_warning to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.alert_stop_start_sequence to pump.func.safety_subsystem.alarm_process.alarm_thr;

    // alert sequence watcher
    allocate reqs.alert_stop_start_sequence to pump.func.safety_subsystem.alarm_process.sequences;

    // alarm signal thread
    allocate reqs.paused_alarms_reactivate to pump.func.safety_subsystem.alarm_process.signals;
    allocate reqs.network_loss_reactivates_alarms to
      pump.func.safety_subsystem.alarm_process.signals;
    allocate reqs.stop_silences_alarms to pump.func.safety_subsystem.alarm_process.signals;
    allocate reqs.inactivate_audible_alarms_indefinitely to
      pump.func.safety_subsystem.alarm_process.signals;
    allocate reqs.inactivate_audible_alarms_temporarily to
      pump.func.safety_subsystem.alarm_process.signals;
    allocate reqs.cancel_alarm_signal_inactivation to
      pump.func.safety_subsystem.alarm_process.signals;

    // network thread
    allocate reqs.network_loss_reactivates_alarms to
      pump.func.communication_subsystem.network_controller.nit;

    // control panel
    allocate reqs.helpful_messages to pump.func.gui_subsystem;
    allocate reqs.remaining_battery_minutes to pump.func.gui_subsystem;

    // fluid subsystem
    allocate reqs.minimize_drug_leakage to pump.func.sensors_actuators;

    // security subsystem
    allocate reqs.protected_jack to pump.func.security_subsystem;

    // error detector
    allocate reqs.hardware_detected_faults to pump.func.safety_subsystem.error_detect;

    // the added requirements, RA(1) .. RA(6)
    allocate reqs.prime_pump to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.prime_pump to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.prime_pump to pump.func.sensors_actuators.pump;
    allocate reqs.priming_failure_alarm to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.priming_failure_alarm to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.priming_failure_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.flush_pump to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.flush_pump to
      pump.func.operation_subsystem.operation_process.operation_threads.rate_controller;
    allocate reqs.flush_pump to pump.func.gui_subsystem;
    allocate reqs.flush_pump to pump.func.sensors_actuators.pump;
    allocate reqs.inactivity_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.inactivity_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.bolus_authorizer;
    allocate reqs.inactivity_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.reauthenticator;
    allocate reqs.inactivity_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
    allocate reqs.badge_scan_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.boss;
    allocate reqs.badge_scan_timeout to
      pump.func.operation_subsystem.operation_process.operation_threads.reauthenticator;
    allocate reqs.badge_scan_timeout to pump.func.gui_subsystem;
    allocate reqs.inactivity_timeout to pump.func.gui_subsystem;
    allocate reqs.inactivity_timeout to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.power_supply_failure_alarm to pump.func.power_subsystem.pwr;
    allocate reqs.power_supply_failure_alarm to pump.func.safety_subsystem.alarm_process.alarm_thr;
    allocate reqs.battery_backup_warning to pump.func.power_subsystem.pwr;
    allocate reqs.battery_backup_warning to pump.func.safety_subsystem.alarm_process.alarm_thr;
  }
}
