//ScenarioVariables.sysml
package ScenarioVariables {
  doc
  /*
   * The variables of the Use Case Maps' scenarios (UCM/pca.jucm), with their equivalents in the
   * design model:  the first step toward giving UseCase.sysml the use case maps' branches and
   * loops, whose conditions read these variables and whose responsibilities set them.
   *
   * Each UCM variable is an attribute of Scenario_State, under its UCM name, so that the maps'
   * conditions carry over as written (door=Closed and Power=On excepted, below;  message, a SysML
   * keyword, is 'message').  Its equivalent
   * is, in order of preference:
   *   - a ghost variable of iPCA_Assertions, to which it is bound (POSTfail = POST_FAIL, ...);
   *   - an event at a thread's ports (post_fail at Boss_Thread, ...) or a value at a data port
   *     (Rate_Controller's Pumping_Mode, ...), named in its doc;
   *   - Boss_Thread's states, named after the use case steps (UC1_10_display_insert_vial, ...);
   *   - none:  the scenarios' own bookkeeping (loop_count, loop_limit).
   *
   * The UCM's enumeration types:
   *   - Inactivations is iPCA_Types::AlarmInactivation, literal for literal:  normal = On,
   *     no_alarm = Alarm_Off, suspended_alarm = Alarm_Paused, no_sound = Audio_Off,
   *     suspended_sound = Audio_Paused;
   *   - Infusion_Rate is iPCA_Types::PumpingMode, what Rate_Controller pumps:  zero = Off,
   *     KVO = KVO, basal = Basal, bolus = Patient_Bolus, square = Clinician_Bolus (a clinician's
   *     bolus is a square bolus, UC3);  WRONG, which no scenario sets or reads, has none;
   *   - door (Open, Closed) and OnOff (On, Off) are Booleans:  door=Closed is door_closed, the
   *     negation of iPCA_Assertions::DOOR_OPEN;  Power=On is power_on;
   *   - phases has no equivalent:  Phase, below, its phases the groups of Boss_Thread's states;
   *   - msg and Sounds are Scenario_Message and Scenario_Sound, below:  iPCA_Types::Message and
   *     PcaSound lack literals the scenarios set (Rx_Exceeds_Soft_Limit, Infusing_Basal_Rate,
   *     Drug_Request_Too_Soon;  Squawk), so each literal's doc names its equivalent, if any.
   *
   * Found in pca.jucm while mapping, and fixed there (2026-12-10):  UC1's pre- and postconditions
   * read Power, the variable was power (now Power), and the literals off and operating (now Off,
   * Operating).  ICE_detected_hazard is initialized but never read.
   */
  private import ScalarValues::*;
  private import iPCA_Types::*;

  enum def Phase {
    doc /* the phase of the pump's use (UCM phases);  no equivalent in the design model, whose
      * Boss_Thread is in one of these phases' states */
    enum Initializing {
      doc /* UC1.1 .. UC1.14:  Boss_Thread's states UC1_1_press_power_switch ..
        * UC1_14_display_press_start, with the exception cases EC2 .. EC17 they lead to */
    }
    enum Operating {
      doc /* UC1.15, UC2, UC3, UC7:  Boss_Thread's states UC1_15_continue_basal .. UC3_4_square_bolus_done,
        * EC1_1_patient_button_too_soon, EC1_2_3_announce_and_log, UC7_resume_infusion_after_stop */
    }
    enum Terminating {
      doc /* UC1.16 .. UC1.19:  Boss_Thread's states UC1_16_stop_button_pressed ..
        * UC1_19_display_turn_off_pump, Power_Down */
    }
  }

  enum def Scenario_Message {
    doc /* messages shown on the control panel (UCM msg), each with its iPCA_Types::Message
      * equivalent, if any */
    enum Touch_Screen_After_Beep { doc /* Message::If_Beep_Press_Stop_Button */ }
    enum Scan_Your_Badge { doc /* Message::Scan_Badge */ }
    enum Clinician_Not_Authenticated { doc /* Message::Clinician_Not_Authenticated */ }
    enum Scan_Patient_Wristband { doc /* Message::Scan_Wristband */ }
    enum Patient_Not_Authenticated { doc /* Message::Patient_Not_Authenticated */ }
    enum Scan_Drug_Label { doc /* Message::Scan_Rx */ }
    enum Rx_Not_Authenticated { doc /* Message::Prescription_Not_Authenticated */ }
    enum Rx_Exceeds_Hard_Limit { doc /* Message::hard_limit_violated */ }
    enum Rx_Exceeds_Soft_Limit {
      doc /* none:  the design warns (soft_limit_warning, WarningType::Soft_Limit);  its message
        * Soft_Limit_Rejected follows the clinician's rejection */
    }
    enum Use_Rx_Anyway { doc /* none (set by no scenario) */ }
    enum Rx_Approved { doc /* none (set by no scenario) */ }
    enum Prime_Pump { doc /* Message::Press_start_to_begin_priming */ }
    enum Prime_Failed { doc /* Message::Priming_Failure */ }
    enum Infusing_Basal_Rate { doc /* none:  the design shows what it pumps as a status (StatusType::Basal) */ }
    enum Infusing_Patient_Bolus { doc /* none (set by no scenario) */ }
    enum Infusing_Clinician_Bolus { doc /* none (set by no scenario) */ }
    enum Infusing_KVO_Rate { doc /* none (set by no scenario) */ }
    enum Drug_Request_Too_Soon { doc /* none:  the design's event patient_request_too_soon (UI_Thread) */ }
  }

  enum def Scenario_Sound {
    doc /* sounds the control panel makes (UCM Sounds), each with its iPCA_Types::PcaSound
      * equivalent, if any */
    enum Silence { doc /* PcaSound::Silence */ }
    enum Ping { doc /* PcaSound::Beep */ }
    enum Squawk { doc /* none:  EC1's audible warning, a patient's request too soon */ }
    enum Low_Priority { doc /* none (set by no scenario):  IEC 60601-1-8's low-priority alarm sound */ }
    enum Medium_Priority { doc /* none (set by no scenario) */ }
    enum High_Priority { doc /* none (set by no scenario) */ }
  }

  part def Scenario_State {
    doc /* the variables the use case maps' scenarios read and set, under their UCM names */

    // power-on self test and audio check (UC1.1, UC1.2;  EC4, EC17)
    attribute power_on : Boolean {
      doc /* UCM Power (OnOff), Power=On:  Boss_Thread past UC1_1_press_power_switch, until Power_Down */
    }
    attribute POSTfail : Boolean = iPCA_Assertions::POST_FAIL {
      doc /* the event post_fail (else post_done) at Boss_Thread, from the safety subsystem */
    }
    attribute sound_made : Boolean {
      doc /* the speaker sounded:  Control_Panel's ui_sound, PCA_Speaker's sound (no value in the model) */
    }
    attribute PingHeard : Boolean {
      doc /* the clinician heard the beep:  stop_button_pressed at Boss_Thread in UC1_2_make_sound */
    }
    attribute AudioFail : Boolean {
      doc /* not PingHeard (UC1.2 acknowledge audio sets AudioFail := !PingHeard):  Boss_Thread's
        * EC17_audio_fail, display_message Sound_Failure */
    }
    attribute 'message' : Scenario_Message {
      doc /* the value sent at Boss_Thread's display_message (iPCA_Types::Message) */
    }
    attribute sound : Scenario_Sound {
      doc /* the value sent at Boss_Thread's sound_type (iPCA_Types::PcaSound) */
    }
    attribute phase : Phase {
      doc /* the group of Boss_Thread's state (Phase) */
    }

    // authentication (UC1.3 .. UC1.8;  EC14 .. EC16)
    attribute clinician_authentic : Boolean {
      doc /* authentication_pass (else authentication_fail) at Boss_Thread after
        * authenticate_clinician */
    }
    attribute clinician_ok : Boolean {
      doc /* clinician_authentic, once checked (clinician_ok := clinician_authentic):  Boss_Thread
        * past UC1_4_authenticate_clinician */
    }
    attribute patient_authentic : Boolean {
      doc /* authentication_pass (else authentication_fail) at Boss_Thread after authenticate_patient */
    }
    attribute patient_ok : Boolean {
      doc /* patient_authentic, once checked:  Boss_Thread past UC1_6_authenticate_patient */
    }
    attribute Rx_authentic : Boolean {
      doc /* authentication_pass (else authentication_fail) at Boss_Thread after
        * authenticate_prescription */
    }

    // prescription check (UC1.9;  EC2, EC3)
    attribute drug_in_library : Boolean = not iPCA_Assertions::DRUG_NOT_IN_LIBRARY {
      doc /* the prescribed drug is in the drug library:  no event drug_not_in_library from
        * Prescription_Checker (UC1.9 drug library check;  added 2026-12-10, in place of the
        * map's literal true and false) */
    }
    attribute Rx_ok : Boolean = iPCA_Assertions::RxOKAY {
      doc /* the event prescription_okay at Boss_Thread, from Prescription_Checker */
    }
    attribute hard_ok : Boolean = not iPCA_Assertions::HARD_LIMIT_VIOLATED {
      doc /* no event hard_limit_violated from Prescription_Checker */
    }
    attribute soft_limit : Boolean = iPCA_Assertions::SOFT_LIMIT {
      doc /* the event soft_limit_warning from Prescription_Checker */
    }
    attribute approve_soft_limit : Boolean = iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT {
      doc /* the event confirm_soft_limit_exception (else reject_soft_limit_exception) from the
        * control panel */
    }

    // preparing the infusion (UC1.10 .. UC1.14;  EC6)
    attribute vial_inserted : Boolean {
      doc /* Boss_Thread past UC1_10_display_insert_vial (door_closed), until UC1_18_display_remove_vial */
    }
    attribute door_closed : Boolean = not iPCA_Assertions::DOOR_OPEN {
      doc /* UCM door (door), door=Closed:  Drug_Reservoir_func's door_open is false;  the event
        * door_closed at Boss_Thread */
    }
    attribute tube_attached : Boolean {
      doc /* Boss_Thread past UC1_11_display_attach_tube */
    }
    attribute bad_prime : Boolean = iPCA_Assertions::PRIME_FAIL {
      doc /* the event priming_failure at Boss_Thread:  EC6_display_priming_fail */
    }
    attribute primed : Boolean {
      doc /* not bad_prime once primed (primed := !bad_prime):  Boss_Thread past UC1_12_prime_stop */
    }
    attribute needle_in_vein : Boolean {
      doc /* Boss_Thread past UC1_13_display_insert_needle, until UC1_17_dislay_remove_needle */
    }

    // infusing (UC1.15, UC2, UC3, UC5, UC7;  EC1)
    attribute pump_rate : PumpingMode {
      doc /* UCM Infusion_Rate:  the value at Rate_Controller's Pumping_Mode */
    }
    attribute prior_pump_rate : PumpingMode {
      doc /* the rate before KVO, resumed after:  Rate_Controller's last_action (LastAction's
        * ResumeBasal, ResumeSquareBolus) */
    }
    attribute patient_bolus_request : Boolean = iPCA_Assertions::PATIENT_BUTTON_REQUEST {
      doc /* the event patient_button_request at Patient_Bolus_Checker (the patient button's
        * button_press) */
    }
    attribute patient_bolus_request_too_soon : Boolean {
      doc /* the event patient_request_too_soon (else patient_request_not_too_soon) from
        * Patient_Bolus_Checker:  not iPCA_Assertions' PATIENT_REQUEST_NOT_TOO_SOON(now) */
    }
    attribute clinician_bolus_request : Boolean {
      doc /* the event clinician_request_bolus at the control panel (UI_Thread) */
    }
    attribute maximum_safe_dose : Boolean = iPCA_Assertions::MAX_DOSE_INFUSED {
      doc /* the event at_max_drug_per_hour (Max_Drug_Per_Hour_Watcher), max_dose_warning at
        * Alarm_Thread */
    }
    attribute stop_button : Boolean {
      doc /* the event stop_button_pressed at the control panel (UI_Thread, Boss_Thread) */
    }
    attribute resume_infusion : Boolean {
      doc /* the event resume_infusion at the control panel (UI_Thread), to Rate_Controller */
    }

    // alarms, errors and the ICE network (UC4 .. UC6;  EC5 .. EC13)
    attribute ICE_detected_hazard : Boolean {
      doc /* the event network_stop_pump at Rate_Controller, from the ICE app (read by no scenario) */
    }
    attribute safe_to_resume : Boolean {
      doc /* none:  the clinician's judgment after an ICE stop, before resume_infusion */
    }
    attribute error_exists : Boolean {
      doc /* a fault in the pump:  the Error_Detector's input (no value in the model) */
    }
    attribute error_detected : Boolean {
      doc /* error_exists, once detected (error_detected := error_exists):  the event
        * hw_detected_failure at Rate_Controller and Boss_Thread */
    }
    attribute alarm_inactivation : AlarmInactivation {
      doc /* UCM Inactivations:  the value at UI_Thread's alarm_inactivation */
    }
    attribute inactivation_choice : AlarmInactivation {
      doc /* the inactivation the clinician chooses (UC6), then alarm_inactivation */
    }

    // finishing (UC1.16 .. UC1.19)
    attribute flushing_liquid : Boolean {
      doc /* none:  flushing liquid in the reservoir after the drug vial is removed */
    }
    attribute flushed : Boolean {
      doc /* none:  the infusion set flushed */
    }

    // the scenarios' own bookkeeping, no equivalent
    attribute loop_count : Integer { doc /* the iterations of a scenario's loop so far */ }
    attribute loop_limit : Integer { doc /* the iterations after which a scenario presses stop */ }
  }
}
