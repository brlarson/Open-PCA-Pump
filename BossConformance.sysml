//BossConformance.sysml
package BossConformance {
  doc
  /*
   * Where Boss_Thread (iPCA_Boss) is in Normal_Operation (UC1, PCAUseCase):  each state's @At, the
   * UC1 node it is at, and each transition's @Takes, the steps of UC1 it carries out and what its
   * dispatch condition means there (the SFS library's UseCaseConformance);  and back, each UC1
   * node's @CarriedOutBy, the states at it and the transitions that carry it out.  Kept apart from
   * iPCA_Boss and PCAUseCase, so neither the design nor the use cases depend on the other.  The SFS
   * Proof Assistant's Conform.py checks it:
   *
   *     python3 -B Conform.py "SFS examples/Open PCA Pump" --machine "iPCA_Boss::'Boss_Thread.i'" \
   *         --use-case PCAUseCase::Normal_Operation
   */
  private import UseCaseConformance::*;
  private alias UC1 for PCAUseCase::Normal_Operation;
  private alias Boss for iPCA_Boss::'Boss_Thread.i'::Boss_Thread_States;

  // the states:  the node each is at
  @At about Boss::UC1_1_press_power_switch { node = UC1::uc1_1 meta SysML::Usage; }
  @At about Boss::EC4_POST { node = UC1::ec4 meta SysML::Usage; }
  @At about Boss::EC4_POST_fail { node = UC1::initialization_failure meta SysML::Usage; }
  @At about Boss::UC1_2_make_sound { node = UC1::uc1_2 meta SysML::Usage; }
  @At about Boss::EC17_audio_fail { node = UC1::ec17 meta SysML::Usage; }
  @At about Boss::UC1_3_display_scan_badge { node = UC1::uc1_3_ask meta SysML::Usage; }
  @At about Boss::UC1_3_do_scan { node = UC1::uc1_3_timer meta SysML::Usage; }
  @At about Boss::UC1_4_authenticate_clinician { node = UC1::uc1_4 meta SysML::Usage; }
  @At about Boss::EC14_clinician_authentication_fail { node = UC1::ec14 meta SysML::Usage; }
  @At about Boss::UC1_5_display_scan_wristband { node = UC1::uc1_5_timer meta SysML::Usage; }
  @At about Boss::UC1_6_authenticate_patient { node = UC1::uc1_6 meta SysML::Usage; }
  @At about Boss::EC15_patient_authentication_fail { node = UC1::ec15 meta SysML::Usage; }
  @At about Boss::UC1_7_display_scan_Rx { node = UC1::uc1_7_timer meta SysML::Usage; }
  @At about Boss::UC1_8_authenticate_Rx { node = UC1::uc1_8 meta SysML::Usage; }
  @At about Boss::EC16_Rx_authentication_fail { node = UC1::ec16 meta SysML::Usage; }
  @At about Boss::UC1_9_drug_check { node = UC1::uc1_9 meta SysML::Usage; }
  @At about Boss::UC1_9_drug_not_in_library {
    node = UC1::initialization_failure meta SysML::Usage;
  }
  @At about Boss::EC3_hard_limit_fail { node = UC1::initialization_failure meta SysML::Usage; }
  @At about Boss::EC2_soft_limit_rejected { node = UC1::initialization_failure meta SysML::Usage; }
  @At about Boss::UC1_10_display_insert_vial { node = UC1::uc1_10_timer meta SysML::Usage; }
  @At about Boss::UC1_11_display_attach_tube { node = UC1::uc1_11 meta SysML::Usage; }
  @At about Boss::UC1_12_display_prime_pump { node = UC1::uc1_12 meta SysML::Usage; }
  @At about Boss::UC1_12_prime_start { node = UC1::uc1_12 meta SysML::Usage; }
  @At about Boss::EC6_display_priming_fail {
    node = UC1::initialization_failure meta SysML::Usage;
  }
  @At about Boss::UC1_13_display_insert_needle { node = UC1::uc1_13_timer meta SysML::Usage; }
  // EC24, included where the inactivity timer of a step runs out;  the soft limit's and priming's are in
  // EC2 and UC9, which UC1 includes, so these states stay at UC1.9 and UC1.12
  @At about Boss::EC24_wristband { node = UC1::ec24_wristband meta SysML::Usage; }
  @At about Boss::EC24_label { node = UC1::ec24_label meta SysML::Usage; }
  @At about Boss::EC24_check { node = UC1::uc1_9 meta SysML::Usage; }
  @At about Boss::EC24_vial { node = UC1::ec24_vial meta SysML::Usage; }
  @At about Boss::EC24_prime { node = UC1::uc1_12 meta SysML::Usage; }
  @At about Boss::EC24_needle { node = UC1::ec24_needle meta SysML::Usage; }
  @At about Boss::UC1_15_continue_basal {
    node = UC1::uc1_15 meta SysML::Usage;
    // an error's exception case (Boss_Thread is told, and ends the infusion), a patient's or a clinician's
    // bolus:  Rate_Controller, Alarm_Thread, Patient_Bolus_Checker
    elsewhere = (UC1::exceptions meta SysML::Usage,
      UC1::uc2 meta SysML::Usage,
      UC1::uc3 meta SysML::Usage);
  }
  @At about Boss::UC1_16_stop_button_pressed { node = UC1::resume_after_stop meta SysML::Usage; }
  @At about Boss::EC13_KVO_until_stop { node = UC1::ec13 meta SysML::Usage; }
  @At about Boss::EC20_KVO_until_stop { node = UC1::ec20 meta SysML::Usage; }
  // of the hazards UC1 has, EC7;  also a low battery, which UC1 has not, and a clinician inactive after a
  // bolus request (UC3's EC24), after which UC1 goes back to operating, at the KVO rate
  @At about Boss::KVO_until_stop { node = UC1::ec7 meta SysML::Usage; }
  @At about Boss::UC1_17_display_remove_needle { node = UC1::uc1_17 meta SysML::Usage; }
  @At about Boss::UC1_17_remove_needle { node = UC1::uc1_17 meta SysML::Usage; }
  @At about Boss::UC8_2_display_replace_vial { node = UC1::uc8 meta SysML::Usage; }
  @At about Boss::UC8_5_flushing { node = UC1::uc8 meta SysML::Usage; }
  @At about Boss::UC1_18_display_remove_vial { node = UC1::s18 meta SysML::Usage; }
  @At about Boss::UC1_19_display_turn_off_pump { node = UC1::uc1_19 meta SysML::Usage; }
  @At about Boss::Power_Down { node = UC1::done meta SysML::Usage; }

  // the transitions:  the steps each carries out, and what its dispatch condition means
  @Takes about Boss::UC1_1 { steps = UC1::uc1_1 meta SysML::Usage; }
  @Takes about Boss::EC4 { steps = UC1::ec4 meta SysML::Usage; means = "vars.POSTfail"; }
  @Takes about Boss::EC4a {
    doc /* no step:  the 2 s timeout after POST fails (post_fail) ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC4b { steps = UC1::ec4 meta SysML::Usage; means = "not vars.POSTfail"; }
  @Takes about Boss::UC1_2 { steps = UC1::uc1_2 meta SysML::Usage; means = "vars.PingHeard"; }
  @Takes about Boss::EC17 { steps = UC1::uc1_2 meta SysML::Usage; means = "vars.AudioFail"; }
  @Takes about Boss::EC17a_stop_button_pressed { steps = UC1::ec17 meta SysML::Usage; }
  @Takes about Boss::EC17a_timeout { steps = UC1::ec17 meta SysML::Usage; }
  @Takes about Boss::UC1_3 { steps = UC1::uc1_3_ask meta SysML::Usage; }
  @Takes about Boss::UC1_3a { steps = UC1::uc1_3 meta SysML::Usage; }
  @Takes about Boss::UC1_4 {
    steps = (UC1::uc1_4 meta SysML::Usage,
      UC1::uc1_5_ask meta SysML::Usage);
    means = "vars.clinician_authentic";
  }
  @Takes about Boss::EC14 {
    steps = UC1::uc1_4 meta SysML::Usage;
    means = "not vars.clinician_authentic";
  }
  @Takes about Boss::EC14a_stop_button_pressed { steps = UC1::ec14 meta SysML::Usage; }
  @Takes about Boss::EC14a_timeout { steps = UC1::ec14 meta SysML::Usage; }
  @Takes about Boss::UC1_5 {
    steps = UC1::uc1_5 meta SysML::Usage;
  }
  @Takes about Boss::UC1_6 {
    steps = (UC1::uc1_6 meta SysML::Usage,
      UC1::uc1_7_ask meta SysML::Usage);
    means = "vars.patient_authentic";
  }
  @Takes about Boss::EC15 {
    steps = UC1::uc1_6 meta SysML::Usage;
    means = "not vars.patient_authentic";
  }
  @Takes about Boss::EC15a_stop_button_pressed { steps = UC1::ec15 meta SysML::Usage; }
  @Takes about Boss::EC15a_timeout { steps = UC1::ec15 meta SysML::Usage; }
  @Takes about Boss::UC1_7 {
    steps = UC1::uc1_7 meta SysML::Usage;
  }
  @Takes about Boss::UC1_8 { steps = UC1::uc1_8 meta SysML::Usage; means = "vars.Rx_authentic"; }
  @Takes about Boss::EC16 { steps = UC1::uc1_8 meta SysML::Usage; means = "not vars.Rx_authentic"; }
  @Takes about Boss::EC16a_stop_button_pressed { steps = UC1::ec16 meta SysML::Usage; }
  @Takes about Boss::EC16a_timeout { steps = UC1::ec16 meta SysML::Usage; }
  @Takes about Boss::UC1_9a {
    steps = UC1::uc1_9 meta SysML::Usage;
    means = "not vars.drug_in_library";
  }
  @Takes about Boss::UC1_9b_stop_button_pressed {
    doc /* no step:  the stop button, the drug not in the library, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::UC1_9b_timeout {
    doc /* no step:  the 90 s timeout, the drug not in the library, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC3 {
    steps = (UC1::uc1_9 meta SysML::Usage,
      UC1::ec3 meta SysML::Usage);
    means = "vars.drug_in_library and not vars.hard_ok";
  }
  @Takes about Boss::EC3a_stop_button_pressed {
    doc /* no step:  the stop button, after a hard limit, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC3a_timeout {
    doc /* no step:  the 90 s timeout, after a hard limit, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC2 {
    steps = (UC1::uc1_9 meta SysML::Usage,
      UC1::ec3 meta SysML::Usage,
      UC1::ec2 meta SysML::Usage);
    means = "vars.drug_in_library and vars.hard_ok and vars.soft_limit and not vars.approve_soft_limit and not vars.Rx_ok";
  }
  @Takes about Boss::EC2a_stop_button_pressed {
    doc /* no step:  the stop button, a soft limit rejected, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC2a_timeout {
    doc /* no step:  the 90 s timeout, a soft limit rejected, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::UC1_9c {
    doc /* prescription_okay, whether within the soft limits or approved by the clinician;  its
      * begin_infusion gets Rate_Controller ready (uc1_9_ready) */
    steps = (UC1::uc1_9 meta SysML::Usage,
      UC1::ec3 meta SysML::Usage,
      UC1::ec2 meta SysML::Usage,
      UC1::uc1_9_ready meta SysML::Usage,
      UC1::uc1_10_ask meta SysML::Usage);
    means = "vars.drug_in_library and vars.hard_ok and vars.Rx_ok";
  }
  @Takes about Boss::UC1_10 {
    steps = UC1::uc1_10 meta SysML::Usage;
  }
  @Takes about Boss::UC1_11 { steps = UC1::uc1_11 meta SysML::Usage; }
  @Takes about Boss::UC1_12 {
    doc /* no step:  it stays at UC1.12 (uc1_12), from showing prime pump to priming, on the
      * start button;  UC1_13 and EC6 carry out uc1_12 */
  }
  @Takes about Boss::UC1_13 {
    steps = (UC1::uc1_12 meta SysML::Usage,
      UC1::uc1_13_ask meta SysML::Usage);
    means = "not vars.bad_prime";
  }
  @Takes about Boss::EC6 { steps = UC1::uc1_12 meta SysML::Usage; means = "vars.bad_prime"; }
  @Takes about Boss::EC6a_stop_button_pressed {
    doc /* no step:  the stop button, after priming fails, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::EC6a_timeout {
    doc /* no step:  the 90 s timeout, after priming fails, ends the infusion, from
      * initialization_failure through exception_case_join, a merge, to uc1_17, which UC1_18
      * carries out;  with no decision on the way, its dispatch needs no meaning */
  }
  @Takes about Boss::UC1_15 {
    steps = (UC1::uc1_13 meta SysML::Usage,
      UC1::uc1_14 meta SysML::Usage);
  }
  @Takes about Boss::UC1_3_rescan { steps = UC1::uc1_3_rescan meta SysML::Usage; }
  // EC24:  _pause, the step's timer runs out (Conform checks that its Timeout is the timer's time);  _resume, the clinician authenticated again, the step
  // asked for again;  the others stay in EC24.  For check and prime, EC24 is within EC2 and UC9:  no
  // step of UC1's
  @Takes about Boss::EC24_wristband_pause;
  @Takes about Boss::EC24_wristband_resume {
    steps = (UC1::ec24_wristband meta SysML::Usage,
      UC1::uc1_5_ask meta SysML::Usage);
  }
  @Takes about Boss::EC24_wristband_scan;
  @Takes about Boss::EC24_wristband_fail;
  @Takes about Boss::EC24_label_pause;
  @Takes about Boss::EC24_label_resume {
    steps = (UC1::ec24_label meta SysML::Usage,
      UC1::uc1_7_ask meta SysML::Usage);
  }
  @Takes about Boss::EC24_label_scan;
  @Takes about Boss::EC24_label_fail;
  @Takes about Boss::EC24_check_pause;
  @Takes about Boss::EC24_check_resume;
  @Takes about Boss::EC24_vial_pause;
  @Takes about Boss::EC24_vial_resume {
    steps = (UC1::ec24_vial meta SysML::Usage,
      UC1::uc1_10_ask meta SysML::Usage);
  }
  @Takes about Boss::EC24_vial_door;
  @Takes about Boss::EC24_prime_pause;
  @Takes about Boss::EC24_prime_resume;
  @Takes about Boss::EC24_prime_start;
  @Takes about Boss::EC24_needle_pause;
  @Takes about Boss::EC24_needle_resume {
    steps = (UC1::ec24_needle meta SysML::Usage,
      UC1::uc1_13_ask meta SysML::Usage);
  }
  @Takes about Boss::EC24_needle_start;
  @Takes about Boss::EC24_check_okay {
    doc /* the approval at the very instant the check's timer runs out:  as UC1_9c, but Boss_Thread was
      * already in EC24, so the clinician is to be authenticated again before the vial is put in.  So
      * it passes the vial's timer, which it does not wait for */
    steps = (UC1::uc1_9 meta SysML::Usage,
      UC1::ec3 meta SysML::Usage,
      UC1::ec2 meta SysML::Usage,
      UC1::uc1_9_ready meta SysML::Usage,
      UC1::uc1_10_ask meta SysML::Usage);
    means = "vars.drug_in_library and vars.hard_ok and vars.Rx_ok";
    passes = UC1::uc1_10_timer meta SysML::Usage;
  }
  @Takes about Boss::UC1_16 {
    steps = (UC1::uc1_15 meta SysML::Usage,
      UC1::uc1_16 meta SysML::Usage);
    means = "vars.stop_button and not vars.error_detected";
  }
  @Takes about Boss::UC5 {
    doc /* the start button while infusing, after a Control Application commanded the KVO rate,
      * which Rate_Controller carries out (uc4).  Pressed otherwise, it is no step of UC1:
      * Rate_Controller, not at the network's KVO rate, does nothing on begin_infusion */
    steps = (UC1::uc1_15 meta SysML::Usage,
      UC1::uc5 meta SysML::Usage);
    passes = UC1::uc4 meta SysML::Usage;
    means = "vars.error_detected and vars.hazard == Hazard::External and vars.safe_to_resume";
  }
  @Takes about Boss::EC20 {
    doc /* Reservoir_Volume_Tracker's low_reservoir:  Boss_Thread logs it, and waits for the stop button;
      * Alarm_Thread, told of it too, carries out the rest of ec20 */
    steps = UC1::uc1_15 meta SysML::Usage;
    means = "vars.error_detected and vars.hazard == Hazard::Reservoir_Low";
  }
  @Takes about Boss::EC21 {
    doc /* its empty_reservoir:  Boss_Thread logs it and ends the infusion;  Alarm_Thread, told of it
      * too, carries out the rest of ec21 */
    steps = (UC1::uc1_15 meta SysML::Usage,
      UC1::ec21 meta SysML::Usage);
    means = "vars.error_detected and vars.hazard == Hazard::Reservoir_Empty";
  }
  @Takes about Boss::EC13 {
    doc /* Max_Drug_Per_Hour_Watcher's at_max_drug_per_hour:  Boss_Thread logs it, and waits for the stop
      * button;  Alarm_Thread, told of it too, carries out the rest of ec13 */
    steps = UC1::uc1_15 meta SysML::Usage;
    means = "vars.error_detected and vars.hazard == Hazard::Maximum_Dose";
  }
  @Takes about Boss::EC13_stop {
    steps = (UC1::ec13 meta SysML::Usage,
      UC1::uc1_16 meta SysML::Usage);
    means = "not vars.resume_infusion";
  }
  @Takes about Boss::EC13_start;
  @Takes about Boss::EC13_low;
  @Takes about Boss::EC13_empty;
  @Takes about Boss::EC13_halt {
    doc /* an alarm stops the pump meanwhile (ec13_5):  no stop button */
    steps = UC1::ec13 meta SysML::Usage;
    passes = UC1::uc1_16 meta SysML::Usage;
    means = "not vars.resume_infusion";
  }
  @Takes about Boss::EC20_stop {
    steps = (UC1::ec20 meta SysML::Usage,
      UC1::uc1_16 meta SysML::Usage);
    means = "not vars.resume_infusion";
  }
  @Takes about Boss::EC20_start;
  @Takes about Boss::EC20_empty;
  @Takes about Boss::EC20_halt {
    steps = UC1::ec20 meta SysML::Usage;
    passes = UC1::uc1_16 meta SysML::Usage;
    means = "not vars.resume_infusion";
  }
  @Takes about Boss::KVO {
    doc /* Alarm_Thread's pump_at_KVO_rate, for over-infusion (EC7):  for the maximum dose and a low
      * reservoir, EC13 and EC20 come first */
    steps = UC1::uc1_15 meta SysML::Usage;
    means = "vars.error_detected and vars.hazard == Hazard::Over_Flow";
  }
  @Takes about Boss::KVO_stop { steps = UC1::ec7 meta SysML::Usage; }
  @Takes about Boss::KVO_start;
  @Takes about Boss::KVO_low;
  @Takes about Boss::KVO_empty;
  @Takes about Boss::KVO_halt { steps = UC1::ec7 meta SysML::Usage; }
  @Takes about Boss::KVO_after_stop { means = "not vars.resume_infusion"; }
  @Takes about Boss::Halt {
    doc /* Alarm_Thread's stop_pumping_completely, for any of the hazards that stop the pump, whose
      * exception cases it carries out:  Boss_Thread ends the infusion after whichever it is */
    steps = UC1::uc1_15 meta SysML::Usage;
    passes = (UC1::ec9 meta SysML::Usage,
      UC1::ec10 meta SysML::Usage,
      UC1::ec11 meta SysML::Usage,
      UC1::ec12 meta SysML::Usage,
      UC1::ec21 meta SysML::Usage);
    means = "vars.error_detected and (vars.hazard == Hazard::Pump_Overheated or vars.hazard == Hazard::Downstream_Occlusion or vars.hazard == Hazard::Upstream_Occlusion or vars.hazard == Hazard::Air_In_Line or vars.hazard == Hazard::Reservoir_Empty)";
  }
  @Takes about Boss::Halt_after_stop { means = "not vars.resume_infusion"; }
  @Takes about Boss::EC13_after_stop { means = "not vars.resume_infusion"; }
  @Takes about Boss::UC7 {
    steps = (UC1::uc7 meta SysML::Usage,
      UC1::uc1_14 meta SysML::Usage);
    means = "vars.resume_infusion";
  }
  @Takes about Boss::UC1_17a { means = "not vars.resume_infusion"; }
  @Takes about Boss::UC1_17 {
    doc /* no step:  it stays at UC1.17 (uc1_17), from showing remove needle to waiting for it;
      * UC1_18 carries out uc1_17 */
  }
  @Takes about Boss::UC1_18 { steps = UC1::uc1_17 meta SysML::Usage; }
  @Takes about Boss::UC8_4 {
    doc /* no step of UC1's:  it stays at uc8, UC8's step uc8_4, the flush button, from asking for
      * flushing liquid (uc8_2) to pumping it (uc8_5);  UC8_5 carries out uc8 */
  }
  @Takes about Boss::UC8_5 { steps = UC1::uc8 meta SysML::Usage; }
  @Takes about Boss::UC1_19 { steps = UC1::s18 meta SysML::Usage; }
  @Takes about Boss::UC1_19a { steps = UC1::uc1_19 meta SysML::Usage; }

  // the use case's nodes:  the states at each, and the transitions that carry it out (the
  // inverse of @At and @Takes;  UC1's start and done are the library's, not annotated here)
  @CarriedOutBy about UC1::uc1_1 {
    states = Boss::UC1_1_press_power_switch meta SysML::Usage;
    transitions = Boss::UC1_1 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::ec4 {
    states = Boss::EC4_POST meta SysML::Usage;
    transitions = (Boss::EC4 meta SysML::Usage,
      Boss::EC4b meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_2 {
    states = Boss::UC1_2_make_sound meta SysML::Usage;
    transitions = (Boss::UC1_2 meta SysML::Usage,
      Boss::EC17 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec17 {
    states = Boss::EC17_audio_fail meta SysML::Usage;
    transitions = (Boss::EC17a_stop_button_pressed meta SysML::Usage,
      Boss::EC17a_timeout meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_3_ask {
    states = Boss::UC1_3_display_scan_badge meta SysML::Usage;
    transitions = Boss::UC1_3 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_3_timer {
    states = Boss::UC1_3_do_scan meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_3_rescan {
    transitions = Boss::UC1_3_rescan meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_3 {
    transitions = Boss::UC1_3a meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_4 {
    states = Boss::UC1_4_authenticate_clinician meta SysML::Usage;
    transitions = (Boss::UC1_4 meta SysML::Usage,
      Boss::EC14 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec14 {
    states = Boss::EC14_clinician_authentication_fail meta SysML::Usage;
    transitions = (Boss::EC14a_stop_button_pressed meta SysML::Usage,
      Boss::EC14a_timeout meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_5_ask {
    transitions = (Boss::UC1_4 meta SysML::Usage,
      Boss::EC24_wristband_resume meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_5_timer {
    states = Boss::UC1_5_display_scan_wristband meta SysML::Usage;
  }
  @CarriedOutBy about UC1::ec24_wristband {
    states = Boss::EC24_wristband meta SysML::Usage;
    transitions = Boss::EC24_wristband_resume meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_5 {
    transitions = Boss::UC1_5 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_6 {
    states = Boss::UC1_6_authenticate_patient meta SysML::Usage;
    transitions = (Boss::UC1_6 meta SysML::Usage,
      Boss::EC15 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec15 {
    states = Boss::EC15_patient_authentication_fail meta SysML::Usage;
    transitions = (Boss::EC15a_stop_button_pressed meta SysML::Usage,
      Boss::EC15a_timeout meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_7_ask {
    transitions = (Boss::UC1_6 meta SysML::Usage,
      Boss::EC24_label_resume meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_7_timer {
    states = Boss::UC1_7_display_scan_Rx meta SysML::Usage;
  }
  @CarriedOutBy about UC1::ec24_label {
    states = Boss::EC24_label meta SysML::Usage;
    transitions = Boss::EC24_label_resume meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_7 {
    transitions = Boss::UC1_7 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_8 {
    states = Boss::UC1_8_authenticate_Rx meta SysML::Usage;
    transitions = (Boss::UC1_8 meta SysML::Usage,
      Boss::EC16 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec16 {
    states = Boss::EC16_Rx_authentication_fail meta SysML::Usage;
    transitions = (Boss::EC16a_stop_button_pressed meta SysML::Usage,
      Boss::EC16a_timeout meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_9 {
    states = (Boss::UC1_9_drug_check meta SysML::Usage,
      Boss::EC24_check meta SysML::Usage);
    transitions = (Boss::UC1_9a meta SysML::Usage,
      Boss::EC3 meta SysML::Usage,
      Boss::EC2 meta SysML::Usage,
      Boss::UC1_9c meta SysML::Usage,
      Boss::EC24_check_okay meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec3 {
    transitions = (Boss::EC3 meta SysML::Usage,
      Boss::EC2 meta SysML::Usage,
      Boss::UC1_9c meta SysML::Usage,
      Boss::EC24_check_okay meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec2 {
    transitions = (Boss::EC2 meta SysML::Usage,
      Boss::UC1_9c meta SysML::Usage,
      Boss::EC24_check_okay meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_9_ready {
    transitions = (Boss::UC1_9c meta SysML::Usage,
      Boss::EC24_check_okay meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_10_ask {
    transitions = (Boss::UC1_9c meta SysML::Usage,
      Boss::EC24_vial_resume meta SysML::Usage,
      Boss::EC24_check_okay meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_10_timer {
    states = Boss::UC1_10_display_insert_vial meta SysML::Usage;
  }
  @CarriedOutBy about UC1::ec24_vial {
    states = Boss::EC24_vial meta SysML::Usage;
    transitions = Boss::EC24_vial_resume meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_10 {
    transitions = Boss::UC1_10 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_11 {
    states = Boss::UC1_11_display_attach_tube meta SysML::Usage;
    transitions = Boss::UC1_11 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_12 {
    states = (Boss::UC1_12_display_prime_pump meta SysML::Usage,
      Boss::UC1_12_prime_start meta SysML::Usage,
      Boss::EC24_prime meta SysML::Usage);
    transitions = (Boss::UC1_13 meta SysML::Usage,
      Boss::EC6 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_13_ask {
    transitions = (Boss::UC1_13 meta SysML::Usage,
      Boss::EC24_needle_resume meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_13_timer {
    states = Boss::UC1_13_display_insert_needle meta SysML::Usage;
  }
  @CarriedOutBy about UC1::ec24_needle {
    states = Boss::EC24_needle meta SysML::Usage;
    transitions = Boss::EC24_needle_resume meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_13 {
    transitions = Boss::UC1_15 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_14 {
    transitions = (Boss::UC1_15 meta SysML::Usage,
      Boss::UC7 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::initialization_failure {
    states = (Boss::EC4_POST_fail meta SysML::Usage,
      Boss::UC1_9_drug_not_in_library meta SysML::Usage,
      Boss::EC3_hard_limit_fail meta SysML::Usage,
      Boss::EC2_soft_limit_rejected meta SysML::Usage,
      Boss::EC6_display_priming_fail meta SysML::Usage);
  }
  @CarriedOutBy about UC1::uc1_15 {
    states = Boss::UC1_15_continue_basal meta SysML::Usage;
    transitions = (Boss::UC1_16 meta SysML::Usage,
      Boss::UC5 meta SysML::Usage,
      Boss::EC13 meta SysML::Usage,
      Boss::KVO meta SysML::Usage,
      Boss::Halt meta SysML::Usage,
      Boss::EC20 meta SysML::Usage,
      Boss::EC21 meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec13 {
    states = Boss::EC13_KVO_until_stop meta SysML::Usage;
    transitions = (Boss::EC13_stop meta SysML::Usage,
      Boss::EC13_halt meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec20 {
    states = Boss::EC20_KVO_until_stop meta SysML::Usage;
    transitions = (Boss::EC20_stop meta SysML::Usage,
      Boss::EC20_halt meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec7 {
    states = Boss::KVO_until_stop meta SysML::Usage;
    transitions = (Boss::KVO_stop meta SysML::Usage,
      Boss::KVO_halt meta SysML::Usage);
  }
  @CarriedOutBy about UC1::ec21 { transitions = Boss::EC21 meta SysML::Usage; }
  @CarriedOutBy about UC1::uc5 { transitions = Boss::UC5 meta SysML::Usage; }
  @CarriedOutBy about UC1::uc1_16 {
    transitions = (Boss::UC1_16 meta SysML::Usage,
      Boss::EC13_stop meta SysML::Usage,
      Boss::EC20_stop meta SysML::Usage);
  }
  @CarriedOutBy about UC1::resume_after_stop {
    states = Boss::UC1_16_stop_button_pressed meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc7 { transitions = Boss::UC7 meta SysML::Usage; }
  @CarriedOutBy about UC1::uc1_17 {
    states = (Boss::UC1_17_display_remove_needle meta SysML::Usage,
      Boss::UC1_17_remove_needle meta SysML::Usage);
    transitions = Boss::UC1_18 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc8 {
    states = (Boss::UC8_2_display_replace_vial meta SysML::Usage,
      Boss::UC8_5_flushing meta SysML::Usage);
    transitions = Boss::UC8_5 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::s18 {
    states = Boss::UC1_18_display_remove_vial meta SysML::Usage;
    transitions = Boss::UC1_19 meta SysML::Usage;
  }
  @CarriedOutBy about UC1::uc1_19 {
    states = Boss::UC1_19_display_turn_off_pump meta SysML::Usage;
    transitions = Boss::UC1_19a meta SysML::Usage;
  }
}
