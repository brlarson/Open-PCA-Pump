//PCAUseCase.sysml
//the Open PCA Pump's use cases, from the Open PCA Pump Requirements
//(artifact-requirements:  OpenPCArequirements.tex, tex/concepts.tex and uc/*.tex)
package PCAUseCase {
  doc
  /*
   * The use cases of the Open PCA Pump (Requirements 3.1, Use Cases:  UC1 .. UC9), each a use
   * case def with its ID as its short name.  Its subject is the PCA pump system, its actor the
   * Requirements' primary actor (the context's Patient, Clinician or PCA_Control_App).  Its
   * objective frames the system goals the use case relates to (PCAStakeholder's concerns G0 .. G8),
   * assumes its preconditions and requires its postconditions, each a constraint whose doc is the
   * Requirements' text.  Its main success scenario is a succession of actions in the
   * Requirements' order, named as below (other use cases refer to "steps 1 to 14 of Normal
   * Operation"), each step's text its doc, verbatim, with the exception cases it names.
   *
   * As the Requirements have them:
   *   - UC4's file holds UC5;  UC7, UC8 and UC9 relate to no system goal;
   *   - UC9's (Prime Pump) precondition and postcondition are UC8's (Flush Pump), word for word:
   *     probably a copying error in the Requirements, corrected here:  priming needs the tube
   *     attached, not removed, comes before infusion, not after it is halted, and fills the tube
   *     and needle with drug, not flushes it (the needle is out of the patient for both);
   *   - UC3's step 4 names the exception case Inactivity Timeout, which is EC24.
   *
   * Changed since (2026-12-28;  the maps too, 2026-12-29), and not in the Requirements:
   *   - UC1 has the step uc1_9_ready, after the prescription is approved:  the pump gets ready to
   *     infuse it, which UC9, priming, assumes;
   *   - infusion is not resumed over the network:  in UC5.4 the clinician presses the start button.
   *     It resumes at the basal rate, as after the stop button (UC7):  a bolus is abandoned;
   *   - EC20, reservoir low, limits the pump rate to KVO, as the alarm table (R5.4.1(2)) has it,
   *     not to basal (2026-12-29), until the clinician presses Stop, as EC13 (2026-12-31);
   *   - EC5 has no alarm for a memory, processor or thread monitor fault, after which threads can't
   *     be assumed to be operating:  hardware halts the pump, lights the hardware fault indicator
   *     and logs the fault (2026-12-30);
   *   - EC24, inactivity timeout, has a timer:  UC1, EC2, UC9 and UC3 start one when they ask the
   *     clinician to do something (uc1_5_timer, ...), which doing it stops, and include EC24 where it
   *     runs out;  EC24 says what follows:  before infusion, the badge scanned and authenticated
   *     again, and the step asked for again;  for a bolus, the request dropped (2026-12-30).
   *   - UC1.3 has a timer too, not EC24's:  no badge scanned within 1 minute, the clinician is asked
   *     to scan it or to check the scanner (RA(7);  2026-12-31);
   *   - EC13, the maximum drug per hour reached, pumps at the KVO rate until the clinician presses
   *     Stop, which is UC1.16's, but Start does not then resume the infusion (2026-12-31).  UC1
   *     includes it, from UC2, UC3 or the basal rate.  A patient's bolus withheld only warns (UC2).
   *
   * The exception cases (Requirements 3.2, Exception Cases:  EC1 .. EC24) are use case defs too,
   * the same way, their exception success scenario their steps (EC22's are lettered a .. f, as
   * the Requirements letter them).  A step's sub-items are in its doc.  Each use case step that
   * names an exception case depends on it (a dependency from the step to the exception case).
   * As the Requirements have them:
   *   - EC1's actor is the patient or the clinician, EC18's the PCA pump (the subject), and
   *     several have none;  EC7, EC8 and EC23's titles differ between the summary table and the
   *     case (Over-Flow Rate Alarm, Under-Flow Rate Alarm/Warning, Alert-Stop-Sequence/
   *     Alert-Stop-Start Sequence:  the case's are used);
   *   - EC11 (Upstream Occlusion) describes a "blockage detected between pump and patient", as
   *     EC10 does:  corrected here to between pump and reservoir, as the table has it;
   *   - EC18 has no scenario;  EC24's scenario has a broken sentence
   *     ("inactivity of / Similarly, ..."), its fragment removed here;  EC24 relates to no system
   *     goal.
   *
   * The use case maps (UCM/pca.jucm) branch, loop and fork where the Requirements' scenarios are
   * sequences:  their decisions are the use cases' too.  A use case whose map branches reads the
   * maps' scenario variables (vars : PCAScenarioVariables::Scenario_State;  UC1 has the only ones,
   * and the others' vars, inherited from Scenario_Use_Case, is bound to them), and:
   *   - each OR-fork is a decide node named after it (its doc names the map's fork), each branch a
   *     succession guarded by the map's condition (!x is not vars.x;  alarm_inactivation=
   *     suspended_sound is vars.alarm_inactivation == Audio_Paused);  a condition the map writes
   *     as the literal true or false stays so, except where a variable says it (UC1's
   *     exceptions read hazard);
   *   - each OR-join, and each loop's re-entry, is a merge node;  each AND-fork and AND-join a
   *     fork and a join node (EC1, EC10 .. EC12);
   *   - each stub whose plug-in is a use case or an exception case is an included use case
   *     (include use case ec4 : Power_On_Self_Test_Failure), at the step the stub stands for, or
   *     is that step (UC1's uc1_12, UC9);
   *   - a timer is a state (2026-12-30), which waits in running for an event (accept) or for its time
   *     to pass (accept after), and terminates by one or the other.  What the clinician is to do before
   *     that event is done meanwhile:  running's do action, a step of the use case (do uc1_13).  UC3's
   *     can also be suspended.  A timer that only waits (UC1.2's and EC1's sounds) is an accept after
   *     in its step.  A waiting place with two outcomes is a decide node.
   *     The maps have them all (2026-12-31), a timer's second path its timeout;  their EC24 reads
   *     inactive_at alone, and not inactivity_timer, which says here that the timer is stopped;
   *   - UC3's timer is not suspended in its map, only described so.
   * Steps are named after the maps' step numbers, which may not be the Requirements':  uc1_4 is
   * UC1.4 (uc1_10, UC1.10a and UC1.10b), uc3_1 is UC3.1, the Requirements' step 3, and ec7_1a is
   * EC7.1a, its item (a).  A map's step that is two here has a suffix (UC8.3, uc8_3_remove and
   * uc8_3_place).  A step no map numbers keeps the Requirements' number, s1, s2, ... :  UC1's s18
   * (the map's UC1.18 is the Flush stub, uc8), UC3's s1 and s2, UC8's s4, s3 and s4 of EC9 to EC12,
   * and all those of UC7, EC3 to EC5, EC14 to EC19 and EC22 to EC24.
   * UC1 holds its maps' decisions:  UC1, initialize, operate, exception and terminate's, and the
   * checks that select an exception case (UC1.2's, UC1.9's).  UC1's step 12 is UC9, included, which
   * holds its own check (UC9.3) and EC6:  UC1 decides which of its ends it reached (primed).
   * EC2, EC3 and EC4 hold their own (OrFork940 and OrFork973, OrFork1718, run POST), as UC2 and UC3
   * do:  each is included where the map enters its stub, and UC1 decides which of the stub's ends it
   * reached (soft_limit_ended, hard_limit_ended, POST_ended), reading the variables the stub reads
   * or, after EC2, the one it sets (Rx_ok).  Below a step's granularity, and not here:  UC1.2's
   * OrFork740 (no sound, which its acknowledgement reads as AudioFail), and
   * EC7's OrFork6167, which sounds the alarm on the control panel or the clinician console, where
   * the Requirements (and EC10 .. EC12's maps) have both.
   *
   * The maps' responsibilities' code is each step's assignments to vars, in order, after a comment
   * naming the responsibility (EC2's ec2_2:  assign vars.'message' := Rx_Exceeds_Soft_Limit);  the
   * scenarios' own driver code (operate's loop_count, and the requests it sets from it) is left
   * out.  The maps' start points' preconditions and end points' postconditions are constraints
   * over vars:
   *   - a use case's own are its objective's assume and require constraints, beside the
   *     Requirements' (with several ends, each end's condition implies its postcondition);
   *   - those of the maps UC1 holds (initialize, UC1.2, operate, terminate) are asserted
   *     constraints of the step at that point:  pre_... when it starts, post_... when it is done,
   *     at_... on a merge, when it is reached.
   * The stubs' bindings' preconditions are all true.  The SFS Proof Assistant's Conform.py checks
   * these conditions on every path (Conform.py "SFS examples/Open PCA Pump" --assertions).
   */
  private import iPCA_Context::Patient;
  private import iPCA_Context::Clinician;
  private import iPCA_Context::PCA_Control_App;
  private import iPCA_Medical_Device::PCA_Pump_System;
  private import PCAStakeholder::*;
  private import PCAScenarioVariables::*;
  private import iPCA_Types::AlarmInactivation;
  private import iPCA_Types::PumpingMode;
  private import Domain::seconds;
  private import Tangibility::Virtual;

  // the events that stop or suspend a timer, at the pump (2026-12-30);  each is news of something, not
  // the thing, so it is Virtual (2027-01-02)

  item def Wristband_Scanned :> Virtual { doc /* the scanner's scan_done, the wristband asked for */ }
  item def Label_Scanned :> Virtual { doc /* the scanner's scan_done, the drug's label asked for */ }
  item def Door_Closed :> Virtual { doc /* the reservoir door's door_closed */ }
  item def Start_Pressed :> Virtual { doc /* the control panel's start_button_pressed */ }
  item def Badge_Scanned :> Virtual { doc /* the scanner's scan_done, the badge asked for */ }
  item def Soft_Limit_Answer :> Virtual {
    doc /* the clinician's confirmation or rejection, at the pump, of a prescription over a soft limit
      * (UC1.9, EC2.4):  Prescription_Checker's confirm_soft_limit_exception or
      * reject_soft_limit_exception */
  }

  item def Stop_Pressed :> Virtual { doc /* the control panel's stop_button_pressed */ }
  item def Authentication_Passed :> Virtual { doc /* the security subsystem's authentication_pass */ }
  item def Authentication_Failed :> Virtual { doc /* its authentication_fail */ }
  item def Alarms_Reactivated :> Virtual {
    doc /* the clinician's choice, at the control panel or the clinician console, to hear alarms again */ }
  item def Maximum_Dose_Reached :> Virtual { doc /* Max_Drug_Per_Hour_Watcher's at_max_drug_per_hour */ }
  item def Patient_Bolus_Begun :> Virtual { doc /* a patient's bolus, UC2:  Patient_Bolus_Checker's
    * patient_request_not_too_soon */ }
  item def Patient_Bolus_Ended :> Virtual { doc /* it has been infused */ }

  abstract use case def Scenario_Use_Case {
    doc /* a use case whose decisions and conditions read, and whose steps set, the scenario
      * variables of a Normal_Operation (UC1), which has the only ones:  where a use case is
      * included, its vars is bound to the including use case's;  UC6, which UC1 does not
      * include, binds it to that of the normal operation whose alarms it inactivates */
    ref part vars : Scenario_State;
  }

  use case def <UC1> Normal_Operation {
    doc /* This use case describes normal operation of the PCA Pump.  Steps 1 through 14 define the
      * actions required to begin infusing.  Steps 17 through 19 define the steps actions to cease
      * infusing.  Step 15 is infusion, defined in other use cases, terminated by step 16,
      * pressing the stop button. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g1 : Enough_Drug;
      frame concern g2 : Not_Too_Much_Drug;
      assume constraint { doc /* Patient is ready for infusion */ }
      assume constraint { doc /* Physician has prescribed drug */ }
      assume constraint { doc /* Pharmacy has filled prescription */ }
      assume constraint { doc /* Pharmacy has installed drug library into PCA pump */ }
      assume constraint { doc /* Drug has been delivered to clinician */ }
      assume constraint { doc /* PCA pump is off */ }
      require constraint { doc /* PCA pump is turned off */ }
      require constraint { doc /* Infusion needle removed from patient */ }
      assume constraint power_off {
        doc /* the UC1 map's start point power-off:  Power=Off */
        not vars.power_on
      }
      require constraint power_down {
        doc /* the UC1 map's end point power-down:  Power=Off and !needle_in_vein and
          * !vial_inserted and !tube_attached.  Its end error power-down asserts only Power=Off,
          * but here the exception path takes UC1.17-19 too */
        not vars.power_on and not vars.needle_in_vein and not vars.vial_inserted and
          not vars.tube_attached
      }
    }
    part vars : Scenario_State {
      doc /* the scenario variables:  this performance's own, which every use case it includes,
        * and UC6 during it, read and set */
    }

    // UC1.1, then initialize (UC1.2-14):  each check's failure includes its exception case, all
    // of them merged at initialization_failure (initialize's AuthenticationFailureJoin)
    first start;
    then action uc1_1 { doc /* Clinician turns on PCA pump (Exception Case: Power-On Self Test
      * Failure) */
      // the UC1 map's UC1.1 press power switch:  Power:=On; pump_rate:=zero;
      first start;
      then assign vars.power_on := true;
      then assign vars.pump_rate := PumpingMode::Off;
      then done;
      assert constraint post_UC1_2_14_start {
        doc /* when uc1_1 is done:  initialize's start point UC1.2-14 start, Power=On and
          * pump_rate=zero */
        vars.power_on and vars.pump_rate == PumpingMode::Off
      }
    }
    then include use case ec4 : Power_On_Self_Test_Failure {
      doc /* the POST stub:  EC4 decides (its run POST) */
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide POST_ended { doc /* the POST stub's ends:  EC4end (passed), or POST failed */ }
      if vars.POSTfail then initialization_failure;
      if not vars.POSTfail then uc1_2;
    action uc1_2 { doc /* Clinician presses button when hearing audible alarm sound (Exception
      * Case: Sound Failure) */
      assert constraint pre_UC1_2start {
        doc /* when uc1_2 starts:  UC1.2's start point UC1.2start, not POSTfail and Power=On and
          * pump_rate=zero */
        not vars.POSTfail and vars.power_on and vars.pump_rate == PumpingMode::Off
      }
      // UC1.2's Show "Touch Screen After Beep", UC1.2 make sound, Stop Ping and UC1.2 acknowledge
      // audio
      first start;
      then assign vars.'message' := Scenario_Message::Touch_Screen_After_Beep;
      then if vars.sound_made { assign vars.sound := Scenario_Sound::Ping; }
      then accept after 0.5 [SI::s];  // UC1.2's wait half-second
      then assign vars.sound := Scenario_Sound::Silence;
      then assign vars.AudioFail := not vars.PingHeard;
      then done;
    }
    then decide audio_acknowledged { doc /* UC1.2's OrFork728 (the UC1.2 confirm audio stub) */ }
      if vars.PingHeard then uc1_3_ask;
      if vars.AudioFail then ec17;
    include use case ec17 : Sound_Failure;
    then initialization_failure;
    action uc1_3_ask { doc /* Clinician is asked to scan own badge */
      assert constraint pre_UC1_2end {
        doc /* when uc1_3_ask starts:  UC1.2's end point UC1.2end (the audio acknowledged), not
          * AudioFail and not POSTfail and Power=On and pump_rate=zero */
        not vars.AudioFail and not vars.POSTfail and vars.power_on and
          vars.pump_rate == PumpingMode::Off
      }
      // initialize's show:  "Scan Your Badge"
      assign vars.'message' := Scenario_Message::Scan_Your_Badge;
    }
    then wait_for_badge;
    merge wait_for_badge { doc /* uc1_3_rescan comes back here */ }
    then state uc1_3_timer {
      doc /* the badge scanned, or Delta_bs = 1 minute without it:  is the scanner working? (RA(7)).  Either
        * way it terminates.  Not EC24:  no clinician has been authenticated yet */
      entry; then running;
      state running {
        do uc1_3;
      }
      transition stop_timer
        first running
        accept Badge_Scanned via pump
        do assign vars.badge_scanned := true
        then finish;
      transition run_out
        first running
        accept after 1 [SI::min]
        do assign vars.badge_scanned := false
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc1_3_timer; }
    }
    first [1] uc1_3_timer.stop_timer then [1] uc1_4;
    first [1] uc1_3_timer.run_out then [1] uc1_3_rescan;
    action uc1_3_rescan { doc /* "Scan badge, or check the scanner" displayed, and the scanner told to scan
      * again */
      // initialize's UC1.3a show:  "Scan Badge, or Check Scanner"
      assign vars.'message' := Scenario_Message::Scan_Badge_Or_Check_Scanner;
    }
    then wait_for_badge;
    action uc1_3 { doc /* Clinician scans own badge */ }
    action uc1_4 { doc /* Clinician is authenticated to operate PCA pump (Exception Case:
      * Clinician Authentication Failure) */
      // initialize's UC1.4 authenticate clinician
      assign vars.clinician_ok := vars.clinician_authentic;
    }
    then decide check_clinician_authentication {
      doc /* initialize's Check Clinician Authentication */
    }
      if vars.clinician_authentic then ask_wristband;
      if not vars.clinician_authentic then ec14;
    include use case ec14 : Clinician_Authentication_Failure {
      ref part :>> vars = Normal_Operation::vars;
    }
    then initialization_failure;
    merge ask_wristband { doc /* EC24 comes back here */ }
    then action uc1_5_ask { doc /* Clinician is asked to scan the patient's wristband */
      // initialize's show:  "Scan Patient Wristband"
      assign vars.'message' := Scenario_Message::Scan_Patient_Wristband;
    }
    then state uc1_5_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the wristband's scan,
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Wristband_Scan;
        then running;
      state running {
        do uc1_5;
      }
      transition stop_timer
        first running
        accept Wristband_Scanned via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Wristband_Scan
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc1_5_timer; }
    }
    first [1] uc1_5_timer.stop_timer then [1] uc1_6;
    first [1] uc1_5_timer.run_out then [1] ec24_wristband;
    include use case ec24_wristband : Inactivity_Timeout {
      ref part :>> vars = Normal_Operation::vars;
    }
    then ask_wristband;
    action uc1_5 { doc /* Clinician scans patient information (wristband) (Exception Case: Inactivity
      * Timeout) */ }
    action uc1_6 { doc /* Patient is authenticated to receive medical care (Exception Case:
      * Patient Authentication Failure) */
      // initialize's UC1.6 authenticate patient
      assign vars.patient_ok := vars.patient_authentic;
    }
    then decide check_patient_authentication { doc /* initialize's Check Patient Authentication */ }
      if vars.patient_authentic then ask_label;
      if not vars.patient_authentic then ec15;
    include use case ec15 : Patient_Authentication_Failure {
      ref part :>> vars = Normal_Operation::vars;
    }
    then initialization_failure;
    merge ask_label { doc /* EC24 comes back here */ }
    then action uc1_7_ask { doc /* Clinician is asked to scan the drug's label */
      // initialize's Show:  "Scan Drug Label"
      assign vars.'message' := Scenario_Message::Scan_Drug_Label;
    }
    then state uc1_7_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the label's scan,
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Label_Scan;
        then running;
      state running {
        do uc1_7;
      }
      transition stop_timer
        first running
        accept Label_Scanned via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Label_Scan
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc1_7_timer; }
    }
    first [1] uc1_7_timer.stop_timer then [1] uc1_8;
    first [1] uc1_7_timer.run_out then [1] ec24_label;
    include use case ec24_label : Inactivity_Timeout {
      ref part :>> vars = Normal_Operation::vars;
    }
    then ask_label;
    action uc1_7 { doc /* Clinician scans drug information and patient's prescription from drug
      * container (vial) (Exception Case: Inactivity Timeout) */ }
    action uc1_8 { doc /* Prescription is authenticated for the patient (Exception Case:
      * Prescription Authentication Failure) */ }
    then decide check_Rx_authentication { doc /* initialize's Check Rx Authentication */ }
      if vars.Rx_authentic then uc1_9;
      if not vars.Rx_authentic then ec16;
    include use case ec16 : Prescription_Authentication_Failure;
    then initialization_failure;
    action uc1_9 { doc /* PCA pump compares prescription with its drug library (Exception Cases:
      * Drug Library Soft Limit, which includes Inactivity Timeout, and Drug Library Hard Limit) */ }
    then decide drug_in_library { doc /* UC1.9's OrFork5966 (the UC1.9 drug library check stub) */ }
      if vars.drug_in_library then ec3;
      if not vars.drug_in_library then initialization_failure;
    include use case ec3 : Drug_Library_Hard_Limit {
      doc /* the EC3 hard limit stub:  EC3 decides (its OrFork1718) */
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide hard_limit_ended {
      doc /* the EC3 hard limit stub's ends:  to EC2, Soft Limit, or Hard Limit Violated */
    }
      if vars.hard_ok then ec2;
      if not vars.hard_ok then initialization_failure;
    include use case ec2 : Drug_Library_Soft_Limit {
      doc /* the EC2 soft limit stub, after EC3 hard limit's exit to EC2:  EC2 decides (its
        * OrFork940 and OrFork973) */
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide soft_limit_ended {
      doc /* the EC2 soft limit stub's ends:  Rx okay (soft limits okay, or exceeded and
        * approved), to UC1.9's end Rx okay;  or Soft Limit Rejected:  Rx_ok, which EC2 sets */
    }
      if vars.Rx_ok then uc1_9_ready;
      if not vars.Rx_ok then initialization_failure;
    action uc1_9_ready { doc /* PCA pump gets ready to infuse the approved prescription, at its
      * rates */
      // UC1.9's UC1.9 get ready to infuse (not in the Requirements):  what priming (UC1.12) and
      // infusing (UC1.14) need first
      assign vars.Rx_ready := true;
    }
    then ask_vial;
    merge ask_vial { doc /* EC24 comes back here */ }
    then action uc1_10_ask { doc /* Clinician is asked to insert the vial, close the door, and attach the
      * infusion set (uc1_11) */
      // initialize's UC1.10 show:  "Insert Vial, Close Door, and Attach Infusion Set"
      assign vars.'message' := Scenario_Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set;
    }
    then state uc1_10_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the door's closing,
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Door_Closing;
        then running;
      state running {
        do uc1_10;
      }
      transition stop_timer
        first running
        accept Door_Closed via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Door_Closing
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc1_10_timer; }
    }
    first [1] uc1_10_timer.stop_timer then [1] uc1_11;
    first [1] uc1_10_timer.run_out then [1] ec24_vial;
    include use case ec24_vial : Inactivity_Timeout {
      ref part :>> vars = Normal_Operation::vars;
    }
    then ask_vial;
    action uc1_10 { doc /* Clinician puts drug vial into the reservoir and closes and locks the
      * door (Exception Case: Inactivity Timeout) */
      // initialize's UC1.10a insert vial and UC1.10b close door (door:=Closed)
      first start;
      then assign vars.vial_inserted := true;
      then assign vars.door_closed := true;
      then done;
    }
    action uc1_11 { doc /* Clinician attaches infusion tube and needle to pump */
      // initialize's UC1.11 attach tube
      assign vars.tube_attached := true;
    }
    then include use case uc1_12 : Prime_Pump {
      doc /* Clinician primes pump (Exception Cases: Pump Priming Failure and Inactivity Timeout) */
      // the UC1.12 prime stub:  UC9 elaborates this step, and includes EC6 and EC24
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide primed {
      doc /* the UC1.12 prime stub's ends:  UC1.12end (primed in time), or Prime Failed */
    }
      if vars.bad_prime then initialization_failure;
      if not vars.bad_prime then ask_needle;
    merge ask_needle { doc /* EC24 comes back here */ }
    then action uc1_13_ask { doc /* Clinician is asked to insert the needle, then press the Start button */
      // initialize's UC1.13 show:  "Insert Needle, Then Press Start"
      assign vars.'message' := Scenario_Message::Insert_Needle_Then_Press_Start;
    }
    then state uc1_13_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the Start button (uc1_14),
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Start_Infusion;
        then running;
      state running {
        do uc1_13;
      }
      transition stop_timer
        first running
        accept Start_Pressed via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Start_Infusion
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc1_13_timer; }
    }
    first [0..1] uc1_13_timer.stop_timer then [1] resume_join;
    first [1] uc1_13_timer.run_out then [1] ec24_needle;
    include use case ec24_needle : Inactivity_Timeout {
      ref part :>> vars = Normal_Operation::vars;
    }
    then ask_needle;
    action uc1_13 { doc /* Clinician inserts infusion needle into patient's vein (Exception Case:
      * Inactivity Timeout) */
      // initialize's UC1.13 insert needle
      assign vars.needle_in_vein := true;
    }
    merge resume_join { doc /* initialize's resume join:  UC1.20, resuming after stop (UC7) */ }
    then action uc1_14 { doc /* Clinician presses Start button to begin basal-rate infusion (Exception
      * Case: Inactivity Timeout) */
      // initialize's UC1.14 start button
      first start;
      then assign vars.phase := Phase::Operating;
      then assign vars.'message' := Scenario_Message::Infusing_Basal_Rate;
      then assign vars.pump_rate := PumpingMode::Basal;
      then done;
      assert constraint post_UC1_2_14_end {
        doc /* when uc1_14 is done:  initialize's end point UC1.2-14 end, and operate's start point
          * initialize finished */
        vars.power_on and not vars.POSTfail and not vars.AudioFail and vars.Rx_ok and
          vars.Rx_ready and vars.clinician_ok and vars.door_closed and vars.hard_ok and vars.needle_in_vein and
          vars.patient_ok and vars.phase == Phase::Operating and vars.primed and
          vars.tube_attached and vars.vial_inserted and vars.pump_rate == PumpingMode::Basal
      }
    }
    then operating;
    merge initialization_failure {
      doc /* initialize's AuthenticationFailureJoin, to its end Initialization Failure */
      assert constraint at_Initialization_Failure {
        doc /* when it is reached:  initialize's end point Initialization Failure */
        not vars.clinician_authentic or not vars.patient_authentic or not vars.Rx_authentic or
          not vars.drug_in_library or not vars.hard_ok or
          (vars.soft_limit and not vars.approve_soft_limit) or vars.POSTfail or vars.AudioFail or
          not vars.primed
      }
    }
    then exception_case_join;

    // operate (UC1.15-16):  infusing basal rate until an error, the stop button, or a bolus
    // request;  a bolus (UC2, UC3) or a resumed hazard (UC4-5, EC8, EC18) loops back
    merge operating { doc /* operate's OrJoin254 */ }
    then action uc1_15 { doc /* Bolus dose infused upon request; see Use Case: Bolus Infusion */
      // operate's detect error?
      assign vars.error_detected := vars.error_exists;
    }
    then decide error_occurs { doc /* operate's error occurs */ }
      if vars.error_detected then exceptions;
      if not vars.error_detected then press_stop_button;
    decide press_stop_button { doc /* operate's press stop button */ }
      if vars.stop_button then stopped;
      if not vars.stop_button then press_patient_button;
    decide press_patient_button { doc /* operate's press patient button */ }
      if vars.patient_bolus_request then uc2;
      if not vars.patient_bolus_request then clinician_bolus;
    include use case uc2 : Patient_Requested_Bolus {
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide patient_bolus_ended {
      doc /* the UC2 stub's ends:  resume basal rate, or EC13 Maximum Safe Dose */
    }
      if not vars.maximum_safe_dose then operating;
      if vars.maximum_safe_dose then exceptions;
    decide clinician_bolus {
      doc /* operate's clinician bolus;  no request:  UC1.15 continue basal */
    }
      if vars.clinician_bolus_request then uc3;
      if not vars.clinician_bolus_request then operating;
    include use case uc3 : Clinician_Requested_Bolus {
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide clinician_bolus_ended {
      doc /* the UC3 stub's ends:  pump basal rate, or EC13 Maximum Safe Dose */
    }
      if not vars.maximum_safe_dose then operating;
      if vars.maximum_safe_dose then exceptions;

    // the exception stub:  each hazard's use case, then resume infusion or halt
    merge exceptions {
      doc /* operate's OrJoin3613, into the exception stub */
      assert constraint at_exceptions {
        doc /* when it is reached:  there is a hazard, detected, or the maximum dose reached in a
          * bolus, so vars.hazard is not No_Hazard */
        vars.error_detected or vars.maximum_safe_dose
      }
    }
    then decide which_exception {
      doc /* exception's OrFork4916:  each branch's condition is !maximum_safe_dose in the map,
        * but EC13's, maximum_safe_dose;  here, the hazard
        * there is, the first if several (Scenario_State's hazard) */
    }
      if vars.hazard == Hazard::External then uc4;
      if vars.hazard == Hazard::Over_Flow then ec7;
      if vars.hazard == Hazard::Under_Flow then ec8;
      if vars.hazard == Hazard::Pump_Overheated then ec9;
      if vars.hazard == Hazard::Downstream_Occlusion then ec10;
      if vars.hazard == Hazard::Upstream_Occlusion then ec11;
      if vars.hazard == Hazard::Air_In_Line then ec12;
      if vars.hazard == Hazard::Network_Failure then ec18;
      if vars.hazard == Hazard::Reservoir_Low then ec20;
      if vars.hazard == Hazard::Reservoir_Empty then ec21;
      if vars.hazard == Hazard::Maximum_Dose then ec13;
    include use case uc4 : Externally_Detected_Hazard {
      ref part :>> vars = Normal_Operation::vars;
    }
    then uc5;
    include use case uc5 : Resume_After_Externally_Detected_Hazard {
      ref part :>> vars = Normal_Operation::vars;
    }
    then decide safe_to_resume { doc /* UC4-5's OrFork3814 (the UC4-5 stub's ends) */ }
      if vars.safe_to_resume then resume_infusion;
      if not vars.safe_to_resume then error_halt;
    include use case ec7 : Over_Flow_Rate_Alarm {
      ref part :>> vars = Normal_Operation::vars;
    }
    then error_halt;
    include use case ec8 : Under_Flow_Rate_Warning;
    then resume_infusion;
    include use case ec9 : Pump_Overheating;
    then error_halt;
    include use case ec10 : Downstream_Occlusion;
    then error_halt;
    include use case ec11 : Upstream_Occlusion;
    then error_halt;
    include use case ec12 : Air_In_Line_Embolism;
    then error_halt;
    include use case ec13 : Maximum_Safe_Dose {
      doc /* the EC13 stub, to exception's end Max Drug Stop, and operate's OrJoin before its end UC1.16-19 */
      ref part :>> vars = Normal_Operation::vars;
    }
    then stopped;
    include use case ec18 : Network_Failure;
    then resume_infusion;
    include use case ec20 : Reservoir_Low {
      doc /* the EC20 stub, to exception's end Low Reservoir Stop, and operate's OrJoin before its end
        * UC1.16-19 */
      ref part :>> vars = Normal_Operation::vars;
    }
    then stopped;
    include use case ec21 : Reservoir_Empty;
    then error_halt;
    merge resume_infusion { doc /* exception's OrJoin5053, to its end Resume Infusion */ }
    then operating;
    merge error_halt {
      doc /* exception's OrJoin4978, to its end error halt (operate's Error Stop) */
    }
    then exception_case_join;

    // terminate (UC1.17-19):  stopped, the clinician resumes (UC7) or ends the infusion;  an
    // initialization failure or an error halt ends it the same way (UC1's Exception Case Join)
    merge stopped { doc /* operate's OrJoin before UC1.16-19:  Stop pressed, or pressed at EC13's or
      * EC20's KVO rate */ }
    then action uc1_16 { doc /* Clinician presses Stop button to halt infusion */
      // terminate's stop pumping
      assign vars.pump_rate := PumpingMode::Off;
      assert constraint post_UC1_16_19 {
        doc /* when uc1_16 is done:  operate's end point UC1.16-19 and terminate's start point from
          * UC1.16, stop_button */
        vars.stop_button
      }
    }
    then decide resume_after_stop { doc /* terminate's OrFork3516 */ }
      if vars.resume_infusion then uc7;
      if not vars.resume_infusion then exception_case_join;
    include use case uc7 : Resume_Infusion {
      ref part :>> vars = Normal_Operation::vars;
    }
    then resume_join;
    merge exception_case_join {
      doc /* UC1's Exception Case Join, merged with terminate's path to UC1.17:  the map's
        * exception path repeats UC1.17-19 (remove needle, flush, turn off power) */
    }
    then action uc1_17 { doc /* Clinician removes infusion needle from patient's vein, and infusion
      * tube from pump */
      // terminate's UC1.17 remove needle (and the UC1 map's remove needle)
      first start;
      then assign vars.needle_in_vein := false;
      then assign vars.tube_attached := false;
      then done;
    }
    then include use case uc8 : Flush_Pump {
      doc /* the UC1.18 Flush stub */
      ref part :>> vars = Normal_Operation::vars;
    }
    then action s18 { doc /* Clinician removes drug vial, returning remaining drug to pharmacy */ }
    then action uc1_19 { doc /* Clinician turns off PCA pump power. */
      // terminate's UC1.19 turn off (and the UC1 map's turn off power)
      assign vars.power_on := false;
    }
    then done;
  }

  use case def <UC2> Patient_Requested_Bolus :> Scenario_Use_Case {
    doc /* This use case describes operation when the patient requests an extra dose of drug. */
    subject pump : PCA_Pump_System;
    actor patient : Patient;
    objective {
      frame concern g1 : Enough_Drug;
      frame concern g2 : Not_Too_Much_Drug;
      assume constraint { doc /* Steps 1 to 14 of Normal Operation Use Case completed */ }
      assume constraint { doc /* Basal rate being infused */ }
      assume constraint { doc /* Prescribed minimum time between boluses has elapsed */ }
      require constraint { doc /* Resume basal rate infusion */ }
    }
    ref part :>> vars;  // redefined, to be named where EC1 is included
    attribute prescription : iPCA_Types::Prescription { doc /* the patient's */ }
    attribute bolus_duration : ISQBase::DurationValue =
        prescription.vtbi / prescription.patient_bolus_rate {
      doc /* how long the VTBI takes at the bolus rate:  Rate_Controller's pb_duration */ }

    first start;
    then action uc2_1 { doc /* Patient presses bolus request button */ }
    then action uc2_2 { doc /* Time since last bolus compared with prescribed minimum time between
      * boluses (Exception Case: Bolus Request Too Soon) */ }
    then decide too_soon { doc /* UC2's OrFork604 */ }
      if vars.patient_bolus_request_too_soon then ec1;
      if not vars.patient_bolus_request_too_soon then withheld;
    include use case ec1 : Bolus_Request_Too_Soon {
      ref part :>> vars = Patient_Requested_Bolus::vars;
    }
    then finished;
    decide withheld { doc /* UC2's OrFork withheld:  a bolus that would pass the maximum safe dose is not begun
      * (R4.2.0(5)) */ }
      if vars.bolus_withheld then uc2_withheld;
      if not vars.bolus_withheld then uc2_3;
    action uc2_withheld { doc /* Max dose warning sounded, displayed and recorded;  no bolus:  infusion goes on
      * at its current rate */ }
    then finished;
    action uc2_3 { doc /* If not too soon, begin infusing VTBI (Exception Case: Maximum Safe
      * Dose) */ }
    then state uc2_3_timer {
      doc /* UC2's timer U2.3 infuse VTBI:  it runs until the VTBI is infused, or the maximum safe dose is
        * reached.  Either way it terminates */
      entry; then running;
      state running;
      transition run_out
        first running
        accept after bolus_duration
        then finish;
      transition reach_maximum
        first running
        accept Maximum_Dose_Reached via pump
        do assign vars.maximum_safe_dose := true
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc2_3_timer; }
    }
    first [1] uc2_3_timer.run_out then [1] uc2_4;
    first [0..1] uc2_3_timer.reach_maximum then [1] finished;  // to EC13, in UC1
    action uc2_4 { doc /* After prescribed volume-to-be-infused (VTBI) has been infused, resume
      * basal rate infusion */ }
    then finished;
    merge finished { doc /* UC2's OrJoin619, to resume basal rate, and its end EC13 */ }
    then done;
  }

  use case def <UC3> Clinician_Requested_Bolus :> Scenario_Use_Case {
    doc /* This use case describes operation when the clinician requests an extra dose of drug. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g1 : Enough_Drug;
      frame concern g2 : Not_Too_Much_Drug;
      assume constraint { doc /* Steps 1 to 14 of Normal Operation Use Case completed */ }
      assume constraint { doc /* Basal rate being infused */ }
      require constraint { doc /* Resume basal rate infusion */ }
    }

    ref part :>> vars;  // redefined, to be named where EC14 and EC24 are included
    attribute bolus_duration : ISQBase::DurationValue {
      doc /* what the clinician chose (uc3_1), or, choosing none, the prescription's:  Rate_Controller's
        * square_duration */ }
    attribute remaining : ISQBase::DurationValue { doc /* what is left of it:  its square_remaining */ }
    attribute running_since : Domain::TimeInSeconds {
      doc /* when uc3_3_timer last began to run:  its tla */ }

    first start;
    then action s1 { doc /* Clinician scans own badge */ }
    then action s2 { doc /* Clinician is authenticated to operate PCA pump (Exception Case:
      * Clinician Authentication Failure) */ }
    then decide check_clinician_authentication { doc /* not in the map, nor are s1 and s2 (left out on purpose,
      * 2026-12-31) */ }
      if vars.clinician_authentic then uc3_2_ask;
      if not vars.clinician_authentic then ec14;
    include use case ec14 : Clinician_Authentication_Failure {
      doc /* no bolus;  basal rate infusion goes on */
      ref part :>> vars = Clinician_Requested_Bolus::vars;
    }
    then finished;
    action uc3_2_ask { doc /* Clinician is asked to press the Start button to begin the bolus */ }
    then state uc3_2_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the Start button (uc3_2),
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Start_Bolus;
        then running;
      state running {
        do uc3_1_or_not;
      }
      transition stop_timer
        first running
        accept Start_Pressed via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Start_Bolus
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc3_2_timer; }
    }
    first [1] uc3_2_timer.stop_timer then [1] uc3_2;
    first [1] uc3_2_timer.run_out then [1] ec24;
    include use case ec24 : Inactivity_Timeout {
      doc /* no bolus;  the pump is left at the KVO rate */
      ref part :>> vars = Clinician_Requested_Bolus::vars;
    }
    then finished;
    action uc3_1_or_not { doc /* before pressing Start, the clinician may choose a duration */
      first start;
      then decide choose_duration {
        doc /* UC3's OrFork5914:  the clinician chooses a duration, or not (each condition true) */
      }
        if true then uc3_1;
        if true then duration_chosen;
      action uc3_1 { doc /* Clinician (optionally) sets duration of bolus infusion on Control
        * Panel */ }
      then duration_chosen;
      merge duration_chosen { doc /* UC3's OrJoin5931 */ }
      then done;
    }
    action uc3_2 { doc /* Clinician requests bolus infusion on Control Panel, by pressing the
      * Start Button (Exception Case: Inactivity Timeout).  With a duration outside
      * its limits (R4.3.0(5), (6)), the bolus is refused, basal rate infusion goes on, and the
      * Control Panel says so (decided 2026-12-29;  the Requirements and the map don't say) */ }
    then action uc3_3 { doc /* Begin infusing bolus at rate so that prescribed VTBI is infused over
      * the duration selected by the clinician, interrupted by a patient-requested bolus, and
      * resumed
      * afterward. (Exception Case: Maximum Safe Dose) */
      // UC3's UC3.3 begin clinician bolus (pump_rate:=square)
      assign vars.pump_rate := PumpingMode::Clinician_Bolus;
    }
    then state uc3_3_timer {
      doc /* UC3's timer U3.3 infuse VTBI:  it runs for the bolus's duration, or until the maximum safe dose
        * is reached.  A patient's bolus suspends it (R4.3.0(3)):  what is left of the duration runs once
        * that has been infused.  Either way it terminates */
      entry assign remaining := bolus_duration;
        then running;
      state running {
        entry assign running_since := seconds(localClock.currentTime);
      }
      state suspended;
      transition suspend
        first running
        accept Patient_Bolus_Begun via pump
        do action {
          first start;
          then assign remaining := remaining -
            (seconds(localClock.currentTime) - running_since) * 1 [SI::s];
          then assign vars.pump_rate := PumpingMode::Patient_Bolus;
          then done;
        }
        then suspended;
      transition resume
        first suspended
        accept Patient_Bolus_Ended via pump
        do assign vars.pump_rate := PumpingMode::Clinician_Bolus
        then running;
      transition run_out
        first running
        accept after remaining
        do assign vars.maximum_safe_dose := false
        then finish;
      transition reach_maximum
        first running
        accept Maximum_Dose_Reached via pump
        do assign vars.maximum_safe_dose := true
        then finish;
      transition reach_maximum_suspended
        first suspended
        accept Maximum_Dose_Reached via pump
        do assign vars.maximum_safe_dose := true
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc3_3_timer; }
    }
    first [1] uc3_3_timer.run_out then [1] uc3_4;
    first [0..1] uc3_3_timer.reach_maximum then [1] finished;  // to EC13, in UC1
    first [0..1] uc3_3_timer.reach_maximum_suspended then [1] finished;
    action uc3_4 { doc /* When the duration ends, resume basal rate infusion */
      // UC3's UC3.4 resume basal rate
      assign vars.pump_rate := PumpingMode::Basal;
    }
    then finished;
    merge finished { doc /* UC3's ends, pump basal rate and EC13, and EC14's and EC24's */ }
    then done;
  }

  use case def <UC4> Externally_Detected_Hazard :> Scenario_Use_Case {
    doc /* This use case describes operation when a control application, executed by a network
      * supervisor, determines a hazard may exist by monitoring other networked devices such as
      * pulse oximeters, respiration monitors, or electrocardiograms. */
    subject pump : PCA_Pump_System;
    actor control_application : PCA_Control_App { doc /* Control Application (on Network
      * Supervisor) */ }
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      frame concern g3 : Hazards_Notified;
      assume constraint { doc /* Steps 1 to 14 of Normal Operation Use Case completed */ }
      assume constraint { doc /* Basal rate or bolus rate being infused */ }
      assume constraint { doc /* PCA pump communicating with Control Application over network */ }
      assume constraint { doc /* Monitoring device(s) communicating with Control Application over
        * network */ }
      assume constraint { doc /* Control Application app initialized and registered to PCA pump and
        * monitoring devices */ }
      require constraint { doc /* KVO rate infusion */ }
    }
    first start;
    then action uc4_1 { doc /* Control Application determines that a patient-hazard may be
      * occurring */ }
    then action uc4_2 { doc /* Control Application issues alarm which displays and sounds on the
      * Clinician Console */ }
    then action uc4_3 { doc /* Control Application signals PCA pump to switch to KVO infusion
      * rate */ }
    then action uc4_4 { doc /* PCA pump switches to KVO infusion rate */
      // UC4-5's UC4.4 pump KVO rate
      assign vars.pump_rate := PumpingMode::KVO;
    }
    then action uc4_5 { doc /* PCA pump signals Control Application that it has switched to KVO rate
      * infusion */
      // UC4-5's U4.5 Signal Control Application of KVO
      assign vars.pump_rate := PumpingMode::KVO;
    }
    then action uc4_6 { doc /* Display "Hazard Detected by Control Application, pump rate=KVO" on
      * Control Panel and Clinician Console */ }
    then done;
  }

  use case def <UC5> Resume_After_Externally_Detected_Hazard :> Scenario_Use_Case {
    doc /* This use case describes operation when the infusion rate had been switched to KVO because
      * a Control Application determined a hazard may exist, and the clinician has determined it is
      * safe to return to normal operation. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g1 : Enough_Drug;
      assume constraint { doc /* Control Application determined a hazard may exist */ }
      assume constraint { doc /* Clinician notified of hazard by alarm on Clinician Console */ }
      assume constraint { doc /* PCA pump switched to KVO infusion rate */ }
      require constraint { doc /* Normal operation resumed */ }
    }

    first start;
    then action uc5_1 { doc /* Clinician checks patient vital signs */ }
    then action uc5_2 { doc /* Clinician determines it is safe to resume prescribed infusion, or
      * stops pump */ }
    then decide safe_to_resume { doc /* UC4-5's OrFork3814:  is safe, or is not (error stop) */ }
      if vars.safe_to_resume then uc5_3;
      if not vars.safe_to_resume then finished;
    action uc5_3 { doc /* Clinician clears Control Application-generated alarm on Clinician
      * Console */ }
    then action uc5_4 { doc /* Clinician presses Start button on PCA pump to resume prescribed
      * infusion (the Requirements' UC5.4 has the Control Application signal it, over the
      * network:  removed 2026-12-28) */ }
    then action uc5_5 { doc /* PCA pump resumes prescribed infusion */
      // UC4-5's U5.5 Resume Prescribed Infusion, at the basal rate
      assign vars.pump_rate := PumpingMode::Basal;
    }
    then action uc5_6 { doc /* PCA pump signals Control Application and Control Panel of
      * resumption */ }
    then action uc5_7 { doc /* Control Application indicates normal operation has resumed on
      * Clinician Console */ }
    then finished;
    merge finished { doc /* UC4-5's ends, normal operation and error stop */ }
    then done;
  }

  use case def <UC6> Audible_Alarm_Inactivation :> Scenario_Use_Case {
    doc /* The Clinician using the Control Panel, or the Clinician Console, may inactive audible
      * alarm indication either temporarily or indefinitely.  (Console-Initiated Audible Alarm
      * Inactivation.)  Alternate success scenario:  all alarms and warnings are cancelled upon
      * pressing the stop button. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g3 : Hazards_Notified;
      assume constraint { doc /* Normal operation */ }
      require constraint { doc /* Audible alarm on PCA pump inactivated */ }
      require constraint { doc /* Visual indication of audible alarm inactivation */ }
      assume constraint Active_Alarm {
        doc /* UC6's start point Active Alarm:  alarm_inactivation=normal */
        vars.alarm_inactivation == AlarmInactivation::On
      }
      require constraint Alarm_Re_activated {
        doc /* UC6's end point Alarm Re-activated:  alarm_inactivation=normal */
        vars.alarm_inactivation == AlarmInactivation::On
      }
    }
    ref use case normal_operation : Normal_Operation {
      doc /* the normal operation whose alarms the clinician suspends, perhaps
        * remotely:  UC1 does not include UC6 */
    }
    ref part :>> vars = normal_operation.vars;

    first start;
    then action uc6_1 { doc /* Clinician using the Control Panel, or the Clinician Console, tells
      * device to inactivate audible alarms either temporarily or indefinitely */ }
    then action uc6_3 { doc /* PCA pump inactivates audible alarms */
      // UC6's UC6.3 Inactivate Audible Alarms
      assign vars.alarm_inactivation := vars.inactivation_choice;
    }
    then action uc6_4 { doc /* PCA pump indicates audible alarm inactivation to both the Control
      * Panel and the Clinician Console */ }
    then decide temporary {
      doc /* UC6's OrFork4216:  audible alarms suspended (suspended_sound, Audio_Paused), or not */
    }
      if vars.alarm_inactivation == AlarmInactivation::Audio_Paused then reactivation_timer;
      if not (vars.alarm_inactivation == AlarmInactivation::Audio_Paused)
        then clinician_reactivates;
    state reactivation_timer {
      doc /* UC6's reactivation timer:  the clinician reactivates the alarms first, or the pause, Delta_ap =
        * 10 minutes, elapses (the map's variable clinician_reactivates says which).  Either way it
        * terminates */
      entry; then running;
      state running;
      transition stop_timer
        first running
        accept Alarms_Reactivated via pump
        then finish;
      transition run_out
        first running
        accept after 10 [SI::min]
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = reactivation_timer; }
    }
    first [0..1] reactivation_timer.stop_timer then [1] clinician_reactivates;
    first [1] reactivation_timer.run_out then [1] uc6_6;
    action uc6_6 { doc /* If temporary, alarm reactivates after alarm pause duration
      * Delta_ap = 10 minutes */
      // UC6's UC6.6 Pump Reactivates Alarm, after OrJoin4348
      assign vars.alarm_inactivation := AlarmInactivation::On;
    }
    then reactivated;
    merge clinician_reactivates { doc /* UC6's OrJoin4272 */ }
    then action uc6_5a { doc /* Clinician may reactivate audible alarm from either the Control
      * Panel, or the Clinician Console */
      // UC6's UC6.6 Pump Reactivates Alarm, after OrJoin4348
      assign vars.alarm_inactivation := AlarmInactivation::On;
    }
    then reactivated;
    merge reactivated { doc /* UC6's OrJoin4348, then UC6.6 Pump Reactivates Alarm */ }
    then done;
  }

  use case def <UC7> Resume_Infusion :> Scenario_Use_Case {
    doc /* Resume infusion after stop. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      assume constraint { doc /* Infusion Halted by Stop Button */ }
      require constraint { doc /* Resume previous normal operation */ }
      assume constraint UC7_Resume_After_Stop {
        doc /* terminate's end point UC7 Resume After Stop:  pump_rate=zero */
        vars.pump_rate == PumpingMode::Off
      }
    }
    first start;
    then action s1 { doc /* Clinician presses Start Button */ }
    then action s2 { doc /* Previous normal operation resumes */ }
    then done;
  }

  use case def <UC8> Flush_Pump :> Scenario_Use_Case {
    doc /* Flush drug from pump after removal of needle before turning off. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      assume constraint { doc /* Infusion Halted by Stop Button */ }
      assume constraint { doc /* Needle Removed From Patient */ }
      assume constraint { doc /* Infusion Tube Removed From Pump */ }
      require constraint { doc /* Drug Flushed from Pump */ }
      assume constraint Start_UC1_18_Flush {
        doc /* UC8's start point Start UC1.18 Flush:  !needle_in_vein and !tube_attached */
        not vars.needle_in_vein and not vars.tube_attached
      }
      require constraint Finish_UC1_18_Flush {
        doc /* UC8's end point Finish UC1.18 Flush:  !needle_in_vein and !vial_inserted and
          * !tube_attached and pump_rate=zero and flushed and !flushing_liquid */
        not vars.needle_in_vein and not vars.vial_inserted and not vars.tube_attached and
          vars.pump_rate == PumpingMode::Off and vars.flushed and not vars.flushing_liquid
      }
    }
    first start;
    then action uc8_1 { doc /* Clinician presses Stop Button again */
      // UC8's UC8.1 Press Stop Button Again
      assign vars.pump_rate := PumpingMode::Off;
    }
    then action uc8_2 { doc /* Message displayed to replace drug vial with flushing liquid */ }
    then action uc8_3_remove { doc /* Clinician removes current drug in reservoir */
      // UC8's UC8.3 Clinician replaces drug in reservoir with flushing liquid (removes the drug)
      assign vars.vial_inserted := false;
    }
    then action s4 { doc /* Clinician scans drug to be used for flush and checks that it is
      * correct */ }
    then action uc8_3_place { doc /* Clinician places flush liquid into the reservoir */
      // UC8's UC8.3 Clinician replaces drug in reservoir with flushing liquid (places the flushing
      // liquid)
      assign vars.flushing_liquid := true;
    }
    then action uc8_4 { doc /* Clinician presses Flush Button */ }
    then action uc8_5 { doc /* Pump flushing liquid until Clinician presses Stop Button */ }
    then action uc8_6 { doc /* Message displayed to remove flushing liquid, then turn off power */
      // UC8's UC8.6 show "remove flushing liquid and turn off power"
      assign vars.flushed := true;
    }
    then action uc8_7 { doc /* Clinician removes flushing liquid */
      // UC8's UC8.7 Clinician removes flushing liquid
      assign vars.flushing_liquid := false;
    }
    then done;
  }

  use case def <UC9> Prime_Pump :> Scenario_Use_Case {
    doc /* Pump drug through tube and needle to expel any residual air after loading drug into
      * reservoir.  (Its precondition and postcondition, which the Requirements copy from Flush
      * Pump, are corrected:  see the package's doc.) */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      assume constraint Not_Infusing {
        doc /* Infusion not begun (the Requirements have UC8's, "Infusion Halted by Stop Button") */
        vars.pump_rate == PumpingMode::Off
      }
      assume constraint Rx_Ready {
        doc /* Pump ready to infuse the approved prescription:  UC9's start point UC1.12start,
          * Rx_ready (not in the Requirements) */
        vars.Rx_ready
      }
      assume constraint { doc /* Needle Removed From Patient */ }
      assume constraint Tube_Attached {
        doc /* Infusion tube attached to pump (the Requirements have UC8's, "Infusion Tube Removed
          * From Pump") */
        vars.tube_attached
      }
      require constraint {
        doc /* If primed in time, tube and needle filled with drug, residual air expelled (the
          * Requirements have UC8's, "Drug Flushed from Pump") */
      }
      require constraint Still_Not_Infusing {
        doc /* Infusion still not begun, whether primed, or the clinician was inactive (EC24) */
        vars.pump_rate == PumpingMode::Off
      }
      require constraint UC1_12end {
        doc /* UC9's end point UC1.12end (primed in time):  primed */
        not vars.bad_prime implies vars.primed
      }
      require constraint Prime_Failed {
        doc /* UC9's end point Prime Failed:  !primed */
        vars.bad_prime implies not vars.primed
      }
    }
    ref part :>> vars;  // redefined, to be named where EC6 and EC24 are included

    first start;
    then ask_start;
    merge ask_start { doc /* EC24 comes back here */ }
    then action uc9_1 { doc /* Message displayed to start priming */
      // UC9's UC9.1 show:  "Prime Pump"
      assign vars.'message' := Scenario_Message::Prime_Pump;
    }
    then state uc9_2_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the Start button (uc9_2),
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Start_Priming;
        then running;
      state running;
      transition stop_timer
        first running
        accept Start_Pressed via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Start_Priming
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc9_2_timer; }
    }
    first [1] uc9_2_timer.stop_timer then [1] uc9_2;
    first [1] uc9_2_timer.run_out then [1] ec24;
    include use case ec24 : Inactivity_Timeout {
      ref part :>> vars = Prime_Pump::vars;
    }
    then ask_start;
    action uc9_2 { doc /* Clinician presses Start Button (Exception Case: Inactivity Timeout) */
      // UC9's UC9.2 Clinician presses Start button
    }
    then state uc9_3_timer {
      doc /* UC9's timer UC9.3 Pump drug until stop button:  the Stop button (uc9_4), or Delta_prime = 6
        * seconds without it (RA(2)).  Either way it terminates */
      entry; then running;
      state running {
        do uc9_3;
      }
      transition stop_timer
        first running
        accept Stop_Pressed via pump
        do assign vars.bad_prime := false
        then finish;
      transition run_out
        first running
        accept after 6 [SI::s]
        do assign vars.bad_prime := true
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = uc9_3_timer; }
    }
    first [1] uc9_3_timer.stop_timer then [1] uc9_4;
    first [1] uc9_3_timer.run_out then [1] ec6;
    action uc9_3 { doc /* Pump drug until Clinician presses Stop Button (time-out Exception
      * Case: Pump Priming Failure) */ }
    include use case ec6 : Pump_Priming_Failure {
      ref part :>> vars = Prime_Pump::vars;
    }
    then finished;
    action uc9_4 { doc /* Clinician presses Stop Button before priming time-out */
      // UC9's UC9.4 Clinician Presses stop button
      assign vars.primed := not vars.bad_prime;
    }
    then action uc9_5 { doc /* Stop pumping */ }
    then action uc9_6 { doc /* Message displayed that priming was successful */ }
    then finished;
    merge finished { doc /* UC9's ends, UC1.12end and Prime Failed */ }
    then done;
  }

  // ---------------------------------------------------------------- exception cases (3.2)

  use case def <EC1> Bolus_Request_Too_Soon :> Scenario_Use_Case {
    doc /* A bolus is requested prior to prescribed minimum time elapsing between boluses. */
    subject pump : PCA_Pump_System;
    actor patient : Patient[0..1] { doc /* Patient or Clinician */ }
    actor clinician : Clinician[0..1] { doc /* Patient or Clinician */ }
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      frame concern g3 : Hazards_Notified;
      assume constraint { doc /* Patient received recent bolus */ }
      require constraint { doc /* No bolus infused */ }
    }
    first start;
    then action ec1_1 { doc /* Check of minimum time between boluses fails (Use Cases:
      * Patient-Requested Bolus or Clinician-Requested Bolus) */ }
    then fork announce_and_log { doc /* EC1's AndFork1840 */ }
      then ec1_2;
      then ec1_3;
    action ec1_2 { doc /* Control Panel and Clinician Console (if connected) issue audible warning
      * and display visual warning */
      // EC1's EC1.2 announce, then Stop Squawk after its Half-Second timer
      first start;
      then assign vars.'message' := Scenario_Message::Drug_Request_Too_Soon;
      then assign vars.sound := Scenario_Sound::Squawk;
      then accept after 0.5 [SI::s];
      then assign vars.sound := Scenario_Sound::Silence;
      then done;
    }
    action ec1_3 { doc /* Warning recorded in Fault Log */ }
    first ec1_2 then announced_and_logged;
    first ec1_3 then announced_and_logged;
    join announced_and_logged { doc /* EC1's AndJoin1841 */ }
    then done;
  }

  use case def <EC2> Drug_Library_Soft_Limit :> Scenario_Use_Case {
    doc /* Programmed or prescribed basal rate or bolus VTBI exceeds Drug Library soft limits. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      frame concern g3 : Hazards_Notified;
      assume constraint { doc /* Drug library loaded into PCA pump by pharmacy */ }
      require constraint { doc /* Either Clinician sets infusion rate within soft limits, or
        * Clinician explicitly authorizes infusion rate exceeding soft limits */ }
      assume constraint not_infusing_yet {
        doc /* nothing is infused before the prescription is checked */
        vars.pump_rate == PumpingMode::Off
      }
      require constraint not_infusing_still {
        doc /* nor while the clinician decides, or is inactive (EC24) */
        vars.pump_rate == PumpingMode::Off
      }
      assume constraint EC2_Soft_Limit {
        doc /* EC2's start point EC2 Soft Limit:  hard_ok */
        vars.hard_ok
      }
      require constraint Rx_okay_end {
        doc /* EC2's end point Rx okay (soft limits okay, or approved):  Rx_ok */
        (not vars.soft_limit or vars.approve_soft_limit) implies vars.Rx_ok
      }
      require constraint Soft_Limit_Rejected_end {
        doc /* EC2's end point Soft Limit Rejected:  !Rx_ok and soft_limit and !approve_soft_limit */
        (vars.soft_limit and not vars.approve_soft_limit) implies (not vars.Rx_ok and
          vars.soft_limit and not vars.approve_soft_limit)
      }
    }

    // the EC2 map:  EC2.1 check soft limit;  violated, EC2.2 .. EC2.4, then the clinician's
    // decision.  Its two ends are both done (a use case has one):  Rx okay through OrJoin1006,
    // Soft Limit Rejected after ec2_5_rejected;  UC1 tells them apart by Rx_ok.  The
    // inactivity timer runs from when ec2_2 and ec2_3 are done to ec2_4.  (Boss_Thread, which is not told of the warning, times
    // the whole check, and has it all done again, not only the soft limits':  what the pump itself
    // does in it takes little time, and comes out the same.)
    ref part :>> vars;  // redefined, to be named where EC24 is included

    first start;
    then check_soft_limit;
    merge check_soft_limit { doc /* EC24 comes back here */ }
    then action ec2_1 { doc /* Detection that entered infusion rate exceeded soft limit of drug
      * library by:  less volume than VTBI Lower Soft limit;  more volume than VTBI Upper Soft
      * limit;
      * smaller infusion rate than Basal Rate Lower Soft limit;  greater infusion rate than Basal
      * Rate Upper Soft limit */
      // EC2's EC2.1 Check Soft Limit
      assign vars.Rx_ok := not vars.soft_limit;
    }
    then decide soft_limit_violated {
      doc /* EC2's OrFork940:  soft limit violation, or soft limits okay (to its end Rx okay) */
    }
      if vars.soft_limit then ec2_2;
      if not vars.soft_limit then Rx_okay;
    action ec2_2 { doc /* Warning sound and message on Control Panel and Clinician Console */
      // EC2's EC2.2 Show:  Soft Limit Message
      assign vars.'message' := Scenario_Message::Rx_Exceeds_Soft_Limit;
    }
    then action ec2_3 { doc /* Attempt to exceed soft limit recorded in Event Log */ }
    then state ec2_4_timer {
      doc /* the inactivity timer:  it starts on entry, and is stopped by the clinician's answer,
        * or runs out 3 minutes (T_to) later.  Either way it terminates */
      entry assign vars.inactivity_timer := Awaited_Step::Soft_Limit_Answer;
        then running;
      state running {
        do ec2_4;
      }
      transition stop_timer
        first running
        accept Soft_Limit_Answer via pump
        do assign vars.inactivity_timer := Awaited_Step::Nothing
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.inactive_at := Awaited_Step::Soft_Limit_Answer
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = ec2_4_timer; }
    }
    first [1] ec2_4_timer.stop_timer then [1] approve_soft_limit;
    first [1] ec2_4_timer.run_out then [1] ec24;
    include use case ec24 : Inactivity_Timeout {
      ref part :>> vars = Drug_Library_Soft_Limit::vars;
    }
    then check_soft_limit;
    action ec2_4 { doc /* Clinician confirms or rejects VTBI or basal rate:  If confirmed,
      * programmed or prescribed rate used for infusion;  if rejected, typical VTBI or basal rate
      * from Drug Library used for infusion (Exception Case: Inactivity Timeout) */ }
    decide approve_soft_limit { doc /* EC2's OrFork973 */ }
      if vars.approve_soft_limit then ec2_5_approved;
      if not vars.approve_soft_limit then ec2_5_rejected;
    action ec2_5_approved {
      doc /* Clinician confirmation or rejection recorded in Event Log:  confirmed (the map's
        * EC2.5 Log and Show:  "Soft Limit Approved") */
      // EC2's EC2.5 Log and Show:  "Soft Limit Approved"
      assign vars.Rx_ok := true;
    }
    then Rx_okay;
    action ec2_5_rejected {
      doc /* Clinician confirmation or rejection recorded in Event Log:  rejected (the map's
        * EC2.5 Show:  "Soft Limit Rejected"), to its end Soft Limit Rejected */
      // EC2's EC2.5 Show:  "Soft Limit Rejected"
      assign vars.Rx_ok := false;
    }
    then done;
    merge Rx_okay { doc /* EC2's OrJoin1006:  soft limits okay, or approved;  to its end Rx okay */ }
    then done;
  }

  use case def <EC3> Drug_Library_Hard_Limit :> Scenario_Use_Case {
    doc /* Programmed or prescribed basal rate or VTBI exceeds Drug Library hard limits. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      frame concern g3 : Hazards_Notified;
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* Drug library loaded into PCA pump by pharmacy */ }
      require constraint { doc /* Either Typical VTBI or basal rate from Drug Library used for
        * infusion, or Clinician sets infusion rate within hard limits */ }
      require constraint to_EC2_end {
        doc /* EC3's end point to EC2, Soft Limit:  hard_ok (by OrFork1718's pass) */
        vars.hard_ok implies vars.hard_ok
      }
      require constraint Hard_Limit_Violated_end {
        doc /* EC3's end point Hard Limit Violated:  !hard_ok (by OrFork1718's fail) */
        not vars.hard_ok implies not vars.hard_ok
      }
    }

    // the EC3 map:  check hard limits;  exceeded, show "Rx Exceeds Hard Limit" to its end Hard
    // Limit Violated.  Its two ends are both done (a use case has one), met at ended;  UC1
    // tells them apart by the same variable
    first start;
    then action s1 { doc /* Detection that entered infusion rate exceeded hard limit of drug library
      * by:  less volume than VTBI Lower Hard limit;  more volume than VTBI Upper Hard limit;
      * smaller infusion rate than Basal Rate Lower Hard limit;  greater infusion rate than Basal
      * Rate Upper Hard limit */ }
    then decide hard_limit_violated { doc /* EC3's OrFork1718:  fail, or pass (to its end to EC2) */ }
      if not vars.hard_ok then s2;
      if vars.hard_ok then ended;
    action s2 { doc /* Warning sound and message on Control Panel and Clinician Console */ }
    then action s3 { doc /* Typical VTBI or basal rate from Drug Library used for infusion */ }
    then action s4 { doc /* Attempt to exceed hard limit recorded in Fault Log */ }
    then action s5 { doc /* Clinician may try to program rate not exceeding hard limit */ }
    then ended;
    merge ended {
      doc /* EC3's ends:  to EC2, Soft Limit (OrFork1718's pass), and Hard Limit Violated (after
        * s5) */
    }
    then done;
  }

  use case def <EC4> Power_On_Self_Test_Failure :> Scenario_Use_Case {
    doc /* Power-on self test (POST) fails. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* PCA pump connected to mains power */ }
      assume constraint { doc /* PCA pump turned on */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion inhibited */ }
      assume constraint EC4start {
        doc /* EC4's start point EC4start:  Power=On and pump_rate=zero */
        vars.power_on and vars.pump_rate == PumpingMode::Off
      }
      require constraint EC4end {
        doc /* EC4's end point EC4end:  !POSTfail (by run POST's pass) */
        not vars.POSTfail implies not vars.POSTfail
      }
      require constraint POST_failed_end {
        doc /* EC4's end point POST failed:  POSTfail (by run POST's fail) */
        vars.POSTfail implies vars.POSTfail
      }
    }

    // the EC4 map:  run POST;  failed, to its end POST failed.  Its two ends are both done (a use
    // case has one), met at ended;  UC1 tells them apart by the same variable
    first start;
    then decide run_POST { doc /* EC4's run POST:  fail, or pass (to its end EC4end) */ }
      if vars.POSTfail then s1;
      if not vars.POSTfail then ended;
    action s1 { doc /* POST fails */ }
    then action s2 { doc /* Alarm sounded and displayed by Control Panel and Clinician Console */ }
    then action s3 { doc /* Failure recorded in Fault Log */ }
    then action s4 { doc /* All infusion inhibited. */ }
    then ended;
    merge ended { doc /* EC4's ends:  EC4end (run POST's pass), and POST failed (after s4) */ }
    then done;
  }

  use case def <EC5> Internal_Electronic_Failure {
    doc /* Memory fails, processor fails, thread monitor fails, power supply fails, or battery fails
      * during operation. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed, or, for a memory, processor or thread
        * monitor fault, hardware fault indicator illuminated */ }
      require constraint { doc /* Infusion rate switched to KVO or halted */ }
    }
    first start;
    then action s1 { doc /* Electronic fault detected:  (a) Random-access memory fault;
      * (b) Read-only memory fault;  (c) Microprocessor fault;  (d) Thread monitor fault;  for (a)
      * to (d), hardware illuminates the hardware fault indicator, and no alarm is issued;
      * (e) Battery failure, issue battery failure alarm;  (f) Power supply voltage out of range,
      * issue voltage out-of-range alarm */ }
    then action s2 { doc /* For (e) and (f), alarm sounded and displayed by Control Panel and
      * Clinician Console */ }
    then action s3 { doc /* Failure recorded in Fault Log */ }
    then action s4 { doc /* Infusion halted or switched to infusion rate in Table PCA Pump Alarm
      * Priority and Alarm Pump Rate. */ }
    then done;
  }

  use case def <EC6> Pump_Priming_Failure :> Scenario_Use_Case {
    doc /* Pump fails to prime indicated by time-out while priming. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* Drug loaded into reservoir */ }
      assume constraint { doc /* Door Closed */ }
      assume constraint { doc /* Tube attached */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion inhibited */ }
      require constraint Prime_Failed {
        doc /* EC6's end point Prime Failed:  !primed */
        not vars.primed
      }
    }
    first start;
    then action ec6_1 { doc /* Pump priming failure detected by time-out */
      // EC6's EC6.1 Priming Time Out, its start point;  the map sets primed in EC6.2
      assign vars.primed := false;
    }
    then action ec6_2 { doc /* priming failure alarm sounded and displayed by Control Panel and
      * Clinician Console */
      // EC6's EC6.2 issue:  "Priming Failure Alarm"
      assign vars.'message' := Scenario_Message::Prime_Failed;
    }
    then action ec6_3 { doc /* Failure recorded in Fault Log */ }
    then action ec6_4 { doc /* No infusion allowed */ }
    then done;
  }

  use case def <EC7> Over_Flow_Rate_Alarm :> Scenario_Use_Case {
    doc /* Measured drug flow rate exceeds programmed value by more than allowed tolerance. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }
    first start;
    then action ec7_1 {
      doc /* Measured drug flow rate checked: */
      first start;
      then decide which_hazard { doc /* EC7's OrFork5267:  each condition true */ }
        if true then ec7_1a;
        if true then ec7_1b;
        if true then ec7_1c;
        if true then ec7_1d;
        if true then ec7_1e;
        if true then ec7_1f;
      action ec7_1a { doc /* (a) basal flow rate exceeds prescribed basal flow rate by more than its
        * allowed tolerance over a period of more than 5 minutes, issue basal over-infusion
        * alarm */ }
      then checked;
      action ec7_1b { doc /* (b) basal flow rate goes into free flow, issue basal over-infusion
        * alarm immediately */ }
      then checked;
      action ec7_1c { doc /* (c) patient-requested bolus flow rate exceeds the prescribed
        * patient-requested bolus rate setting by more than its allowed tolerance over a period
        * of more than 10 seconds the pump shall issue a bolus over-infusion alarm */ }
      then checked;
      action ec7_1d { doc /* (d) patient-requested bolus flow rate goes into free flow, issue a
        * bolus over-infusion alarm immediately */ }
      then checked;
      // "patient-requested bolus rate setting" is the map's (also EC8's (c));  the clinician's
      // bolus rate is meant (R5.4.0(6), (7))
      action ec7_1e { doc /* (e) clinician-requested bolus flow rate exceeds the prescribed
        * patient-requested bolus rate setting by more than its allowed tolerance over a period
        * of more than 1 minutes the pump shall issue a square bolus over-infusion alarm */ }
      then checked;
      action ec7_1f { doc /* (f) clinician-requested bolus flow rate goes into free flow, issue a
        * square bolus over-infusion alarm immediately */ }
      then checked;
      merge checked {
        doc /* EC7's OrJoin5368:  the map joins (a, b), (c, d) and (e, f) first (OrJoin5362, 5398,
          * 5444), each pair to issue its alarm, which the Requirements' items issue themselves */
      }
      then done;
    }
    then action ec7_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician
      * Console */ }
    then action ec7_3 { doc /* Pump at KVO rate */
      // EC7's EC7.3 Pump KVO rate:  the map's code is pump_rate:=zero, but its label and the step
      // say KVO
      assign vars.pump_rate := PumpingMode::KVO;
    }
    then action ec7_4 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC8> Under_Flow_Rate_Warning {
    doc /* Measured drug flow rate is less than programmed value by more than allowed tolerance. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
    }
    first start;
    then action ec8_1 {
      doc /* Measured drug flow rate: */
      first start;
      then decide which_hazard { doc /* EC8's OrFork5601:  each condition true */ }
        if true then ec8_1a;
        if true then ec8_1b;
        if true then ec8_1c;
      action ec8_1a { doc /* (a) basal flow rate is less than prescribed basal flow rate by more
        * than its allowed tolerance over a period of more than 5 minutes, issue basal
        * under-infusion warning */ }
      then checked;
      action ec8_1b { doc /* (b) patient-requested bolus flow rate is less than the prescribed
        * patient-requested bolus rate by more than its allowed tolerance over a period of more
        * than 10 seconds the pump shall issue a bolus under-infusion warning */ }
      then checked;
      action ec8_1c { doc /* (c) clinician-requested bolus flow rate is less than the prescribed
        * patient-requested bolus rate setting by more than its allowed tolerance over a period
        * of more than 1 minutes the pump issues a square bolus under-infusion warning */ }
      then checked;
      merge checked {
        doc /* EC8's OrJoin5624:  each item issues its warning, as the map's
          * Issue ... warning does */
      }
      then done;
    }
    then action ec8_2 { doc /* Warning sounded and displayed by Control Panel and Clinician
      * Console */ }
    then action ec8_3 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC9> Pump_Overheating {
    doc /* Pump temperature exceeds limit. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }
    first start;
    then action ec9_1 { doc /* Pump temperature exceeds 55 C, issue pump overheated alarm */ }
    then action ec9_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician
      * Console */ }
    then action s3 { doc /* Pumping halted */ }
    then action s4 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC10> Downstream_Occlusion {
    doc /* Blockage detected between pump and patient.
      *
      * Step 2 as the use case map EC10 has it (UCM/pca.jucm):  an and-fork to two
      * responsibilities, each in its component -- the Control Panel and the Clinician Console --
      * and an and-join before the infusion halts.  Each branch is performed within the pump:  the
      * control panel by the pump's GUI subsystem, and the clinician console's by the pump's
      * communication subsystem, through which the console (outside the pump, not modeled) is
      * told.  So the subject is the pump's implementation, whose functional architecture (func)
      * has those subsystems. */
    subject pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }

    // the performers of step 2, within the pump (the map's components)
    ref part control_panel :> pump.func.gui_subsystem {
      doc /* the pump's control panel (the map's component Control Panel) */
      perform ec10_2_control_panel;
    }
    ref part console_link :> pump.func.communication_subsystem {
      doc /* the pump's communication subsystem, which tells the clinician console (the map's
        * component Clinician Console) */
      perform ec10_2_clinician_console;
    }

    first start;
    then action ec10_1 { doc /* Downstream occlusion detected, issue downstream occlusion alarm */ }
    then fork ec10_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician
      * Console */ }
      then ec10_2_control_panel;
      then ec10_2_clinician_console;
    action ec10_2_control_panel { doc /* EC10.2 Alarm sounded and displayed on control panel */ }
    action ec10_2_clinician_console { doc /* EC10.2 Alarm sounded and displayed on clinician
      * console */ }
    first ec10_2_control_panel then ec10_2_join;
    first ec10_2_clinician_console then ec10_2_join;
    join ec10_2_join;
    then action s3 { doc /* Pumping halted */ }
    then action s4 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC11> Upstream_Occlusion {
    doc /* Blockage detected between pump and reservoir.
      *
      * Step 2 as the use case map EC11 has it (UCM/pca.jucm):  an and-fork to two
      * responsibilities, each in its component -- the Control Panel and the Clinician Console --
      * and an and-join before the infusion halts.  Each branch is performed within the pump:  the
      * control panel by the pump's GUI subsystem, and the clinician console's by the pump's
      * communication subsystem, through which the console (outside the pump, not modeled) is
      * told.  So the subject is the pump's implementation, whose functional architecture (func)
      * has those subsystems.  (The map's second responsibility
      * reads "Alarm sonded":  "sounded" here.) */
    subject pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }

    // the performers of step 2, within the pump (the map's components)
    ref part control_panel :> pump.func.gui_subsystem {
      doc /* the pump's control panel (the map's component Control Panel) */
      perform ec11_2_control_panel;
    }
    ref part console_link :> pump.func.communication_subsystem {
      doc /* the pump's communication subsystem, which tells the clinician console (the map's
        * component Clinician Console) */
      perform ec11_2_clinician_console;
    }

    first start;
    then action ec11_1 { doc /* Upstream occlusion detected, issue upstream occlusion alarm */ }
    then fork ec11_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician
      * Console */ }
      then ec11_2_control_panel;
      then ec11_2_clinician_console;
    action ec11_2_control_panel { doc /* EC11.2 Alarm sounded and displayed on control panel */ }
    action ec11_2_clinician_console { doc /* EC11.2 Alarm sounded and displayed on clinician
      * console */ }
    first ec11_2_control_panel then ec11_2_join;
    first ec11_2_clinician_console then ec11_2_join;
    join ec11_2_join;
    then action s3 { doc /* Pumping halted */ }
    then action s4 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC12> Air_In_Line_Embolism {
    doc /* Air-in-line embolism (bubble) detected between pump and patient.
      *
      * Step 2 as the use case map EC12 has it (UCM/pca.jucm):  an and-fork to two
      * responsibilities, each in its component -- the Control Panel and the Clinician Console --
      * and an and-join before the infusion halts.  Each branch is performed within the pump:  the
      * control panel by the pump's GUI subsystem, and the clinician console's by the pump's
      * communication subsystem, through which the console (outside the pump, not modeled) is
      * told.  So the subject is the pump's implementation, whose functional architecture (func)
      * has those subsystems. */
    subject pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    objective {
      frame concern g4 : Air_In_Line_Halts;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }

    // the performers of step 2, within the pump (the map's components)
    ref part control_panel :> pump.func.gui_subsystem {
      doc /* the pump's control panel (the map's component Control Panel) */
      perform ec12_2_control_panel;
    }
    ref part console_link :> pump.func.communication_subsystem {
      doc /* the pump's communication subsystem, which tells the clinician console (the map's
        * component Clinician Console) */
      perform ec12_2_clinician_console;
    }

    first start;
    then action ec12_1 { doc /* Air-in-line embolism detected, issue air-in-line embolism alarm */ }
    then fork ec12_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician
      * Console */ }
      then ec12_2_control_panel;
      then ec12_2_clinician_console;
    action ec12_2_control_panel { doc /* EC12.2 Alarm sounded and displayed on control panel */ }
    action ec12_2_clinician_console { doc /* EC12.2 Alarm sounded and displayed on clinician
      * console */ }
    first ec12_2_control_panel then ec12_2_join;
    first ec12_2_clinician_console then ec12_2_join;
    join ec12_2_join;
    then action s3 { doc /* Pumping halted */ }
    then action s4 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC13> Maximum_Safe_Dose :> Scenario_Use_Case {
    doc /* Maximum dose of drug over period of time allowed by Drug Library (the maximum drug per hour)
      * reached.  (A patient's bolus that would pass it is not begun, and only warns:  UC2's
      * uc2_withheld, R4.2.0(5).) */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      assume constraint { doc /* normal operation */ }
      assume constraint maximum_reached {
        doc /* The maximum drug per hour has been infused (vars.maximum_safe_dose), and there is no
          * worse hazard */
        vars.hazard == Hazard::Maximum_Dose
      }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion switched to KVO rate, until the clinician presses Stop */ }
      require constraint stop_pressed {
        doc /* EC13's end point EC13 stopped:  stop_button and pump_rate=KVO.  UC1.16 stops the pump */
        vars.stop_button and vars.pump_rate == PumpingMode::KVO
      }
      require constraint not_resumed {
        doc /* Start does not then resume the infusion */
        not vars.resume_infusion
      }
    }
    first start;
    then action ec13_1 { doc /* Total drug dose for period of time in Drug Library exceeded:  issue max dose
      * warning */ }
    then action ec13_2 { doc /* Warning sounded and displayed by Control Panel and Clinician Console (EC13's
      * EC13.2a and EC13.2b, after its AndFork) */ }
    then action ec13_3 { doc /* Infusion switched to KVO rate */
      // EC13's EC13.3 Change Rate to KVO
      assign vars.pump_rate := PumpingMode::KVO;
    }
    then action ec13_4 { doc /* Event recorded in Fault Log and Event Log */ }
    then action ec13_5 { doc /* Infusion goes on at the KVO rate until the clinician presses the Stop button:  the
      * Start button does not resume the basal rate, nor is a bolus infused (Rate_Controller's
      * PumpKVORate;  not in the Requirements, decided 2026-12-31).  An alarm that halts the pump still
      * does.  The pump then stops (uc1_16), and the Start button does not resume the infusion */
      // EC13's waiting place pump KVO until Stop, and EC13.5 Clinician presses Stop
      first start;
      then accept Stop_Pressed via pump;
      then assign vars.stop_button := true;
      then assign vars.resume_infusion := false;
      then done;
    }
    then done;
  }

  use case def <EC14> Clinician_Authentication_Failure :> Scenario_Use_Case {
    doc /* Clinician not authorized to operate pump. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g6 : As_Prescribed;
      assume constraint { doc /* Clinician badge scanned */ }
      assume constraint { doc /* Information from badge fails authentication */ }
      require constraint { doc /* Display clinician authentication failure on Control Panel and
        * Clinician Console */ }
      require constraint { doc /* Inhibit pump operation */ }
    }
    first start;
    then action s1 { doc /* Pump cannot be operated by unauthorized person */
      // initialize's EC14 show:  "Clinician Not Authenticated"
      assign vars.'message' := Scenario_Message::Clinician_Not_Authenticated;
    }
    then done;
  }

  use case def <EC15> Patient_Authentication_Failure :> Scenario_Use_Case {
    doc /* Patient not admitted to hospital.  Special case:  In the event that the PCA Pump is unable
      * to identify the patient (due to an issue with the patient's wristband, etc.), it may be
      * necessary to allow authorization of a temporarily "Unidentified Patient" record to
      * continue healthcare, and require clinicians to reconcile the discrepancy later. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g6 : As_Prescribed;
      assume constraint { doc /* Patient wristband scanned */ }
      assume constraint { doc /* Information from wristband fails authentication */ }
      require constraint { doc /* Display patient authentication failure on Control Panel and
        * Clinician Console */ }
      require constraint { doc /* Inhibit pump operation */ }
    }
    first start;
    then action s1 { doc /* Pump can only be used on admitted patients */
      // initialize's EC15 show:  "Patient Not Authenticated"
      assign vars.'message' := Scenario_Message::Patient_Not_Authenticated;
    }
    then done;
  }

  use case def <EC16> Prescription_Authentication_Failure {
    doc /* Drug or prescription not intended for this patient. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g6 : As_Prescribed;
      assume constraint { doc /* Drug container label scanned */ }
      assume constraint { doc /* Information from label fails authentication */ }
      require constraint { doc /* Display prescription authentication failure on Control Panel and
        * Clinician Console */ }
      require constraint { doc /* Inhibit pump operation */ }
    }
    first start;
    then action s1 { doc /* Pump may only administer drug to the patient for which it was
      * prescribed */ }
    then done;
  }

  use case def <EC17> Sound_Failure {
    doc /* No audible alarm. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* PCA pump plugged-in and turned-on */ }
      assume constraint { doc /* Clinician (normal hearing) in room, nearby */ }
      require constraint { doc /* Display sound failure on Control Panel and Clinician Console */ }
      require constraint { doc /* Inhibit pump operation */ }
    }
    first start;
    then action s1 { doc /* Pump may only administer drug to the patient when audible alarms can
      * alert clinician(s) to a possibly-hazardous condition. */ }
    then done;
  }

  use case def <EC18> Network_Failure {
    doc /* The control panel will visually indicate when the PCA pump is not connected to an
      * operational network.  When the network fails, all alarms are reactivated, and is indicated
      * visually on the control panel.  (Primary actor:  the PCA pump, the subject.  No exception
      * success scenario.) */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g3 : Hazards_Notified;
      assume constraint { doc /* PCA pump plugged-in and turned-on */ }
      require constraint { doc /* Lack of netwrok connection indicated on control panel */ }
      require constraint { doc /* All alarms enabled */ }
    }
  }

  use case def <EC19> Drug_Library_Not_Present_Or_Corrupted {
    doc /* The Drug Library is absent, corrupted, or incorrectly authenticated. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g2 : Not_Too_Much_Drug;
      frame concern g3 : Hazards_Notified;
      frame concern g5 : Safe_On_Failure;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Alarm sounded and displayed */ }
      require constraint { doc /* Infusion halted */ }
    }
    first start;
    then action s1 { doc /* Alarm sounded and displayed by Control Panel and Clinician Console */ }
    then action s2 { doc /* Pumping halted */ }
    then action s3 { doc /* Failure recorded in Fault Log */ }
    then done;
  }

  use case def <EC20> Reservoir_Low :> Scenario_Use_Case {
    doc /* Remaining drug falls below reservoir low limit. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g1 : Enough_Drug;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* Warning sounded and displayed; pump rate limited to KVO rate, until the
        * clinician presses Stop */ }
      require constraint stop_pressed {
        doc /* EC20's end point EC20 stopped:  stop_button and pump_rate=KVO.  UC1.16 stops the pump */
        vars.stop_button and vars.pump_rate == PumpingMode::KVO
      }
      require constraint not_resumed {
        doc /* Start does not then resume the infusion */
        not vars.resume_infusion
      }
    }
    first start;
    then action ec20_1 { doc /* Remaining volume of drug falls below a reservoir low limit, either
      * measured or determined */ }
    then action ec20_2 { doc /* Warning sounded and displayed by Control Panel and Clinician Console */
      first start;
      then fork both { doc /* EC20's AndFork6914 */ }
        then ec20_2a;
        then ec20_2b;
      action ec20_2a { doc /* EC20.2a Warning on Control Panel */ }
      action ec20_2b { doc /* EC20.2b Warning to Clinician Console */ }
      first ec20_2a then both_done;
      first ec20_2b then both_done;
      join both_done { doc /* EC20's AndJoin6974 */ }
      then done;
    }
    then action ec20_3 { doc /* Pump rate limited to KVO rate */
      // EC20's EC20.3 Change Rate to KVO
      assign vars.pump_rate := PumpingMode::KVO;
    }
    then action ec20_4 { doc /* Occurrence recorded in Fault Log */ }
    then action ec20_5 { doc /* Infusion goes on at the KVO rate until the clinician presses the Stop button, as in
      * EC13 (ec13_5):  the Start button does not resume the basal rate, then or after the stop */
      // EC20's waiting place pump KVO until Stop, and EC20.5 Clinician presses Stop
      first start;
      then accept Stop_Pressed via pump;
      then assign vars.stop_button := true;
      then assign vars.resume_infusion := false;
      then done;
    }
    then done;
  }

  use case def <EC21> Reservoir_Empty {
    doc /* Remaining drug falls below reservoir empty limit. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g1 : Enough_Drug;
      assume constraint { doc /* low drug (EC20) */ }
      require constraint { doc /* Alarm sounded and displayed; pumping halted */ }
    }
    first start;
    then action ec21_1 { doc /* Remaining volume of drug falls below a reservoir empty limit, either
      * measured or determined */ }
    then action ec21_2 { doc /* Alarm sounded and displayed by Control Panel and Clinician Console */
      first start;
      then fork both { doc /* EC21's AndFork7277 */ }
        then ec21_2a;
        then ec21_2b;
      action ec21_2a { doc /* EC21.2a Alarm on Control Panel */ }
      action ec21_2b { doc /* EC21.2b Alarm to Clinician Console */ }
      first ec21_2a then both_done;
      first ec21_2b then both_done;
      join both_done { doc /* EC21's AndJoin7299 */ }
      then done;
    }
    then action ec21_3 { doc /* Pumping halted */ }
    then action ec21_4 { doc /* Occurrence recorded in Fault Log */ }
    then done;
  }

  use case def <EC22> Diagnostic_Detected_Hazards {
    doc /* Internal diagnostics detect a hazard (battery or power supply, reservoir door open, self
      * tests, continuous fault detection, fault masking, failure LED).  In all cases log the
      * fault, raise alarm and change pump rate if warranted. */
    subject pump : PCA_Pump_System;
    objective {
      frame concern g1 : Enough_Drug;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* depends on hazard */ }
    }
    first start;
    then action sa { doc /* power supply:  Because with either working battery or power supply can
      * operate the pump, if the battery failure alarm and either the voltage out-of-range or the
      * power supply failure alarms, then the pump rate will be off, otherwise the pump rate will
      * continue at its previous value. */ }
    then action sb { doc /* reservoir door:  An open door alarm is triggered when the reservoir door
      * is opened while the pump is not stopped. */ }
    then action sc { doc /* self tests:  Perform periodic self-tests to assure system integrity
      * during long periods of use.  Failure of a self-test shall raise a self-test alarm, stop
      * pump, */ }
    then action sd { doc /* continuous fault detection:  Continuously monitor faults. */ }
    then action se { doc /* masked faults:  Faults may be masked, but must be recorded. */ }
    then action sf { doc /* failure LED:  Faults that cannot be displayed on the Control Panel will
      * illuminate a LED indicating failure. */ }
    then done;
  }

  use case def <EC23> Alert_Stop_Start_Sequence {
    doc /* Repeated alert (alarm or warning) followed by attempt to resume infusion indicate a serious
      * problem such as downstream occlusion.  Therefore alert-stop-start sequences are limited. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      frame concern g1 : Enough_Drug;
      assume constraint { doc /* normal operation */ }
      require constraint { doc /* pumping halted */ }
    }
    first start;
    then action s1 { doc /* If the same alert-stop-start sequence occurs 3 or more times in ten
      * minutes, infusion will be stopped, and an audible alarm sounded. */ }
    then done;
  }

  use case def <EC24> Inactivity_Timeout :> Scenario_Use_Case {
    doc /* Inactivity following clinician authentication indicates that the clinician may have been
      * called away, thus requiring re-authentication.
      *
      * The timer is in the use case that includes this one, a state, entered when the clinician is
      * asked to do something.  Its limit is T_to = 3 minutes (iPCA_Properties' Inactivity_Timeout_s).
      *
      *   timer                asked to                              stopped by        runs out to
      *   UC1's uc1_5_timer    scan the wristband                    the scan          UC1's ec24_wristband
      *   UC1's uc1_7_timer    scan the drug's label                 the scan          UC1's ec24_label
      *   EC2's ec2_4_timer    approve or reject a soft limit        the answer        EC2's ec24
      *   UC1's uc1_10_timer   insert the vial, close the door       the door closing  UC1's ec24_vial
      *   UC9's uc9_2_timer    press Start to prime                  pressing Start    UC9's ec24
      *   UC1's uc1_13_timer   insert the needle, press Start        pressing Start    UC1's ec24_needle
      *   UC3's uc3_2_timer    press Start to begin a bolus          pressing Start    UC3's ec24
      *
      * vars.inactivity_timer is the step it was started for, Nothing once stopped;  vars.inactive_at,
      * the step at which it runs out. */
    subject pump : PCA_Pump_System;
    actor clinician : Clinician;
    objective {
      assume constraint { doc /* clinician authenticated and action expected */ }
      assume constraint timer_ran_out {
        doc /* The timer was started for a step, not stopped, and ran out */
        not (vars.inactivity_timer == Awaited_Step::Nothing) and
          vars.inactive_at == vars.inactivity_timer
      }
      assume constraint not_infusing {
        doc /* Before infusion:  the pump is off */
        not (vars.inactivity_timer == Awaited_Step::Start_Bolus) implies
          vars.pump_rate == PumpingMode::Off
      }
      require constraint { doc /* require new clinician authentication */ }
      require constraint authenticated_again {
        doc /* Before infusion:  a clinician was authenticated again, and the pump is still off.  Then
          * the step interrupted is asked for again */
        not (vars.inactivity_timer == Awaited_Step::Start_Bolus) implies
          (vars.clinician_authentic and vars.pump_rate == PumpingMode::Off)
      }
      require constraint bolus_dropped {
        doc /* Clinician-requested bolus:  the request is dropped, and the pump is at the KVO rate */
        vars.inactivity_timer == Awaited_Step::Start_Bolus implies
          vars.pump_rate == PumpingMode::KVO
      }
    }

    // the Requirements have s1 only;  the rest is the design's (2026-12-29 for the bolus, 2026-12-30
    // before infusion;  RA(4), RA(7)).  Its map's steps are EC24.2 .. EC24.6,
    // s2 .. s6 here (EC24.3a is s3_rescan, EC24.4a s4_failed)
    first start;
    then action s1 {
      doc /* During initialization, following clinician authentication (UC1.4) and
        * before start of infusion (UC1.14), following clinician
        * authentication for clinician requested bolus (UC3.2) and before its commencement, (UC3.5)
        * inactivity of T_to = 3 minutes will require new clinician authentication:  the timer has run
        * out */
    }
    then action s2 {
      doc /* Long pause warning issued, and "inactivity timeout" displayed for 3 seconds.  A pump that is
        * infusing goes to the KVO rate (R5.4.1(2)'s table);  before infusion it stays off.  The
        * warning is recorded in the Fault Log, and, before infusion, the timeout in the Event Log */
      first start;
      then assign vars.'message' := Scenario_Message::Inactivity_Timeout;
      then if vars.inactivity_timer == Awaited_Step::Start_Bolus { assign vars.pump_rate := PumpingMode::KVO; }
      then accept after 3 [SI::s];
      then done;
    }
    then decide what_was_awaited { doc /* a bolus, or a step before infusion */ }
      if vars.inactivity_timer == Awaited_Step::Start_Bolus then s6;
      if not (vars.inactivity_timer == Awaited_Step::Start_Bolus) then ask_for_badge;

    // before infusion:  the clinician must be authenticated again
    merge ask_for_badge { doc /* there is no other way out than s5 */ }
    then action s3 { doc /* Clinician is asked to scan own badge */
      assign vars.'message' := Scenario_Message::Scan_Your_Badge;
    }
    then wait_for_badge;
    merge wait_for_badge;
    then state badge_scan_timer {
      doc /* the badge scanned, or Delta_bs = 1 minute without it (RA(7)).  Either way it terminates */
      entry; then running;
      state running;
      transition stop_timer
        first running
        accept Badge_Scanned via pump
        do assign vars.badge_scanned := true
        then finish;
      transition run_out
        first running
        accept after 1 [SI::min]
        do assign vars.badge_scanned := false
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = badge_scan_timer; }
    }
    first [1] badge_scan_timer.stop_timer then [1] s4;
    first [1] badge_scan_timer.run_out then [1] s3_rescan;
    action s3_rescan { doc /* "Scan badge, or check the scanner" displayed, and the scanner told to scan
      * again, as at UC1.3 */
      assign vars.'message' := Scenario_Message::Scan_Badge_Or_Check_Scanner;
    }
    then wait_for_badge;
    action s4 { doc /* Security subsystem is asked to authenticate the clinician to operate PCA pump */ }
    then state s4_timer {
      doc /* its answer, or 3 minutes without one.  Every way it terminates */
      entry; then running;
      state running;
      transition pass
        first running
        accept Authentication_Passed via pump
        do assign vars.clinician_authentic := true
        then finish;
      transition fail
        first running
        accept Authentication_Failed via pump
        do assign vars.clinician_authentic := false
        then finish;
      transition run_out
        first running
        accept after 3 [SI::min]
        do assign vars.clinician_authentic := false
        then finish;
      action finish : Actions::TerminateAction { in :>> terminatedOccurrence = s4_timer; }
    }
    first [1] s4_timer.pass then [1] s5;
    first [1] s4_timer.fail then [1] s4_failed;
    first [0..1] s4_timer.run_out then [1] ask_for_badge;
    action s4_failed { doc /* "Clinician not authenticated" displayed for 3 seconds */
      first start;
      then assign vars.'message' := Scenario_Message::Clinician_Not_Authenticated;
      then accept after 3 [SI::s];
      then done;
    }
    then ask_for_badge;
    action s5 {
      doc /* The authentication is recorded in the Event Log, and the step interrupted is asked for again,
        * which starts its timer again.  What was done between s2 and s5, by no one authenticated, does
        * not count:  a scan is not taken for the wristband's or the label's;  a soft limit's question
        * was dropped at s2, and is asked again;  a door closed must be opened and closed again;  Start,
        * pressed, neither primed nor infused, and must be pressed again */
      // inactive_at:  that timer may run out again, or another's
      assign vars.inactive_at := Awaited_Step::Nothing;
    }
    then ended;

    // clinician-requested bolus
    action s6 { doc /* The request is dropped, and the pump stays at the KVO rate, from which the Start
      * button does not resume the basal rate.  Another request, once at the basal rate again, needs
      * another authentication (UC3's s1 and s2) */
      assign vars.inactive_at := Awaited_Step::Nothing;
    }
    then ended;
    merge ended;
    then done;
  }

  // ---------------------------------------------------------------- use case steps' exception
  // cases
  // each step that names an exception case depends on it, for tracing only:  the branch to it is where
  // the use case includes it (UC1's ec4, UC3's ec24, ...)

  dependency from Normal_Operation::uc1_1 to Power_On_Self_Test_Failure;
  dependency from Normal_Operation::uc1_2 to Sound_Failure;
  dependency from Normal_Operation::uc1_4 to Clinician_Authentication_Failure;
  dependency from Normal_Operation::uc1_5 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_6 to Patient_Authentication_Failure;
  dependency from Normal_Operation::uc1_7 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_8 to Prescription_Authentication_Failure;
  dependency from Normal_Operation::uc1_9 to Drug_Library_Soft_Limit, Drug_Library_Hard_Limit;
  dependency from Drug_Library_Soft_Limit::ec2_4 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_10 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_12 to Pump_Priming_Failure, Inactivity_Timeout;
  dependency from Prime_Pump::uc9_2 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_13 to Inactivity_Timeout;
  dependency from Normal_Operation::uc1_14 to Inactivity_Timeout;
  dependency from Patient_Requested_Bolus::uc2_2 to Bolus_Request_Too_Soon;
  dependency from Patient_Requested_Bolus::uc2_3 to Maximum_Safe_Dose;
  dependency from Clinician_Requested_Bolus::s2 to Clinician_Authentication_Failure;
  dependency from Clinician_Requested_Bolus::uc3_2 to Inactivity_Timeout;
  dependency from Clinician_Requested_Bolus::uc3_3 to Maximum_Safe_Dose;
  dependency from Prime_Pump::uc9_3 to Pump_Priming_Failure;
}
