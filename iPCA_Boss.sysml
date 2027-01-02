//iPCA_Boss.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Boss.aadl
package iPCA_Boss {
  doc
  /*
   * iPCA_Boss.aadl
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;

  //the boss thread executes Use Case 1:  Normal Operation
  //and ancillary events.  therefore, there really isn't any
  //formal specification, just validation that the ues/exception
  //cases were done correctly
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Boss_Thread :> Thread {
    doc
    /*
     * It sequences through the use cases' steps.  Proved correct since 2026-12-29 (BT.BT_correct):
     * it says begin_infusion only with RxOKAY, and what it sends reaches Rate_Controller
     * (PowerOn.lean).  That it carries the use case out as intended is checked (BossConformance).
     */
    port post_done : '~EventPort' { doc /* power-on self-test completed */ }
    port post_fail : '~EventPort' { doc /* power-on self-test failure */ }
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel */
    }
    port sound_type : iPCA_Types::PcaSoundEventPort { doc /* sound to be made by control panel */ }
    port stop_button_pressed : '~EventPort' { doc /* stop button was pressed */ }
    port start_button_pressed : '~EventPort' { doc /* start button was pressed */ }
    port flush_button_pressed : '~EventPort' { doc /* flush button was pressed (UC8.4, 2026-12-29) */ }
    port do_scan : EventPort { doc /* tell scanner to scan */ }
    port scan_done : '~EventPort' { doc /* scan completed */ }
    port authenticate_clinician : EventPort { doc /* do clinican authentication */ }
    port authenticate_patient : EventPort { doc /* do patient authentication */ }
    port authenticate_prescription : EventPort { doc /* do prescription authentication */ }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    port check_prescription : EventPort { doc /* check drug */ }
    port drug_not_in_library : '~EventPort' { doc /* drug is not in library */ }
    port hard_limit_violated : '~EventPort' { doc /* hard limit was violated */ }
    port reject_soft_limit_exception : '~EventPort' {
      doc /* clinician did not accept soft limit violation */
    }
    port confirm_soft_limit_exception : '~EventPort' {
      doc /* prescription confirmed:  not dispatched on (2026-12-28), as Prescription_Checker, which
        * it also reaches, then sends prescription_okay */
    }
    port prescription_okay : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";}
    }
    //the prescription approved for infusion
    port door_closed : '~EventPort' { doc /* the drug door was closed */ }
    port begin_priming : EventPort { doc /* start priming */ }
    port end_priming : EventPort { doc /* stop priming */ }
    port priming_failure : EventPort {
      doc /* priming not stopped in time */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";}
    }
    @Assert{k=AssertKind::'assume'; f="<< TimedOut({begin_priming},6.0,now) implies "+
      "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";
      doc /* what PRIME_FAIL means:  Prime_Time_s (6 s) since priming began, and it was not stopped
        * (2027-01-01) */}
    port begin_flushing : EventPort { doc /* start flushing (UC8.4, 2026-12-29) */ }
    port end_flushing : EventPort { doc /* stop flushing (UC8.5, 2026-12-29) */ }
    port begin_infusion : EventPort {
      doc /* the prescription is approved for infusion (UC1_9c), then start infusion (UC1_15, UC7),
        * or resume it after a KVO rate commanded over the network (UC5) */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";}
    }
    port halt_infusion : EventPort { doc /* stop infusion */ }
    port turn_off : '~EventPort' { doc /* the "off" switch was pressed */ }
    //log events
    port log_event : iPCA_Types::EventRecordEventPort {
      doc
      /*
       * SFS (2026-12-16):  what it sends is the new event record, as Event_Logger_Thread's
       * log_event assumes (Operation_Process.i's le_value).  The state machine makes each record
       * and sends it at once (2026-12-29).
       */
      @Assert{k=AssertKind::value; f="<< log_eventValue : := "+
        "I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>";}
    }
    @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = "+
      "I[[log_event::itm::value,now]] >>";
      doc /* the ghost new event record is the one at log_event (2026-12-29):  this thread is the
        * only one that makes any */}
    port long_pause : EventPort {
      doc /* the clinician, authenticated, has done nothing for Inactivity_Timeout_s before infusion
        * begins (EC24, RA(4), 2026-12-30):  to Alarm_Thread, Clinician_Reauthenticator and
        * Prescription_Checker */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    @Assert{k=AssertKind::'assume'; f="<< (TimedOut({display_message},180.0,now) or "+
      "TimedOut({check_prescription},180.0,now)) implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";
      doc /* what LONG_PAUSE means here:  Inactivity_Timeout_s (180 s) since the clinician was asked for
        * the step, or, for a soft limit's, since the check was */}
    port vial_loaded : BLESS_Types::BooleanPort {
      doc /* the drug's vial is in the reservoir, from the door's closing (UC1.10b) until it is to be
        * replaced (UC8.2):  Reservoir_Volume_Tracker calculates what is left in it meanwhile
        * (2026-12-30) */
    }
    port low_reservoir : '~EventPort' {
      doc /* little drug is left (EC20, 2026-12-30) */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : '~EventPort' {
      doc /* (almost) no drug is left (EC21, 2026-12-30) */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
    port at_max_drug_per_hour : '~EventPort' {
      doc /* the maximum drug per hour has been infused (EC13, 2026-12-31), from Max_Drug_Per_Hour_Watcher,
        * each second that it is */
    }
    port pump_at_KVO_rate : '~EventPort' {
      doc /* what Alarm_Thread tells Rate_Controller, for an alarm or warning (2026-12-31) */
    }
    port stop_pumping_completely : '~EventPort' { doc /* the same, for an alarm that stops the pump */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);
  }

  #whitebox part def 'Boss_Thread.i' :> Boss_Thread {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Boss_Thread_States : StateMachine {
      doc
      /*
       * The boss thread executes Use Case 1, normal operation.  Its BLESS annex was
       * DO_NOT_PROVE, with no assertions but invariant <<true>>.  Since 2026-12-29 the states from
       * which it may say begin_infusion assert RxOKAY, and each action has a postcondition, so that
       * its obligations can be generated and proved.
       *
       * Changes from Boss_Thread.i's BLESS annex:  the state machine is in the implementation,
       * where the AADL has the annex (2026-12-18), its variables the thread type's attributes;
       * an output to an event data port (display_message!(message'Scan_Badge)) assigns its
       * item's value, then sends it;  BLESS's concurrent outputs (&) are sequential;  a dispatch on "p or q" (or "p or timeout (q) d") is one transition for
       * each, named <name>_<p> (and <name>_timeout), as each takes its own event;  a timeout is in
       * seconds (BLESS 1.0 min is 60.0).
       *
       * Start-up is put in the order the other threads need (2026-12-28);  with the annex's, the
       * pump never infused:
       *   - UC1_6 sends do_scan, as UC1_3 and UC1_4 do, or the prescription is not scanned;
       *   - UC1_9c sends begin_infusion when the prescription is approved.  Rate_Controller waits for
       *     it (WaitForRx) before it will prime, then waits for a second, on the start button
       *     (UC1_15);  the annex sent only that one, after priming;
       *   - UC1_9c is dispatched on prescription_okay alone, not also on
       *     confirm_soft_limit_exception:  when the clinician confirms, Prescription_Checker sends
       *     prescription_okay and the prescribed rates, which Rate_Controller reads next.
       *
       * UC5, the start button while infusing (2026-12-28), sends begin_infusion, as UC7 does:
       * Rate_Controller, at a KVO rate commanded over the network, then resumes infusion.  In any
       * other state that infuses it does nothing, so 'start' does not get round an alarm.
       *
       * UC1_13, the stop button while priming, sends end_priming (2026-12-28), as EC6 does:  the
       * annex only showed the next message, and priming went on until Rate_Controller's time-out.
       *
       * EC6, priming not stopped within Prime_Time_s, is a failure (decided 2026-12-29):  it sends
       * priming_failure, for which Alarm_Thread, in normal, warns;  the annex only showed the
       * message.  Rate_Controller stops pumping at the same time-out (prd_timeout), and as no state
       * from there on heeds the start button, no infusion follows.
       *
       * UC8, flushing (2026-12-29):  once the needle is removed, the control panel asks for flushing
       * liquid in place of the drug's vial;  the flush button (UC8_4) sends begin_flushing, the stop
       * button (UC8_5) end_flushing.  As in UC1, every path ends through flushing, even a failure before
       * the pump is primed, which leaves nothing to flush:  Rate_Controller, without an approved
       * prescription, does not pump then, though the message is the same.  UC8's step s4, scanning
       * the flushing liquid, which the maps don't have, is the clinician's:  nothing here checks
       * what is in the reservoir.
       *
       * The reservoir (2026-12-30):  UC1_10 tells Reservoir_Volume_Tracker that the vial is in,
       * UC1_18 that it is to be replaced.  While infusing, EC20, a low reservoir, is logged:
       * Alarm_Thread, told of it too, warns and drops the pump to the KVO rate, until stop.  EC21, an empty one,
       * which Alarm_Thread stops the pump for, ends the infusion, as UC1 has it:  the start button
       * would not resume it.  Either, if it comes before infusing begins or after a stop, waits at its
       * port until UC1_15_continue_basal.
       *
       * After an alarm or warning (2026-12-31), the start button does not resume the infusion, at the KVO
       * rate or after a stop:  Rate_Controller does not heed it.  Until now it was taken for a
       * resumption, and Infusion_Resumed logged, the pump stopped.  So, told what Alarm_Thread tells
       * Rate_Controller:
       *   - at its KVO rate, this thread waits for the stop button, which then ends the infusion:  in
       *     EC13_KVO_until_stop, the maximum drug per hour reached, and EC20_KVO_until_stop, the
       *     reservoir low, of which it is told directly too, and before;  and in KVO_until_stop, for
       *     over-infusion (EC7), a low battery, or a clinician inactive after a bolus request;
       *   - stopped by an alarm (Halt), or told of either once stopped (.._after_stop), the infusion is
       *     over.
       * An alarm before infusing begins waits at its port until UC1_15_continue_basal:  the infusion,
       * logged as started, then ends the same way.  A hardware fault is not told:  hardware stops the
       * pump, and no thread can then be assumed to operate (EC5).
       *
       * EC24, inactivity (2026-12-30):  while it waits for the authenticated clinician, to scan the
       * wristband or the label, answer a soft limit, insert the vial, press start to prime, or insert
       * the needle and press start, it sends long_pause after Inactivity_Timeout_s (EC24_*_pause) and
       * stays at the step, in a state of its own, until the clinician is authenticated again
       * (EC24_*_resume), by Clinician_Reauthenticator;  then it asks for the step again.  Meanwhile it
       * takes and ignores what the step waits for, and what the badge's scan sends, or a badge could
       * pass for a wristband, and a start button pressed by no one authenticated start the infusion.
       * So a door closed meanwhile must be opened and closed again.  Before the clinician is
       * authenticated there is no EC24, only the badge's scan, and the scanner may be dead:  after
       * Badge_Scan_Timeout_s, UC1_3_rescan asks to check it (RA(7)).
       *
       * Each transition sends one record of what it sensed or did via log_event (2026-12-29);  the
       * annex sent none.  UC1_3_rescan, and those that ignore an event during EC24, don't;  UC1_3 and UC1_17 don't:  each follows another at the same instant, and a
       * second record then could overwrite the first at the logger's port.
       *
       * The time-outs are the annex's, and Prime_Time_s iPCA_Properties.aadl's.  Neither the
       * Requirements nor the use case maps give their durations;  they are to be validated.
       *
       * Changed to conform to PCAUseCase's Normal_Operation (UC1, 2026-12-10;  BossConformance says where each state and
       * transition is in UC1):  the states of UC2, UC3 and
       * EC1, carried out by Patient_Bolus_Checker and Rate_Controller, and Initialization_fail,
       * UC1_12_prime_stop, UC1_14_display_press_start and UC7_resume_infusion_after_stop, none of
       * which had a transition, are removed;  so are the scan time-outs (BLESS scan_to), which UC1
       * has no step for;  a failure, and pressing stop again after a stop, end the infusion as UC1
       * does, through UC1.17 (remove needle), UC1.18 (flush, remove vial) and UC1.19 (turn off), each
       * confirmed by the stop button, to Power_Down;  until then, a failure went straight to
       * UC1_19_display_turn_off_pump, which had no transition out, and the stopped pump to
       * Power_Down on turn_off.
       */
      state UC1_1_press_power_switch : InitialState;
      state EC4_POST : CompleteState;
      state EC4_POST_fail : CompleteState;
      state UC1_2_make_sound : CompleteState;
      state EC17_audio_fail : CompleteState;
      state UC1_3_display_scan_badge : ExecutionState;
      state UC1_3_do_scan : CompleteState;
      state UC1_4_authenticate_clinician : CompleteState;
      state EC14_clinician_authentication_fail : CompleteState;
      state UC1_5_display_scan_wristband : CompleteState;
      state UC1_6_authenticate_patient : CompleteState;
      state EC15_patient_authentication_fail : CompleteState;
      state UC1_7_display_scan_Rx : CompleteState;
      state UC1_8_authenticate_Rx : CompleteState;
      state EC16_Rx_authentication_fail : CompleteState;
      state UC1_9_drug_check : CompleteState;
      state UC1_9_drug_not_in_library : CompleteState;
      state EC3_hard_limit_fail : CompleteState;
      state EC2_soft_limit_rejected : CompleteState;
      state UC1_10_display_insert_vial : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state UC1_11_display_attach_tube : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state UC1_12_display_prime_pump : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state UC1_12_prime_start : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state EC6_display_priming_fail : CompleteState;
      state UC1_13_display_insert_needle : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state EC24_wristband : CompleteState;
      state EC24_label : CompleteState;
      state EC24_check : CompleteState;
      state EC24_vial : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state EC24_prime : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state EC24_needle : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state UC1_15_continue_basal : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state UC1_16_stop_button_pressed : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
      state EC13_KVO_until_stop : CompleteState { doc /* maximum drug per hour reached */ }
      state EC20_KVO_until_stop : CompleteState { doc /* the reservoir is low */ }
      state KVO_until_stop : CompleteState { doc /* another alarm or warning's KVO rate */ }
      state UC1_17_display_remove_needle : ExecutionState;
      state UC1_17_remove_needle : CompleteState;
      state UC8_2_display_replace_vial : CompleteState;
      state UC8_5_flushing : CompleteState;
      state UC1_18_display_remove_vial : CompleteState;
      state UC1_19_display_turn_off_pump : CompleteState;
      state Power_Down : FinalState;

      // UC1_1_press_power_switch, the InitialState, is entered at start

      transition UC1_1 : Transition  // power-on, do POST
        first UC1_1_press_power_switch
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::No_Message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::No_Message >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::No_Message >>";} }
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then send sound_type.itm via sound_type {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then assign vial_loaded.itm.value := false {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
          then send vial_loaded.itm via vial_loaded {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC4_POST;

      transition EC4 : DispatchTransition  // POST fail
        first EC4_POST
        if Arrived(post_fail)
        do action {
          first start;
          then accept AadlEvent via post_fail {
            @Assert{k=AssertKind::post; f="<< post_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::POST_failure {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::POST_failure >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::POST_failure >>";} }
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Beep {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
          then send sound_type.itm via sound_type {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC4_POST_fail;

      transition EC4a : DispatchTransition  // turn off
        first EC4_POST_fail
        if Timeout(post_fail, 2.0)
        do action {
          first start;
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then send sound_type.itm via sound_type {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC4b : DispatchTransition  // POST pass, do audio check
        first EC4_POST
        if Arrived(post_done)
        do action {
          first start;
          then accept AadlEvent via post_done {
            @Assert{k=AssertKind::post; f="<< post_done@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>";} }
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Beep {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
          then send sound_type.itm via sound_type {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_2_make_sound;

      transition UC1_2 : DispatchTransition  // audio check
        first UC1_2_make_sound
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_3_display_scan_badge;

      transition EC17 : DispatchTransition  // button not pressed in time, show sound failure
        first UC1_2_make_sound
        if Timeout(post_done, 10.0)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Sound_Failure {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Sound_Failure >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Sound_Failure >>";} }
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then send sound_type.itm via sound_type {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC17_audio_fail;

      transition EC17a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC17_audio_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC17a_timeout : DispatchTransition
        first EC17_audio_fail
        if Timeout(post_done, 15.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_3 : Transition  // scan badge
        first UC1_3_display_scan_badge
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then UC1_3_do_scan;

      transition UC1_3a : DispatchTransition  // badge scan done
        first UC1_3_do_scan
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then send new AadlEvent() via authenticate_clinician {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_4_authenticate_clinician;

      transition UC1_3_rescan : DispatchTransition  // no badge scanned:  is the scanner working? (RA(7))
        first UC1_3_do_scan
        if Timeout(do_scan, props.Badge_Scan_Timeout_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge_Or_Check_Scanner >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge_Or_Check_Scanner >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then UC1_3_do_scan;

      transition UC1_4 : DispatchTransition  // clinician authentication passed
        first UC1_4_authenticate_clinician
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then send new AadlEvent() via do_scan {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_5_display_scan_wristband;

      transition EC14 : DispatchTransition  // clinician authentication failed
        first UC1_4_authenticate_clinician
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail {
            @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC14_clinician_authentication_fail;

      transition EC14a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC14_clinician_authentication_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC14a_timeout : DispatchTransition
        first EC14_clinician_authentication_fail
        if Timeout(authenticate_clinician, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_5 : DispatchTransition  // wristband scan
        first UC1_5_display_scan_wristband
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then send new AadlEvent() via authenticate_patient {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_6_authenticate_patient;

      transition UC1_6 : DispatchTransition  // patient authentication passed
        first UC1_6_authenticate_patient
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Rx {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then send new AadlEvent() via do_scan {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_7_display_scan_Rx;

      transition EC15 : DispatchTransition  // patient authentication failed
        first UC1_6_authenticate_patient
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail {
            @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC15_patient_authentication_fail;

      transition EC15a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC15_patient_authentication_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC15a_timeout : DispatchTransition
        first EC15_patient_authentication_fail
        if Timeout(authenticate_patient, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_7 : DispatchTransition  // scan vial
        first UC1_7_display_scan_Rx
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then send new AadlEvent() via authenticate_prescription {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_8_authenticate_Rx;

      transition UC1_8 : DispatchTransition  // prescription authentication passed:  tell prescription checker to do its thing
        first UC1_8_authenticate_Rx
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then send new AadlEvent() via check_prescription {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_9_drug_check;

      transition EC16 : DispatchTransition  // prescription authentication failed
        first UC1_8_authenticate_Rx
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail {
            @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC16_Rx_authentication_fail;

      transition EC16a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC16_Rx_authentication_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC16a_timeout : DispatchTransition
        first EC16_Rx_authentication_fail
        if Timeout(authenticate_prescription, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_9a : DispatchTransition  // drug not in library
        first UC1_9_drug_check
        if Arrived(drug_not_in_library)
        do action {
          first start;
          then accept AadlEvent via drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::drug_not_in_library >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::drug_not_in_library >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_9_drug_not_in_library;

      transition UC1_9b_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first UC1_9_drug_not_in_library
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_9b_timeout : DispatchTransition
        first UC1_9_drug_not_in_library
        if Timeout(check_prescription, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC3 : DispatchTransition  // check hard limits
        first UC1_9_drug_check
        if Arrived(hard_limit_violated)
        do action {
          first start;
          then accept AadlEvent via hard_limit_violated {
            @Assert{k=AssertKind::post; f="<< hard_limit_violated@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::hard_limit_violated >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::hard_limit_violated >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC3_hard_limit_fail;

      transition EC3a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC3_hard_limit_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC3a_timeout : DispatchTransition
        first EC3_hard_limit_fail
        if Timeout(hard_limit_violated, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC2 : DispatchTransition  // check soft limits
        first UC1_9_drug_check
        if Arrived(reject_soft_limit_exception)
        do action {
          first start;
          then accept AadlEvent via reject_soft_limit_exception {
            @Assert{k=AssertKind::post; f="<< reject_soft_limit_exception@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC2_soft_limit_rejected;

      transition EC2a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC2_soft_limit_rejected
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC2a_timeout : DispatchTransition
        first EC2_soft_limit_rejected
        if Timeout(reject_soft_limit_exception, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_9c : DispatchTransition  // prescription approved:  tell rate controller, which gets it ready
        first UC1_9_drug_check
        if Arrived(prescription_okay)
        do action {
          first start;
          then accept AadlEvent via prescription_okay {
            @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_infusion {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_10_display_insert_vial;

      transition UC1_10 : DispatchTransition  // insert vial and close door
        first UC1_10_display_insert_vial
        if Arrived(door_closed)
        do action {
          first start;
          then accept AadlEvent via door_closed {
            @Assert{k=AssertKind::post; f="<< door_closed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Attach_Tube {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Attach_Tube and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Attach_Tube and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign vial_loaded.itm.value := true {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send vial_loaded.itm via vial_loaded {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_11_display_attach_tube;

      transition UC1_11 : DispatchTransition  // attach tube
        first UC1_11_display_attach_tube
        if Timeout(door_closed, 20.0)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_12_display_prime_pump;

      transition UC1_12 : DispatchTransition  // start priming
        first UC1_12_display_prime_pump
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_12_prime_start;

      transition UC1_13 : DispatchTransition  // stop priming
        first UC1_12_prime_start
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via end_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_13_display_insert_needle;

      transition EC6 : DispatchTransition  // priming failure
        first UC1_12_prime_start
        if Timeout(begin_priming, props.Prime_Time_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Priming_Failure {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
              "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
              "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
          then send new AadlEvent() via end_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
              "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
          then send new AadlEvent() via priming_failure {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
              "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC6_display_priming_fail;

      transition EC6a_stop_button_pressed : DispatchTransition  // end the infusion (UC1.17) on stop button or timeout
        first EC6_display_priming_fail
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC6a_timeout : DispatchTransition
        first EC6_display_priming_fail
        if Timeout(begin_priming, 90.0)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_15 : DispatchTransition  // start infusion
        first UC1_13_display_insert_needle
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_infusion {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_15_continue_basal;

      transition EC24_wristband_pause : DispatchTransition  // inactive:  the clinician must be authenticated again
        first UC1_5_display_scan_wristband
        if Timeout(display_message, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_wristband;

      transition EC24_wristband_resume : DispatchTransition  // authenticated:  ask for the step again
        first EC24_wristband
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then send new AadlEvent() via do_scan {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_5_display_scan_wristband;

      transition EC24_wristband_scan : DispatchTransition  // the badge's, or late:  not the step's
        first EC24_wristband
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done;
          then done;
        }
        then EC24_wristband;

      transition EC24_wristband_fail : DispatchTransition  // the badge's
        first EC24_wristband
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail;
          then done;
        }
        then EC24_wristband;

      transition EC24_label_pause : DispatchTransition
        first UC1_7_display_scan_Rx
        if Timeout(display_message, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_label;

      transition EC24_label_resume : DispatchTransition
        first EC24_label
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Rx {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then send new AadlEvent() via do_scan {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_7_display_scan_Rx;

      transition EC24_label_scan : DispatchTransition  // the badge's, or late:  not the step's
        first EC24_label
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done;
          then done;
        }
        then EC24_label;

      transition EC24_label_fail : DispatchTransition  // the badge's
        first EC24_label
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail;
          then done;
        }
        then EC24_label;

      transition EC24_check_pause : DispatchTransition
        first UC1_9_drug_check
        if Timeout(check_prescription, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_check;

      transition EC24_check_resume : DispatchTransition
        first EC24_check
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then send new AadlEvent() via check_prescription {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_9_drug_check;

      transition EC24_vial_pause : DispatchTransition
        first UC1_10_display_insert_vial
        if Timeout(display_message, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_vial;

      transition EC24_vial_resume : DispatchTransition
        first EC24_vial
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_10_display_insert_vial;

      transition EC24_vial_door : DispatchTransition  // by no one authenticated:  it is asked for again
        first EC24_vial
        if Arrived(door_closed)
        do action {
          first start;
          then accept AadlEvent via door_closed {
            @Assert{k=AssertKind::post; f="<< door_closed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then done;
        }
        then EC24_vial;

      transition EC24_prime_pause : DispatchTransition
        first UC1_12_display_prime_pump
        if Timeout(display_message, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_prime;

      transition EC24_prime_resume : DispatchTransition
        first EC24_prime
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_12_display_prime_pump;

      transition EC24_prime_start : DispatchTransition  // by no one authenticated
        first EC24_prime
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then done;
        }
        then EC24_prime;

      transition EC24_needle_pause : DispatchTransition
        first UC1_13_display_insert_needle
        if Timeout(display_message, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
              "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via long_pause;
          then done;
        }
        then EC24_needle;

      transition EC24_needle_resume : DispatchTransition
        first EC24_needle
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_13_display_insert_needle;

      transition EC24_needle_start : DispatchTransition  // by no one authenticated
        first EC24_needle
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then done;
        }
        then EC24_needle;

      transition EC24_check_okay : DispatchTransition  // approved just as the clinician was found inactive
        first EC24_check
        if Arrived(prescription_okay)
        do action {
          first start;
          then accept AadlEvent via prescription_okay {
            @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_infusion {
            @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC24_vial;

      transition UC1_16 : DispatchTransition  // stop button
        first UC1_15_continue_basal
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via halt_infusion {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_16_stop_button_pressed;

      transition UC7 : DispatchTransition  // resume after stop
        first UC1_16_stop_button_pressed
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_infusion {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_15_continue_basal;

      transition UC5 : DispatchTransition  // resume after the network's KVO rate;  otherwise rate controller does nothing
        first UC1_15_continue_basal
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send new AadlEvent() via begin_infusion {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed and "+
              "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_15_continue_basal;

      transition EC20 : DispatchTransition  // low reservoir:  Alarm_Thread warns, and drops the rate to KVO
        first UC1_15_continue_basal
        if Arrived(low_reservoir)
        do action {
          first start;
          then accept AadlEvent via low_reservoir {
            @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC20_KVO_until_stop;

      transition EC21 : DispatchTransition  // empty reservoir:  Alarm_Thread stops the pump;  end the infusion
        first UC1_15_continue_basal
        if Arrived(empty_reservoir)
        do action {
          first start;
          then accept AadlEvent via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC13 : DispatchTransition  // maximum drug per hour:  Alarm_Thread warns, and drops the rate to KVO
        first UC1_15_continue_basal
        if Arrived(at_max_drug_per_hour)
        do action {
          first start;
          then accept AadlEvent via at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< at_max_drug_per_hour@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC13_KVO_until_stop;

      transition EC13_stop : DispatchTransition  // stop button:  the pump stops, and 'start' would not resume it
        first EC13_KVO_until_stop
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then send new AadlEvent() via halt_infusion {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC13_start : DispatchTransition  // start button:  no begin_infusion, which Rate_Controller would not heed
        first EC13_KVO_until_stop
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC13_KVO_until_stop;

      transition EC13_low : DispatchTransition  // low reservoir, at the KVO rate already
        first EC13_KVO_until_stop
        if Arrived(low_reservoir)
        do action {
          first start;
          then accept AadlEvent via low_reservoir {
            @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC13_KVO_until_stop;

      transition EC13_empty : DispatchTransition  // empty reservoir:  Alarm_Thread stops the pump
        first EC13_KVO_until_stop
        if Arrived(empty_reservoir)
        do action {
          first start;
          then accept AadlEvent via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC13_KVO_until_stop;

      transition EC13_after_stop : DispatchTransition  // maximum drug per hour just as the pump was stopped:  'start' would not resume it
        first UC1_16_stop_button_pressed
        if Arrived(at_max_drug_per_hour)
        do action {
          first start;
          then accept AadlEvent via at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< at_max_drug_per_hour@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC13_halt : DispatchTransition  // an alarm stops the pump:  the infusion is over
        first EC13_KVO_until_stop
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC20_stop : DispatchTransition  // stop button:  the pump stops, and 'start' would not resume it
        first EC20_KVO_until_stop
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then send new AadlEvent() via halt_infusion {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition EC20_start : DispatchTransition  // start button:  no begin_infusion, which Rate_Controller would not heed
        first EC20_KVO_until_stop
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC20_KVO_until_stop;

      transition EC20_empty : DispatchTransition  // empty reservoir:  Alarm_Thread stops the pump
        first EC20_KVO_until_stop
        if Arrived(empty_reservoir)
        do action {
          first start;
          then accept AadlEvent via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then EC20_KVO_until_stop;

      transition EC20_halt : DispatchTransition  // an alarm stops the pump:  the infusion is over
        first EC20_KVO_until_stop
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition KVO : DispatchTransition  // another alarm or warning's KVO rate
        first UC1_15_continue_basal
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< pump_at_KVO_rate@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Held_At_KVO >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then KVO_until_stop;

      transition KVO_stop : DispatchTransition  // stop button:  the pump stops, and 'start' would not resume it
        first KVO_until_stop
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then send new AadlEvent() via halt_infusion {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition KVO_start : DispatchTransition  // start button:  no begin_infusion, which Rate_Controller would not heed
        first KVO_until_stop
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then KVO_until_stop;

      transition KVO_low : DispatchTransition  // low reservoir, at the KVO rate already
        first KVO_until_stop
        if Arrived(low_reservoir)
        do action {
          first start;
          then accept AadlEvent via low_reservoir {
            @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then KVO_until_stop;

      transition KVO_empty : DispatchTransition  // empty reservoir:  Alarm_Thread stops the pump
        first KVO_until_stop
        if Arrived(empty_reservoir)
        do action {
          first start;
          then accept AadlEvent via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then KVO_until_stop;

      transition KVO_halt : DispatchTransition  // an alarm stops the pump:  the infusion is over
        first KVO_until_stop
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition KVO_after_stop : DispatchTransition  // an alarm or warning's KVO rate while stopped:  'start' would not resume it
        first UC1_16_stop_button_pressed
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< pump_at_KVO_rate@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Held_At_KVO >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition Halt : DispatchTransition  // an alarm stops the pump:  the infusion is over
        first UC1_15_continue_basal
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition Halt_after_stop : DispatchTransition  // an alarm while stopped:  'start' would not resume it
        first UC1_16_stop_button_pressed
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_17a : DispatchTransition  // stop pressed again:  end the infusion
        first UC1_16_stop_button_pressed
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_17_display_remove_needle;

      transition UC1_17 : Transition  // remove needle
        first UC1_17_display_remove_needle
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
          then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
            @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
          then send sound_type.itm via sound_type;
          then done;
        }
        then UC1_17_remove_needle;

      transition UC1_18 : DispatchTransition  // needle removed:  replace the vial with flushing liquid
        first UC1_17_remove_needle
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign display_message.itm.value :=
            iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>";} }
          then assign vial_loaded.itm.value := false {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
          then send vial_loaded.itm via vial_loaded {
            @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC8_2_display_replace_vial;

      transition UC8_4 : DispatchTransition  // flush button:  pump the flushing liquid
        first UC8_2_display_replace_vial
        if Arrived(flush_button_pressed)
        do action {
          first start;
          then accept AadlEvent via flush_button_pressed {
            @Assert{k=AssertKind::post; f="<< flush_button_pressed@now >>";} }
          then assign display_message.itm.value :=
            iPCA_Types::Message::Flushing_Press_Stop_To_End {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
          then send new AadlEvent() via begin_flushing {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC8_5_flushing;

      transition UC8_5 : DispatchTransition  // stop button:  flushed;  remove the flushing liquid
        first UC8_5_flushing
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign display_message.itm.value :=
            iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
          then send new AadlEvent() via end_flushing {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_18_display_remove_vial;

      transition UC1_19 : DispatchTransition  // vial removed:  turn off
        first UC1_18_display_remove_vial
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed {
            @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::turn_off {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::turn_off >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::turn_off >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then UC1_19_display_turn_off_pump;

      transition UC1_19a : DispatchTransition  // turned off
        first UC1_19_display_turn_off_pump
        if Arrived(turn_off)
        do action {
          first start;
          then accept AadlEvent via turn_off {
            @Assert{k=AssertKind::post; f="<< turn_off@now >>";} }
          then assign log_event.itm.value := new iPCA_Types::EventRecord(
            seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off) {
            @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>";} }
          then send log_event.itm via log_event;
          then done;
        }
        then Power_Down;
    }
    //annex EMV2 (error model, 9 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }
}
