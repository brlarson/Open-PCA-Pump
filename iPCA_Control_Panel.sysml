//iPCA_Control_Panel.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Control_Panel.aadl
package iPCA_Control_Panel {
  doc
  /*
   * iPCA_Control_Panel.aadl
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;

  //this is the thread type for the control panel
  #blackbox part def UI_Thread :> Thread {
    //thread that controls user interface
    //touch screen and speaker
    port Image : BLESS_Types::UntypedPort { doc /* image to be shown on control panel */ }
    port finger_location : BLESS_Types::'~UntypedEventPort' {
      doc /* location of finger touch on control panel */
    }
    port audio_signal : BLESS_Types::UntypedPort { doc /* audible alarm signal to control panel */ }
    //alarms
    port Alarm : iPCA_Types::'~AlarmTypeEventPort' {
      doc /* alarm indication and type to be displayed on the control panel */
    }
    port Warning : iPCA_Types::'~WarningTypeEventPort' {
      doc /* warning indication and type to be displayed on the control panel */
    }
    port alarm_signals : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* whether alarm signals sound, to be shown (R5.5.0(17), 2026-12-29) */
    }
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
    port cp_reset_alarm : EventPort { doc /* reset alarm(s) */ }
    //status
    port system_status : iPCA_Types::'~StatusTypeEventPort' {
      doc /* infusing, basal, KVO, stopped */
    }
    //power
    port remaining_battery_time : BLESS_Types::'~DurationPort';
    port using_battery_power : BLESS_Types::'~BooleanPort';
    port low_battery_warning : '~EventPort';
    //drug library limits from prescription checker
    port hard_limit_violated : '~EventPort';
    port soft_limit_warning : '~EventPort';
    //parameters
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* prescription to be confirmed */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    port confirm_soft_limit_exception : EventPort {
      doc /* clinician confirmed prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>";
        doc /* Not in BLESS (UI_Thread has no BLESS annex):  the UI thread's, sending it, that
          * the clinician approved the soft-limit exception, what Prescription_Checker's
          * confirm_soft_limit_exception assumes, as User_Interface_iPCA's states it (SFS
          * 2026-12-17:  the control panel in the pump's HMI, its connection begins here) */}
    }
    port reject_soft_limit_exception : EventPort {
      doc /* clinician rejected prescription */
      @Assert{k=AssertKind::guaranty;
        f="<< I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>";
        doc /* Not in BLESS (UI_Thread has no BLESS annex):  the UI thread's, sending it, that
          * the clinician did not approve the soft-limit exception, what Prescription_Checker's
          * reject_soft_limit_exception assumes, as User_Interface_iPCA's states it (SFS
          * 2026-12-17) */}
    }
    //message and tone
    port display_message : iPCA_Types::'~MessageEventPort' {
      doc /* message to be displayed on control panel and ICE console */
    }
    port sound_type : iPCA_Types::'~PcaSoundEventPort' {
      doc /* sound to be made by control panel and ICE console */
    }
    //actions
    port stop_button_pressed : EventPort { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : EventPort { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : EventPort { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port clinician_request_bolus : EventPort { doc /* clinician requests square bolus */ }
    port bolus_duration : Physical_Types::MinuteEventPort {
      doc /* set square bolus time */ }
    port turn_off : EventPort { doc /* the "off" switch was pressed */ }
    port patient_request_not_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : '~EventPort' {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //from security
    port clinician_name : BLESS_Types::'~StringPort' {
      doc /* clinician name extracted from scan data */
    }
    port patient_name : BLESS_Types::'~StringPort' {
      doc /* patient name extracted from scan data */
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);
  }

  //this is the thread implementation for the control panel
  #whitebox part def 'UI_Thread.i' :> UI_Thread {
    //annex EMV2 (error model, 79 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //this holds a thread that controls user interface (a.k.a. control panel)
  #blackbox part def UI_Process :> Process {
    //touch screen and speaker
    port Image : BLESS_Types::UntypedPort { doc /* image to be shown on screen */ }
    port finger_location : BLESS_Types::'~UntypedEventPort' {
      doc /* location of finger touch on screen */
    }
    port audio_signal : BLESS_Types::UntypedPort { doc /* audible alarm signal to speaker */ }
    //alarms
    port alarm : iPCA_Types::'~AlarmTypeEventPort' {
      doc /* alarm indication and type to be displayed on the control panel */
    }
    port warning : iPCA_Types::'~WarningTypeEventPort' {
      doc /* warning indication and type to be displayed on the control panel */
    }
    port alarm_signals : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* whether alarm signals sound, to be shown (R5.5.0(17), 2026-12-29) */
    }
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
    port cp_reset_alarm : EventPort { doc /* reset alarm(s) */ }
    //status
    port system_status : iPCA_Types::'~StatusTypeEventPort' {
      doc /* infusing, basal, KVO, stopped */
    }
    //power
    port remaining_battery_time : BLESS_Types::'~DurationPort';
    port using_battery_power : BLESS_Types::'~BooleanPort';
    port low_battery_warning : '~EventPort';
    //drug library limits from prescription checker
    port hard_limit_violated : '~EventPort';
    port soft_limit_warning : '~EventPort';
    //parameters
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* prescription to be confirmed */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    port confirm_soft_limit_exception : EventPort { doc /* clinician confirmed prescription */ }
    port reject_soft_limit_exception : EventPort { doc /* clinician rejected prescription */ }
    //message and tone
    port display_message : iPCA_Types::'~MessageEventPort' {
      doc /* message to be displayed on control panel and ICE console */
    }
    port sound_type : iPCA_Types::'~PcaSoundEventPort' {
      doc /* sound to be made by control panel and ICE console */
    }
    //actions
    port stop_button_pressed : EventPort { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : EventPort { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : EventPort { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port clinician_request_bolus : EventPort { doc /* clinician requests square bolus */ }
    port bolus_duration : Physical_Types::MinuteEventPort {
      doc /* set square bolus time */ }
    port turn_off : EventPort { doc /* the "off" switch was pressed */ }
    port patient_request_not_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : '~EventPort' {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //from security
    port clinician_name : BLESS_Types::'~StringPort' {
      doc /* clinician name extracted from scan data */
    }
    port patient_name : BLESS_Types::'~StringPort' {
      doc /* patient name extracted from scan data */
    }
  }

  //this is the implementation that actually has the thread subcomponent for the control panel
  #whitebox part def 'UI_Process.i' :> UI_Process {
    part ui_thread : 'UI_Thread.i';
    //touch screen and speaker
    interface ui_image : DataConnectionOut connect ui_thread.Image to Image;
    interface ui_touch : EventDataConnectionIn connect finger_location to ui_thread.finger_location;
    interface ui_sound : DataConnectionOut connect ui_thread.audio_signal to audio_signal;
    //alarms
    interface ui_alarm : EventDataConnectionIn connect alarm to ui_thread.Alarm;
    interface ui_warn : EventDataConnectionIn connect warning to ui_thread.Warning;
    interface ui_inac : EventDataConnectionOut
        connect ui_thread.alarm_inactivation to alarm_inactivation;
    interface ui_sig : EventDataConnectionIn connect alarm_signals to ui_thread.alarm_signals;
    interface ui_ra : EventConnectionOut connect ui_thread.cp_reset_alarm to cp_reset_alarm;
    //status
    interface ui_status : EventDataConnectionIn connect system_status to ui_thread.system_status;
    interface ui_hlv : EventConnectionIn
        connect hard_limit_violated to ui_thread.hard_limit_violated;
    interface ui_slw : EventConnectionIn connect soft_limit_warning to ui_thread.soft_limit_warning;
    //power
    interface rbt : DataConnectionIn
        connect remaining_battery_time to ui_thread.remaining_battery_time;
    interface ubp : DataConnectionIn connect using_battery_power to ui_thread.using_battery_power;
    interface lbw : EventConnectionIn connect low_battery_warning to ui_thread.low_battery_warning;
    //parameters
    interface rx_uit : DataConnectionIn connect prescription to ui_thread.prescription;
    interface conf_rx : EventConnectionOut
        connect ui_thread.confirm_soft_limit_exception to confirm_soft_limit_exception;
    interface rejct_rx : EventConnectionOut
        connect ui_thread.reject_soft_limit_exception to reject_soft_limit_exception;
    //actions
    interface stop_fl : EventConnectionOut
        connect ui_thread.stop_button_pressed to stop_button_pressed;
    interface start_fl : EventConnectionOut
        connect ui_thread.start_button_pressed to start_button_pressed;
    interface flush_fl : EventConnectionOut
        connect ui_thread.flush_button_pressed to flush_button_pressed;
    interface crb : EventConnectionOut
        connect ui_thread.clinician_request_bolus to clinician_request_bolus;
    interface sdb : EventDataConnectionOut
        connect ui_thread.bolus_duration to bolus_duration;
    interface off : EventConnectionOut connect ui_thread.turn_off to turn_off;
    interface prnts : EventConnectionIn
        connect patient_request_not_too_soon to ui_thread.patient_request_not_too_soon;
    interface prts : EventConnectionIn
        connect patient_request_too_soon to ui_thread.patient_request_too_soon;
    interface brf : EventConnectionIn connect bolus_refused to ui_thread.bolus_refused;
    //message and tone
    interface msg : EventDataConnectionIn connect display_message to ui_thread.display_message;
    interface ton : EventDataConnectionIn connect sound_type to ui_thread.sound_type;
    //names
    interface pm : DataConnectionIn connect patient_name to ui_thread.patient_name;
    interface cn : DataConnectionIn connect clinician_name to ui_thread.clinician_name;
    //annex EMV2 (error model, 41 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_Image : Forward { in :>> port_item = Image.itm; }
    action forward_alarm : Forward { in :>> port_item = alarm.itm; }
    action forward_audio_signal : Forward { in :>> port_item = audio_signal.itm; }
    action forward_clinician_name : Forward { in :>> port_item = clinician_name.itm; }
    action forward_bolus_duration : Forward { in :>> port_item = bolus_duration.itm; }
    action forward_bolus_refused : Forward { in :>> port_item = bolus_refused.itm; }
    action forward_clinician_request_bolus : Forward {
      in :>> port_item = clinician_request_bolus.itm;
    }
    action forward_confirm_soft_limit_exception : Forward {
      in :>> port_item = confirm_soft_limit_exception.itm;
    }
    action forward_cp_reset_alarm : Forward { in :>> port_item = cp_reset_alarm.itm; }
    action forward_display_message : Forward { in :>> port_item = display_message.itm; }
    action forward_finger_location : Forward { in :>> port_item = finger_location.itm; }
    action forward_hard_limit_violated : Forward { in :>> port_item = hard_limit_violated.itm; }
    action forward_low_battery_warning : Forward { in :>> port_item = low_battery_warning.itm; }
    action forward_patient_name : Forward { in :>> port_item = patient_name.itm; }
    action forward_patient_request_not_too_soon : Forward {
      in :>> port_item = patient_request_not_too_soon.itm;
    }
    action forward_patient_request_too_soon : Forward {
      in :>> port_item = patient_request_too_soon.itm;
    }
    action forward_prescription : Forward { in :>> port_item = prescription.itm; }
    action forward_reject_soft_limit_exception : Forward {
      in :>> port_item = reject_soft_limit_exception.itm;
    }
    action forward_remaining_battery_time : Forward {
      in :>> port_item = remaining_battery_time.itm;
    }
    action forward_soft_limit_warning : Forward { in :>> port_item = soft_limit_warning.itm; }
    action forward_sound_type : Forward { in :>> port_item = sound_type.itm; }
    action forward_start_button_pressed : Forward { in :>> port_item = start_button_pressed.itm; }
    action forward_flush_button_pressed : Forward { in :>> port_item = flush_button_pressed.itm; }
    action forward_stop_button_pressed : Forward { in :>> port_item = stop_button_pressed.itm; }
    action forward_system_status : Forward { in :>> port_item = system_status.itm; }
    action forward_turn_off : Forward { in :>> port_item = turn_off.itm; }
    action forward_using_battery_power : Forward { in :>> port_item = using_battery_power.itm; }
    action forward_warning : Forward { in :>> port_item = warning.itm; }
  }

  //this holds the touch screen and speaker devices, and a process which holds the ui control thread
  //R5.4.0(1) issue alarms and warnings R5.4.2(1) visual alarm signal R5.4.2(2) alarm indicator
  //appearance R5.4.2(3) see alarm signal
  //R5.4.2(4) alarm symbols
  //R5.4.3(1) audible alarms signals
  //R5.4.3(2) auditory volume
  //R5.4.3(3) alarm melody
  //R5.4.3(4) harmonic components
  //R5.5.0(1) control panel
  //R5.5.0(2) start button
  //R5.5.0(5) stop button
  //R5.5.0(7) clinician bolus request
  //R5.5.0(8) prescription confirmation
  //R5.5.0(9) soft limit confirmation
  //R5.5.0(11) show alarm
  //R5.5.0(12) sound alarm
  //R5.5.0(13) stop silences alarms
  //R5.5.0(14) inactivate audible alarms indefinitely
  //R5.5.0(15) inactivate audible alarms temporarily
  //R5.5.0(16) cancel alarm signal inactivation
  //R5.5.0(17) inactive auditory alarm symbol
  //R5.5.0(18) alert-stop-start sequence
  //R5.5.0(19) sound of audible alarm
  //R5.5.0(20) display of visual information
  //R5.5.0(21) tactile response
  //R5.8.0(6) prescription confirmation
  //R5.9.0(5) hard limit
  //R5.9.0(6) soft limit
  #blackbox part def Control_Panel :> System {
    //physical
    //EXTERNAL EFFECT
    port ui_image : Physical_Types::ImagePort;
    port ui_sound : Physical_Types::SoundPort;
    //EXTERNAL PHENOMENON
    port ui_touch : Physical_Types::'~TouchPort';
    //alarms
    port alarm : iPCA_Types::'~AlarmTypeEventPort' {
      doc /* alarm indication and type to be displayed on the control panel */
    }
    port warning : iPCA_Types::'~WarningTypeEventPort' {
      doc /* warning indication and type to be displayed on the control panel */
    }
    port alarm_signals : iPCA_Types::'~AlarmInactivationEventPort' {
      doc /* whether alarm signals sound, to be shown (R5.5.0(17), 2026-12-29) */
    }
    port alarm_inactivation : iPCA_Types::AlarmInactivationEventPort {
      doc /* "On","Alarm_Off","Alarm_Paused","Audio_Off","Audio_Paused" */
    }
    port cp_reset_alarm : EventPort { doc /* reset alarm(s) */ }
    port at_max_drug_per_hour : '~EventPort' { doc /* too much juice */ }
    //drug library limits
    port hard_limit_violated : '~EventPort';
    port soft_limit_warning : '~EventPort';
    //status
    port system_status : iPCA_Types::'~StatusTypeEventPort' {
      doc /* bolus, basal, KVO, stopped, square bolus */
    }
    //power
    port remaining_battery_time : BLESS_Types::'~DurationPort';
    port using_battery_power : BLESS_Types::'~BooleanPort';
    port low_battery_warning : '~EventPort';
    //parameters
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* prescription to be confirmed */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
    }
    port confirm_soft_limit_exception : EventPort { doc /* clinician confirmed prescription */ }
    port reject_soft_limit_exception : EventPort { doc /* clinician rejected prescription */ }
    //message and tone
    port display_message : iPCA_Types::'~MessageEventPort' {
      doc /* message to be displayed on control panel and ICE console */
    }
    port sound_type : iPCA_Types::'~PcaSoundEventPort' {
      doc /* sound to be made by control panel and ICE console */
    }
    //actions
    port stop_button_pressed : EventPort { doc /* clinician pressed "stop" button */ }
    port start_button_pressed : EventPort { doc /* clinician pressed "start" button */ }
    port flush_button_pressed : EventPort { doc /* clinician pressed "flush" button (UC8.4, 2026-12-29) */ }
    port turn_off : EventPort { doc /* the "off" switch was pressed */ }
    port clinician_request_bolus : EventPort { doc /* clinician requests square bolus */ }
    port bolus_duration : Physical_Types::MinuteEventPort {
      doc /* set square bolus time */ }
    port patient_request_not_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    port patient_request_too_soon : '~EventPort' {
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port bolus_refused : '~EventPort' {
      doc /* a clinician's bolus refused, its duration outside the limits (2026-12-29) */
      @Assert{k=AssertKind::'assume'; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //from security
    port clinician_name : BLESS_Types::'~StringPort' {
      doc /* clinician name extracted from scan data */
    }
    port patient_name : BLESS_Types::'~StringPort' {
      doc /* patient name extracted from scan data */
    }
    //internal bus
    port i_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::'Internal_Bus.i'; }
  }

  #whitebox part def 'Control_Panel.i' :> Control_Panel {
    part ui_process : 'UI_Process.i';
    part display : iPCA_Hardware::'PCA_Screen.i';  // touch-screen display on PCA pump
    part audible : iPCA_Hardware::'PCA_Speaker.i';  // sound maker for alarms, confirmation
    //internal bus
    connection display_to_i_bus connect i_bus to display.i_bus {
      //AADL:  bus access i_bus -> display.i_bus
    }
    connection audible_to_i_bus connect i_bus to audible.i_bus {
      doc /* unidirectional */
      //AADL:  bus access i_bus -> audible.i_bus
    }
    //physical
    interface hear : DataConnectionOut connect audible.sound to ui_sound;
    interface see : DataConnectionOut connect display.ui_image to ui_image;
    interface touch : DataConnectionIn connect ui_touch to display.ui_touch;
    //control panel process to physical devices
    interface img : DataConnection connect ui_process.Image to display.image;
    interface tch : EventDataConnection
        connect display.finger_location to ui_process.finger_location;
    interface snd : DataConnection connect ui_process.audio_signal to audible.audio_signal;
    //alarms
    interface alm : EventDataConnectionIn connect alarm to ui_process.alarm;
    interface wrn : EventDataConnectionIn connect warning to ui_process.warning;
    interface cpra : EventConnectionOut connect ui_process.cp_reset_alarm to cp_reset_alarm;
    //status
    interface sts : EventDataConnectionIn connect system_status to ui_process.system_status;
    //power
    interface rbt : DataConnectionIn
        connect remaining_battery_time to ui_process.remaining_battery_time;
    interface ubp : DataConnectionIn connect using_battery_power to ui_process.using_battery_power;
    interface lbw : EventConnectionIn connect low_battery_warning to ui_process.low_battery_warning;
    //drug library limits
    interface hlv : EventConnectionIn connect hard_limit_violated to ui_process.hard_limit_violated;
    interface slv : EventConnectionIn connect soft_limit_warning to ui_process.soft_limit_warning;
    //parameters
    interface pcn : DataConnectionIn connect prescription to ui_process.prescription;
    interface crx : EventConnectionOut
        connect ui_process.confirm_soft_limit_exception to confirm_soft_limit_exception;
    interface rrx : EventConnectionOut
        connect ui_process.reject_soft_limit_exception to reject_soft_limit_exception;
    //actions
    interface spf : EventConnectionOut connect ui_process.stop_button_pressed to stop_button_pressed;
    interface stf : EventConnectionOut
        connect ui_process.start_button_pressed to start_button_pressed;
    interface flf : EventConnectionOut
        connect ui_process.flush_button_pressed to flush_button_pressed;
    interface crb : EventConnectionOut
        connect ui_process.clinician_request_bolus to clinician_request_bolus;
    interface sdb : EventDataConnectionOut
        connect ui_process.bolus_duration to bolus_duration;
    interface ai : EventDataConnectionOut
        connect ui_process.alarm_inactivation to alarm_inactivation;
    interface sig : EventDataConnectionIn connect alarm_signals to ui_process.alarm_signals;
    interface off : EventConnectionOut connect ui_process.turn_off to turn_off;
    interface prnts : EventConnectionIn
        connect patient_request_not_too_soon to ui_process.patient_request_not_too_soon;
    interface prts : EventConnectionIn
        connect patient_request_too_soon to ui_process.patient_request_too_soon;
    interface brf : EventConnectionIn connect bolus_refused to ui_process.bolus_refused;
    //message and tone
    interface msg : EventDataConnectionIn connect display_message to ui_process.display_message;
    interface ton : EventDataConnectionIn connect sound_type to ui_process.sound_type;
    //names
    interface pm : DataConnectionIn connect patient_name to ui_process.patient_name;
    interface cn : DataConnectionIn connect clinician_name to ui_process.clinician_name;
    //the control panel is working if the ui process, touch screen, and speaker are working,
    //otherwise failed
    //annex EMV2 (error model, 45 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside (the
    // HMI's, SFS 2026-12-17)
    action forward_alarm : Forward { in :>> port_item = alarm.itm; }
    action forward_bolus_duration : Forward { in :>> port_item = bolus_duration.itm; }
    action forward_bolus_refused : Forward { in :>> port_item = bolus_refused.itm; }
    action forward_clinician_request_bolus : Forward {
      in :>> port_item = clinician_request_bolus.itm;
    }
    action forward_confirm_soft_limit_exception : Forward {
      in :>> port_item = confirm_soft_limit_exception.itm;
    }
    action forward_display_message : Forward { in :>> port_item = display_message.itm; }
    action forward_hard_limit_violated : Forward { in :>> port_item = hard_limit_violated.itm; }
    action forward_patient_request_not_too_soon : Forward {
      in :>> port_item = patient_request_not_too_soon.itm;
    }
    action forward_patient_request_too_soon : Forward {
      in :>> port_item = patient_request_too_soon.itm;
    }
    action forward_reject_soft_limit_exception : Forward {
      in :>> port_item = reject_soft_limit_exception.itm;
    }
    action forward_soft_limit_warning : Forward { in :>> port_item = soft_limit_warning.itm; }
    action forward_sound_type : Forward { in :>> port_item = sound_type.itm; }
    action forward_start_button_pressed : Forward { in :>> port_item = start_button_pressed.itm; }
    action forward_flush_button_pressed : Forward { in :>> port_item = flush_button_pressed.itm; }
    action forward_stop_button_pressed : Forward { in :>> port_item = stop_button_pressed.itm; }
    action forward_system_status : Forward { in :>> port_item = system_status.itm; }
    action forward_turn_off : Forward { in :>> port_item = turn_off.itm; }
    action forward_ui_image : Forward { in :>> port_item = ui_image.itm; }
    action forward_ui_sound : Forward { in :>> port_item = ui_sound.itm; }
    action forward_ui_touch : Forward { in :>> port_item = ui_touch.itm; }
    action forward_warning : Forward { in :>> port_item = warning.itm; }
  }
}
