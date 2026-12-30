//iPCA_HMI.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_HMI.aadl
package iPCA_HMI {
  private import AADLpp::*;
  private import ScalarValues::*;

  #blackbox part def HMI :> Human_Machine_Interface::HMI {
    port from_operation : iPCA_Feature_Groups::'~User_Interface_iPCA' :>> from_operation {
      doc /* user interface */
    }
    //Classifier_Substitution_Rule => Type_Extension;
    // SFS (2026-12-16):  iPCA feature groups, so their connections carry their members
    // (AADL leaves them the Platform's)
    port alarm : iPCA_Feature_Groups::'~Alarm_iPCA' :>> alarm;
    port to_safety : iPCA_Feature_Groups::Alarm_Control_iPCA {
      doc /* the clinician's reset, stop, start and alarm inactivation (2026-12-29) */ }
  }

  #whitebox part def 'HMI.i' :> HMI, Human_Machine_Interface::'HMI.i' {
    doc
    /*
     * SFS (2026-12-17):  the pump's HMI is its control panel, iPCA_Control_Panel's, which
     * neither the AADL model nor its SysML had in the pump:  the user's image, sound, and touch,
     * the operation subsystem's user interface, and the safety subsystem's alarms go to it and
     * from it.  Its cp_reset_alarm and alarm_inactivation, and its stop and start buttons, go to
     * the safety subsystem (to_safety, 2026-12-29).  Not connected:  the control panel's
     * prescription, battery, and patient and clinician names, which nothing in the HMI's
     * interface carries.  The HMI's touch screen and speaker, ts and sp, are the control panel's
     * display and audible, not a second display and speaker.
     */
    part control_panel : iPCA_Control_Panel::'Control_Panel.i';
    //the control panel's touch screen and speaker are the HMI's, not others beside them
    part :>> ts = control_panel.display;
    part :>> sp = control_panel.audible;
    //the user's image, sound, and touch
    interface ui_i : DataConnectionOut connect control_panel.ui_image to ui_image;
    interface ui_s : DataConnectionOut connect control_panel.ui_sound to ui_sound;
    interface ui_t : DataConnectionIn connect ui_touch to control_panel.ui_touch;
    //operation's user interface
    interface ui_system_status : EventDataConnectionIn
        connect from_operation.system_status to control_panel.system_status;
    interface ui_display_message : EventDataConnectionIn
        connect from_operation.display_message to control_panel.display_message;
    interface ui_sound_type : EventDataConnectionIn
        connect from_operation.sound_type to control_panel.sound_type;
    interface ui_hard_limit_violated : EventConnectionIn
        connect from_operation.hard_limit_violated to control_panel.hard_limit_violated;
    interface ui_soft_limit_warning : EventConnectionIn
        connect from_operation.soft_limit_warning to control_panel.soft_limit_warning;
    interface ui_patient_request_not_too_soon : EventConnectionIn
        connect from_operation.patient_request_not_too_soon to control_panel.patient_request_not_too_soon;
    interface ui_patient_request_too_soon : EventConnectionIn
        connect from_operation.patient_request_too_soon to control_panel.patient_request_too_soon;
    interface ui_bolus_refused : EventConnectionIn
        connect from_operation.bolus_refused to control_panel.bolus_refused;
    interface ui_at_max_drug_per_hour : EventConnectionIn
        connect from_operation.at_max_drug_per_hour to control_panel.at_max_drug_per_hour;
    interface ui_turn_off : EventConnectionOut
        connect control_panel.turn_off to from_operation.turn_off;
    interface ui_clinician_request_bolus : EventConnectionOut
        connect control_panel.clinician_request_bolus to from_operation.clinician_request_bolus;
    interface ui_bolus_duration : EventDataConnectionOut
        connect control_panel.bolus_duration to from_operation.clinician_bolus_duration;
    interface ui_stop_button_pressed : EventConnectionOut
        connect control_panel.stop_button_pressed to from_operation.stop_button_pressed;
    interface ui_start_button_pressed : EventConnectionOut
        connect control_panel.start_button_pressed to from_operation.start_button_pressed;
    interface ui_flush_button_pressed : EventConnectionOut
        connect control_panel.flush_button_pressed to from_operation.flush_button_pressed;
    interface ui_confirm_soft_limit_exception : EventConnectionOut
        connect control_panel.confirm_soft_limit_exception to from_operation.confirm_soft_limit_exception;
    interface ui_reject_soft_limit_exception : EventConnectionOut
        connect control_panel.reject_soft_limit_exception to from_operation.reject_soft_limit_exception;
    //alarms and warnings from safety
    interface ui_alarm : EventDataConnectionIn connect alarm.alarm to control_panel.alarm;
    interface ui_warning : EventDataConnectionIn connect alarm.warning to control_panel.warning;
    interface ui_signals : EventDataConnectionIn
        connect alarm.alarm_signals to control_panel.alarm_signals;
    //to safety (2026-12-29)
    interface s_reset : EventConnectionOut
        connect control_panel.cp_reset_alarm to to_safety.cp_reset_alarm;
    interface s_stop : EventConnectionOut
        connect control_panel.stop_button_pressed to to_safety.stop_button_pressed;
    interface s_start : EventConnectionOut
        connect control_panel.start_button_pressed to to_safety.start_button_pressed;
    interface s_inac : EventDataConnectionOut
        connect control_panel.alarm_inactivation to to_safety.alarm_inactivation;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_alarm_alarm : Forward { in :>> port_item = alarm.alarm.itm; }
    action forward_alarm_warning : Forward { in :>> port_item = alarm.warning.itm; }
    action forward_alarm_alarm_signals : Forward { in :>> port_item = alarm.alarm_signals.itm; }
    action forward_to_safety_cp_reset_alarm : Forward {
      in :>> port_item = to_safety.cp_reset_alarm.itm;
    }
    action forward_to_safety_stop_button_pressed : Forward {
      in :>> port_item = to_safety.stop_button_pressed.itm;
    }
    action forward_to_safety_start_button_pressed : Forward {
      in :>> port_item = to_safety.start_button_pressed.itm;
    }
    action forward_to_safety_alarm_inactivation : Forward {
      in :>> port_item = to_safety.alarm_inactivation.itm;
    }
    action forward_from_operation_at_max_drug_per_hour : Forward {
      in :>> port_item = from_operation.at_max_drug_per_hour.itm;
    }
    action forward_from_operation_bolus_refused : Forward {
      in :>> port_item = from_operation.bolus_refused.itm;
    }
    action forward_from_operation_clinician_bolus_duration : Forward {
      in :>> port_item = from_operation.clinician_bolus_duration.itm;
    }
    action forward_from_operation_clinician_request_bolus : Forward {
      in :>> port_item = from_operation.clinician_request_bolus.itm;
    }
    action forward_from_operation_confirm_soft_limit_exception : Forward {
      in :>> port_item = from_operation.confirm_soft_limit_exception.itm;
    }
    action forward_from_operation_display_message : Forward {
      in :>> port_item = from_operation.display_message.itm;
    }
    action forward_from_operation_hard_limit_violated : Forward {
      in :>> port_item = from_operation.hard_limit_violated.itm;
    }
    action forward_from_operation_patient_request_not_too_soon : Forward {
      in :>> port_item = from_operation.patient_request_not_too_soon.itm;
    }
    action forward_from_operation_patient_request_too_soon : Forward {
      in :>> port_item = from_operation.patient_request_too_soon.itm;
    }
    action forward_from_operation_reject_soft_limit_exception : Forward {
      in :>> port_item = from_operation.reject_soft_limit_exception.itm;
    }
    action forward_from_operation_soft_limit_warning : Forward {
      in :>> port_item = from_operation.soft_limit_warning.itm;
    }
    action forward_from_operation_sound_type : Forward {
      in :>> port_item = from_operation.sound_type.itm;
    }
    action forward_from_operation_start_button_pressed : Forward {
      in :>> port_item = from_operation.start_button_pressed.itm;
    }
    action forward_from_operation_flush_button_pressed : Forward {
      in :>> port_item = from_operation.flush_button_pressed.itm;
    }
    action forward_from_operation_stop_button_pressed : Forward {
      in :>> port_item = from_operation.stop_button_pressed.itm;
    }
    action forward_from_operation_system_status : Forward {
      in :>> port_item = from_operation.system_status.itm;
    }
    action forward_from_operation_turn_off : Forward {
      in :>> port_item = from_operation.turn_off.itm;
    }
    action forward_ui_image : Forward { in :>> port_item = ui_image.itm; }
    action forward_ui_sound : Forward { in :>> port_item = ui_sound.itm; }
    action forward_ui_touch : Forward { in :>> port_item = ui_touch.itm; }
  }
}
