//Human_Machine_Interface.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Human_Machine_Interface.aadl
package Human_Machine_Interface {
  doc
  /*
   * Human_Machine_Interface.aadl
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data BLESS_Types::Boolean;

  #blackbox part def HMI :> System {
    //external interaction
    port ui_image : Physical_Types::ImagePort { doc /* image seen by clinician */ }
    port ui_sound : Physical_Types::SoundPort { doc /* sound heard */ }
    port ui_touch : Physical_Types::'~TouchPort' { doc /* finger(s) on screen */ }
    //internal signals
    port alarm : FG::'~Alarm_Indication' { doc /* alarm and warning signals */ }
    port alarm_inactivation : BLESS_Types::BooleanPort { doc /* user suspends alarms */ }
    port from_operation : FG::'~Operation_GUI' { doc /* user interface */ }
    //buses
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port dc_clock : RequiresBusAccess {
      in ref :>> type : Buses::Clock;
      doc /* display clock */
    }
    port sc_clock : RequiresBusAccess {
      in ref :>> type : Buses::Clock;
      doc /* sound clock */
    }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
    port hdmi_bus : ProvidesBusAccess {
      out ref :>> type : Buses::HDMI;
      doc /* external monitor */
    }
    port vga_bus : ProvidesBusAccess {
      out ref :>> type : Buses::VGA;
      doc /* classic monitor interface */
    }
  }

  #whitebox part def 'HMI.i' :> HMI {
    part ts : 'Touch_Screen.i';
    part dc : 'Display_Controller.i';
    part sp : 'Speaker.i';
    part sc : 'Sound_Controller.i';
    //make scanner external???
    //	  bs : device Barcode_Scanner.i;
    //find out how CubieTruck generates external bus connections, like USB, HDMI, etc.
  }

  //touch screen display
  #blackbox part def Touch_Screen :> Abstract_Devices::Abstract_Touch_Screen {
    //		features
    //			video_bus: requires bus access Buses::Video_Bus;
    //			ui_image: out data port Physical_Types::Image; --image seen by clinician
    //			image: in data port; --image type from controller
    //			power_supply: requires bus access Buses::Power_Supply;
    //			mtm_bus: requires bus access Buses::MTM_Bus;
    //			ui_touch: in data port Physical_Types::Touch;
    //			finger_location: out event data port;
  }

  #whitebox part def 'Touch_Screen.i' :> Touch_Screen;

  //controller for display
  //on cubieTruck:  ARM Mali-400 graphics processor
  #blackbox part def Display_Controller :> Abstract_Devices::Abstract_Display_Controller {
    //	features
    //	  system_bus : requires bus access Buses::System_Bus;
    //refine video_bus for either HDMI or VGA
    //    video_bus : provides bus access Buses::Video_Bus;
    //	  dc_clock : requires bus access Buses::Clock;
    //		power_supply : requires bus access Buses::Power_Supply;
    //		mtm_bus : requires bus access Buses::MTM_Bus;
  }

  #whitebox part def 'Display_Controller.i' :> Display_Controller;

  //sound maker
  #blackbox part def Speaker :> Abstract_Devices::Abstract_Speaker {
    //	features
    //	  	audio_bus : requires bus access Buses::Audio_Bus;
    //	  	sound : out data port Physical_Types::Sound;
  }

  #whitebox part def 'Speaker.i' :> Speaker;

  //sound controller
  #blackbox part def Sound_Controller :> Abstract_Devices::Abstract_Sound_Controller {
    //	features
    //	  system_bus : requires bus access Buses::System_Bus;
    //	  	audio_bus : provides bus access Buses::Audio_Bus;
    //		power_supply : requires bus access Buses::Power_Supply;
    //		sc_clock : requires bus access Buses::Clock;
    //		mtm_bus : requires bus access Buses::MTM_Bus;
  }

  #whitebox part def 'Sound_Controller.i' :> Sound_Controller;

  //this represents an optical or RFID scanner to read
  //drug labels, patient wristbands, and clinician badges
  #blackbox part def Barcode_Scanner :> Abstract_Devices::Abstract_Scanner {
    //  features
    //		barcode_signal : in data port;  --light from label(s) bar code (or QR or whatever)
    //		barcode_illumination : out data port;  --laser light on barcode
    //    do_scan: in event port;                    --tell scanner to scan
    //    scan_done: out event port;                   --scan completed
    //    scan_data: out event data port;  --data from scanner
  }

  #whitebox part def 'Barcode_Scanner.i' :> Barcode_Scanner;
}
