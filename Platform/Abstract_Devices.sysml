//Abstract_Devices.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Abstract_Devices.aadl
package Abstract_Devices {
  doc
  /*
   * Abstract_Devices.aadl
   * devices show up in both the physical architecture, and the functional architecture
   * to make them both refer to the same thing, platform devices are defined as 'abstract' and then
   * refined into 'device' or 'thread' for each architecture with eventually the threads bound to the devices
   * this requires setting Actual_Function_Binding of the thread to the physical device
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //maintenance access
  #blackbox part def Abstract_Maintenance_Processor :> Abstract {
    port maintenance_bus : RequiresBusAccess { in ref :>> type : Buses::Maintenance_Bus; }
    port provision_bus : RequiresBusAccess { in ref :>> type : Buses::Provisioning_Bus; }
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port mp_clock : RequiresBusAccess { in ref :>> type : Buses::Clock; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
  }

  //security processor
  #blackbox part def Abstract_Crypto_Processor :> Abstract {
    port cc : FG::Crypto_Control { doc /* connection to cryptoprocessor */ }
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    //dedicated physical connection for trustworthy provisioning
    port provision_bus : RequiresBusAccess { in ref :>> type : Buses::Provisioning_Bus; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
  }

  //Network Interface Chip; Ethernet chip (set)
  #blackbox part def Abstract_NIC :> Abstract {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    //external connection to Ethernet, WiFi, etc.
    port ethernet : RequiresBusAccess { in ref :>> type : Buses::CAT5; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port nic_clock : RequiresBusAccess { in ref :>> type : Buses::Clock; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
  }

  //USB, serial, lvds
  #blackbox part def Abstract_External_Bus_Controller :> Abstract {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port serial_bus : ProvidesBusAccess {
      out ref :>> type : Buses::Serial_Bus;
      doc /* 1553 serial bus to text terminal through UART */
    }
    port usb_bus : ProvidesBusAccess {
      out ref :>> type : Buses::USB;
      doc /* to USB connector */
    }
    port lvds_bus : ProvidesBusAccess {
      out ref :>> type : Buses::LVDS;
      doc /* Low Voltage Differential Signaling (LVDS) */
    }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
  }

  //touch screen display
  #blackbox part def Abstract_Touch_Screen :> Abstract {
    //--EXTERNAL EFFECT
    port ui_image : Physical_Types::ImagePort { doc /* image seen by clinician */ }
    //--CONTROLLED VARIABLE
    port image : BLESS_Types::'~UntypedPort' { doc /* image type from controller */ }
    //--EXTERNAL PHENOMENON
    port ui_touch : Physical_Types::'~TouchPort' { doc /* finger(s) on screen */ }
    //--MOITORED VARIABLE
    port finger_location : BLESS_Types::UntypedEventPort;
  }

  //controller for display
  #blackbox part def Abstract_Display_Controller :> Abstract {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port video_bus : RequiresBusAccess { in ref :>> type : Buses::Video_Bus; }
    port dc_clock : RequiresBusAccess { in ref :>> type : Buses::Clock; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
    port hdmi_bus : RequiresBusAccess {
      in ref :>> type : Buses::HDMI;
      doc /* external monitor */
    }
    port vga_bus : RequiresBusAccess {
      in ref :>> type : Buses::VGA;
      doc /* classic monitor interface */
    }
  }

  //sound maker
  #blackbox part def Abstract_Speaker :> Abstract {
    port audio_bus : RequiresBusAccess { in ref :>> type : Buses::Audio_Bus; }
    port sound : Physical_Types::SoundPort;
  }

  //sound controller
  #blackbox part def Abstract_Sound_Controller :> Abstract {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port audio_bus : RequiresBusAccess { in ref :>> type : Buses::Audio_Bus; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port sc_clock : RequiresBusAccess { in ref :>> type : Buses::Clock; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
  }

  //power subsystem
  #blackbox part def Abstract_Power :> Abstract {
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port peripheral_power : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::MTM_Bus; }
  }

  //custom timers
  #blackbox part def Abstract_Timers :> Abstract {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::System_Bus; }
    port peripheral_power : RequiresBusAccess { in ref :>> type : Buses::Power_Supply; }
    //		flows
    //			p : flow path peripheral_power -> system_bus;
  }

  //this represents an optical or RFID scanner to read
  //drug labels, patient wristbands, and clinician badges
  #blackbox part def Abstract_Scanner :> Abstract {
    port barcode_signal : BLESS_Types::'~UntypedPort' {
      doc /* light from label(s) bar code (or QR or whatever) */
    }
    port barcode_illumination : BLESS_Types::UntypedPort { doc /* laser light on barcode */ }
    port do_scan : '~EventPort' { doc /* tell scanner to scan */ }
    port scan_done : EventPort { doc /* scan completed */ }
    port scan_data : BLESS_Types::UntypedEventPort { doc /* data from scanner */ }
  }
}
