//Hardware.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Hardware.aadl
package Hardware {
  doc
  /*
   * Hardware.aadl
   * physical hardware
   * everything in bill of materials goes here
   * deployed system will refine these with design choices
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //physical connections used on PCB
  //feature groups
  //AADL abstract components that are refined into devices
  //this represents a peripheral connected by GPIO pin(s)
  //extend this for each kind of sensor/actuator
  //reference this by the Actual_Function_Binding property of the abstract component
  //that also references it Genode driver
  //put a subcomponent for it in your implementation of Hardware::PCB
  #blackbox part def GPIO_Device :> Device {
    //connection to cpu
    port gpio : RequiresBusAccess { in ref :>> type : Buses::'GPIO.i'; }
    port power : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
  }

  //printed circuit board with chips and connectors
  #blackbox part def PCB :> System {
    //external connection to Ethernet, WiFi, etc.
    port ethernet : RequiresBusAccess { in ref :>> type : Buses::'CAT5.i'; }
    //dedicated physical connection for maintenance and trustworthy provisioning
    port maintenance_bus : RequiresBusAccess { in ref :>> type : Buses::'Maintenance_Bus.i'; }
    port sense : FG::Sensing { doc /* physical input to device */ }
    port act : FG::Actuation { doc /* what the device does */ }
    port connectors : FG::External_Connections;
    port ui : FG::User_Interface;
  }

  //implementation with subcomponents for parts
  #whitebox part def 'PCB.i' :> PCB {
    //system bus
    part main_bus : Buses::'System_Bus.i';
    //processor
    part cpu : 'CPU.i';
    //maintenance processor
    part maintenance : 'Maintenance_Processor.i';
    //network controller
    part nic : 'NIC.i';
    //user interface
    part hmi : Human_Machine_Interface::'HMI.i';
    //timers
    part timers : 'Timers.i';
    //USB, serial, LVDS
    part ebc : 'External_Bus_Controller.i';
    //					--display controller
    //			dc: device Display_Controller;
    //					--touch screen
    //			ts: device Touch_Screen;
    //					--sound controller
    //			sc: device Sound_Controller;
    //					--speaker
    //			piezo: device Speaker;
    //			  --video bus
    //			video_bus: bus Buses::Video_Bus;
    //			  --audio bus
    //			audio_bus: bus Buses::Audio_Bus;
    //security processor (TPM)
    //			sp: device Security::Crypto_Processor;
    //sound and image
    interface img : DataConnectionOut connect hmi.ui_image to ui.ui_image {
      doc /* image seen by clinician */
      //AADL:  port hmi.ui_image -> ui.ui_image
    }
    interface snd : DataConnectionOut connect hmi.ui_sound to ui.ui_sound {
      doc /* sound made by device */
      //AADL:  port hmi.ui_sound -> ui.ui_sound
    }
    //touch
    interface tch : DataConnectionIn connect ui.ui_touch to hmi.ui_touch {
      //AADL:  port ui.ui_touch -> hmi.ui_touch
    }
    //physical sense and act
    //			s: feature group sense <-> sa.sense;
    //			a: feature group sa.act <-> act;
    //system bus connections
    connection pb connect main_bus to cpu.system_bus {
      //AADL:  bus access main_bus -> cpu.system_bus
    }
    connection eb connect main_bus to ebc.system_bus {
      //AADL:  bus access main_bus -> ebc.system_bus
    }
    //			tb: bus access main_bus -> sp.system_bus;
    connection nb connect main_bus to nic.system_bus {
      //AADL:  bus access main_bus -> nic.system_bus
    }
    connection hmib connect main_bus to hmi.system_bus {
      //AADL:  bus access main_bus -> hmi.system_bus
    }
    connection mpb connect main_bus to maintenance.system_bus {
      //AADL:  bus access main_bus -> maintenance.system_bus
    }
    //ethernet connection
    connection e connect ethernet to nic.ethernet {
      //AADL:  bus access ethernet <-> nic.ethernet
    }
    //maintenance processor connection
    connection mc connect maintenance_bus to maintenance.maintenance_bus {
      //AADL:  bus access maintenance_bus -> maintenance.maintenance_bus
    }
    //security provisioning connection
    //			spc: bus access maintenance.provision_bus <-> sp.provision_bus;
    connection sb connect timers.system_bus to main_bus {
      //AADL:  bus access timers.system_bus -> main_bus
    }
    //external buses
    connection usb connect ebc.usb_bus to connectors.usb_bus {
      //AADL:  bus access ebc.usb_bus -> connectors.usb_bus
    }
    connection serial connect ebc.serial_bus to connectors.serial_bus {
      //AADL:  bus access ebc.serial_bus -> connectors.serial_bus
    }
    connection lvds connect ebc.lvds_bus to connectors.lvds_bus {
      //AADL:  bus access ebc.lvds_bus -> connectors.lvds_bus
    }
    connection vga connect hmi.vga_bus to connectors.vga_bus {
      //AADL:  bus access hmi.vga_bus -> connectors.vga_bus
    }
    connection hdmi connect hmi.hdmi_bus to connectors.hdmi_bus {
      //AADL:  bus access hmi.hdmi_bus -> connectors.hdmi_bus
    }
  }

  //with power
  #whitebox part def 'PCB.power' :> PCB, 'PCB.i' {
    //power supply
    part power : 'Power.i';
    //power distribution
    part power_bus : Buses::'Power_Supply.i';
    connection psb connect main_bus to power.system_bus {
      //AADL:  bus access main_bus -> power.system_bus
    }
    //power supply
    connection ps connect power.power_supply to power_bus {
      //AADL:  bus access power.power_supply -> power_bus
    }
    connection ps_p connect power_bus to cpu.power_supply {
      //AADL:  bus access power_bus -> cpu.power_supply
    }
    connection ps_mp connect power_bus to maintenance.power_supply {
      //AADL:  bus access power_bus -> maintenance.power_supply
    }
    //			ps_sp: bus access power_bus -> sp.power_supply;
    connection ps_n connect power_bus to nic.power_supply {
      //AADL:  bus access power_bus -> nic.power_supply
    }
    //                        ps_sa: bus access power.peripheral_power -> sa.power_supply;
    //--sensors/actuators may need different power
    connection ps_ebc connect power_bus to ebc.power_supply {
      //AADL:  bus access power_bus -> ebc.power_supply
    }
    connection ps_hmi connect power_bus to hmi.power_supply {
      //AADL:  bus access power_bus -> hmi.power_supply
    }
  }

  //with MTM
  #whitebox part def 'PCB.mp' :> PCB, 'PCB.power' {
    //internal maintenance bus
    part internal_maintenance_bus : Buses::'MTM_Bus.i';
    //internal maintenance bus
    connection mym connect maintenance.mtm_bus to internal_maintenance_bus {
      //AADL:  bus access maintenance.mtm_bus -> internal_maintenance_bus
    }
    connection mtm_p connect internal_maintenance_bus to cpu.mtm_bus {
      //AADL:  bus access internal_maintenance_bus -> cpu.mtm_bus
    }
    //			mtm_sp: bus access internal_maintenance_bus -> sp.mtm_bus;
    connection mtm_n connect internal_maintenance_bus to nic.mtm_bus {
      //AADL:  bus access internal_maintenance_bus -> nic.mtm_bus
    }
    //			mtm_sa: bus access internal_maintenance_bus -> sa.mtm_bus;
    connection mtm_hmi connect internal_maintenance_bus to hmi.mtm_bus {
      //AADL:  bus access internal_maintenance_bus -> hmi.mtm_bus
    }
  }

  #whitebox part def 'PCB.clock' :> PCB, 'PCB.mp' {
    //clock controller
    part clock_controller : 'Clock_Controller.i';
    //clock connections
    interface pcl : BusAccessConnection connect clock_controller.cpu_clock to cpu.cpu_clock;
    interface ncl : BusAccessConnection connect clock_controller.nic_clock to nic.nic_clock;
    interface mpcl : BusAccessConnection connect clock_controller.mp_clock to maintenance.mp_clock;
    interface dccl : BusAccessConnection connect clock_controller.dc_clock to hmi.dc_clock;
    interface sccl : BusAccessConnection connect clock_controller.sc_clock to hmi.sc_clock;
    connection mbus connect power.mtm_bus to internal_maintenance_bus {
      //AADL:  bus access power.mtm_bus -> internal_maintenance_bus
    }
    //			PCB_clock_new_connection2: bus access power.peripheral_power -> timers.peripheral_power;
  }

  //the processor, as yet undefined which kind
  #blackbox part def CPU :> Processor {
    //main system bus
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::'System_Bus.i'; }
    //test interface
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::'MTM_Bus.i'; }
    //connection to peripherals
    port gpio : ProvidesBusAccess { out ref :>> type : Buses::'GPIO.i'; }
    //clock
    port cpu_clock : RequiresBusAccess { in ref :>> type : Buses::'Clock.i'; }
    //power
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
  }

  #whitebox part def 'CPU.i' :> CPU {
    //memory
    part ram : 'RAM.i';
    //non-volatile memory (flash)
    part rom : 'FLASH.i';
    connection mtm_m connect mtm_bus to ram.mtm_bus {
      //AADL:  bus access mtm_bus -> ram.mtm_bus
    }
    connection mtm_f connect mtm_bus to rom.mtm_bus {
      //AADL:  bus access mtm_bus -> rom.mtm_bus
    }
    connection ps_m connect power_supply to ram.power_supply {
      //AADL:  bus access power_supply -> ram.power_supply
    }
    connection ps_f connect power_supply to rom.power_supply {
      //AADL:  bus access power_supply -> rom.power_supply
    }
    connection sb_m connect system_bus to ram.system_bus {
      //AADL:  bus access system_bus -> ram.system_bus
    }
    connection sb_f connect system_bus to rom.system_bus {
      //AADL:  bus access system_bus -> rom.system_bus
    }
    //annex EMV2 (error model, 25 lines) omitted:  AADL++ has no error model annex
  }

  //volatile random access memory
  //single-event upset become value error to bindings to RAM
  #blackbox part def RAM :> Memory {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::'System_Bus.i'; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::'MTM_Bus.i'; }
    //annex EMV2 (error model, 25 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'RAM.i' :> RAM;

  //non-volatile (FLASH) memory
  #blackbox part def FLASH :> Memory {
    port system_bus : RequiresBusAccess { in ref :>> type : Buses::'System_Bus.i'; }
    port power_supply : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
    port mtm_bus : RequiresBusAccess { in ref :>> type : Buses::'MTM_Bus.i'; }
    //annex EMV2 (error model, 19 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'FLASH.i' :> FLASH;

  //maintenance access
  #blackbox part def Maintenance_Processor :> Abstract_Devices::Abstract_Maintenance_Processor {
    // brl 5/15/2020 restored feature to get rid of error generated by DSE
    port maintenance_bus : RequiresBusAccess :>> maintenance_bus {
      in ref :>> type : Buses::Maintenance_Bus;
    }
    //    provision_bus : provides bus access Buses::Provisioning_Bus;
    //	  system_bus : requires bus access Buses::System_Bus;
    //		power_supply : requires bus access Buses::Power_Supply;
    //		mp_clock : requires bus access Buses::Clock;
    //		mtm_bus : provides bus access Buses::MTM_Bus;
  }

  #whitebox part def 'Maintenance_Processor.i' :> Maintenance_Processor;

  //Network Interface Chip; Ethernet chip (set)
  #blackbox part def NIC :> Abstract_Devices::Abstract_NIC {
    //	  system_bus : requires bus access Buses::System_Bus;
    //	  --external connection to Ethernet, WiFi, etc.
    // brl 5/15/2020 restored to get rid of DSE error
    port ethernet : RequiresBusAccess :>> ethernet { in ref :>> type : Buses::'CAT5.i'; }
    //		power_supply : requires bus access Buses::Power_Supply;
    //		nic_clock : requires bus access Buses::Clock;
    //		mtm_bus : requires bus access Buses::MTM_Bus;
  }

  #whitebox part def 'NIC.i' :> NIC;

  //power subsystem
  #blackbox part def Power :> Abstract_Devices::Abstract_Power {
    //		features
    //			power_supply: provides bus access Buses::Power_Supply;
    //			system_bus: requires bus access Buses::System_Bus;
    //			peripheral_power: provides bus access Buses::Power_Supply;
    //			mtm_bus: requires bus access Buses::MTM_Bus;
  }

  #whitebox part def 'Power.i' :> Power;

  //clock generator
  #blackbox part def Clock_Controller :> Device {
    //processor
    port cpu_clock : ProvidesBusAccess { out ref :>> type : Buses::'Clock.i'; }
    //network controller
    port nic_clock : ProvidesBusAccess { out ref :>> type : Buses::'Clock.i'; }
    //maintenance processor
    port mp_clock : ProvidesBusAccess { out ref :>> type : Buses::'Clock.i'; }
    //display controller
    port dc_clock : ProvidesBusAccess { out ref :>> type : Buses::'Clock.i'; }
    //sound controller
    port sc_clock : ProvidesBusAccess { out ref :>> type : Buses::'Clock.i'; }
    port clk_pwr : RequiresBusAccess { in ref :>> type : Buses::'Power_Supply.i'; }
  }

  #whitebox part def 'Clock_Controller.i' :> Clock_Controller;

  //switch to stand alone mode
  #blackbox part def stand_alone_switch :> Device {
    //MONITORED VARIABLE
    port stand_alone : BLESS_Types::UntypedPort { doc /* clinician disables ICE interface */ }
    //EXTERNAL PHENOMENON
    port switch_position : BLESS_Types::'~UntypedPort' { doc /* physical position of the switch */ }
  }

  #whitebox part def 'stand_alone_switch.i' :> stand_alone_switch {
    //stand-alone switch is error free
    //annex EMV2 (error model, 6 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //custom timers
  #blackbox part def Timers :> Abstract_Devices::Abstract_Timers {
    //		features
    //			system_bus: requires bus access Buses::System_Bus;
    //			peripheral_power: requires bus access Buses::Power_Supply;
  }

  #whitebox part def 'Timers.i' :> Timers;

  #blackbox part def External_Bus_Controller :> Abstract_Devices::Abstract_External_Bus_Controller;

  #whitebox part def 'External_Bus_Controller.i' :> External_Bus_Controller;
}
