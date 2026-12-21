//Buses.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Buses.aadl
package Buses {
  doc
  /*
   * Buses.aadl
   * bus components in platform
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //main system bus
  #blackbox part def System_Bus :> Bus {
    //senders on a system bus can drop a message (ServiceOmission), or stop completely
    //(EarlyServiceTermination)
    //errors are propagated from components with bus access to connections bound to the bus
    //need to send NetworkFailure type when in FailStop state for the bus itself to break
    //annex EMV2 (error model, 26 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'System_Bus.i' :> System_Bus;

  //connection between display and its controller
  #blackbox part def Video_Bus :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Video_Bus.i' :> Video_Bus;

  //connection between speaker and its amplifier
  #blackbox part def Audio_Bus :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Audio_Bus.i' :> Audio_Bus;

  //connection to external ethernet
  #blackbox part def CAT5 :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'CAT5.i' :> CAT5;

  //connection to external maintenance controller (this may be MTM_Bus, too)
  #blackbox part def Maintenance_Bus :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Maintenance_Bus.i' :> Maintenance_Bus;

  //Module Test and Maintenance Bus  IEEE 1149.5-1995
  //internal maintenance bus
  #blackbox part def MTM_Bus :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'MTM_Bus.i' :> MTM_Bus;

  //general purpose input/output
  //connection to peripherals
  #blackbox part def GPIO :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'GPIO.i' :> GPIO;

  //clock connection
  #blackbox part def Clock :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Clock.i' :> Clock;

  //security provisioning
  #blackbox part def Provisioning_Bus :> Bus {
    //annex EMV2 (error model, 11 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Provisioning_Bus.i' :> Provisioning_Bus;

  //power supply
  #blackbox part def Power_Supply :> Bus {
    //power bus modeled to only propagate power supply failure
    //of course power traces can break, so the power bus itself could be source of error,
    //but we choose to model it more simply
    // missing bus access property definition
    //annex EMV2 (error model, 8 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Power_Supply.i' :> Power_Supply;

  //Universal Asynchronous Receiver-Transmitter (UART)
  //classic 1553 serial channel to TTY
  #blackbox part def Serial_Bus :> Bus;

  #whitebox part def 'Serial_Bus.i' :> Serial_Bus;

  //Universal Serial Bus (USB)
  #blackbox part def USB :> Bus;

  #whitebox part def 'USB.i' :> USB;

  //High-Definition Multimedia Interface (HDMI)
  #blackbox part def HDMI :> Bus;

  #whitebox part def 'HDMI.i' :> HDMI;

  //Serial Peripheral Interface (SPI)
  #blackbox part def SPI :> Bus;

  #whitebox part def 'SPI.i' :> SPI;

  //Low Pin Count (LPC)
  #blackbox part def LPC :> Bus;

  #whitebox part def 'LPC.i' :> LPC;

  //Low Voltage Differential Signaling (LVDS)
  #blackbox part def LVDS :> Video_Bus;

  #whitebox part def 'LVDS.i' :> LVDS;

  //classic monitor bus
  #blackbox part def VGA :> Video_Bus;

  #whitebox part def 'VGA.i' :> VGA;
}
