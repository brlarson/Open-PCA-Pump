//Device_Drivers.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Device_Drivers.aadl
package Device_Drivers {
  doc
  /*
   * Device_Drivers.aadl
   * holds all platform device drivers
   * probably implemented in Genode if seL4 or in dom0 if Xen
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  //generic storage driver for any media
  #blackbox part def Write_Storage_Device_Driver :> Subprogram {
    port location : Parameter {
      //AADL parameter of Storage_Services::Track
    }
    port value : Parameter {
      //AADL parameter of Storage_Services::Block
    }
    port confirmation : Parameter {
      //AADL parameter of Storage_Services::Confirmation
      doc /* indication of success or failure */
    }
  }

  #blackbox part def Fetch_Storage_Device_Driver :> Subprogram {
    port location : Parameter {
      //AADL parameter of Storage_Services::Track
    }
    port value : Parameter {
      //AADL parameter of Storage_Services::Block
    }
    port confirmation : Parameter {
      //AADL parameter of Storage_Services::Confirmation
      doc /* indication of success or failure */
    }
  }

  //storage drivers for specific kinds of storage
  //eMMC embedded multi-media card
  #blackbox part def Write_Multi_Media_Card_Driver :> Write_Storage_Device_Driver;

  #blackbox part def Fetch_Multi_Media_Card_Driver :> Fetch_Storage_Device_Driver;

  //Secure Digital card	 storage
  #blackbox part def Write_SD_Card_Driver :> Write_Storage_Device_Driver;

  #blackbox part def Fetch_SD_Card_Driver :> Fetch_Storage_Device_Driver;

  //Universal Serial Bus storage
  #blackbox part def Write_USB_Storage_Driver :> Write_Storage_Device_Driver;

  #blackbox part def Fetch_USB_Storage_Driver :> Fetch_Storage_Device_Driver;

  //Serial AT Atachment	 storage
  #blackbox part def Write_SATA_Storage_Driver :> Write_Storage_Device_Driver;

  #blackbox part def Fetch_SATA_Storage_Driver :> Fetch_Storage_Device_Driver;
}
