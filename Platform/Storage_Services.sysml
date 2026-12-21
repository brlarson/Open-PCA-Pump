//Storage_Services.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Storage_Services.aadl
package Storage_Services {
  private import AADLpp::*;
  private import ScalarValues::*;

  //chunk of data to be stored
  attribute def Block;
  item def BlockItem :> AadlData { attribute value : Block :>> value; }
  item def BlockEvent :> AadlEventData { attribute value : Block :>> value; }
  port def BlockPort :> DataPort { out item itm : BlockItem :>> itm; }
  port def '~BlockPort' :> BlockPort::'~BlockPort', AADLpp::'~DataPort';
  port def BlockEventPort :> EventDataPort { out item itm : BlockEvent :>> itm; }
  port def '~BlockEventPort' :> BlockEventPort::'~BlockEventPort',
      AADLpp::'~EventDataPort';

  //confirmation of storage or retrieval
  attribute def Confirmation;
  item def ConfirmationItem :> AadlData { attribute value : Confirmation :>> value; }
  item def ConfirmationEvent :> AadlEventData { attribute value : Confirmation :>> value; }
  port def ConfirmationPort :> DataPort { out item itm : ConfirmationItem :>> itm; }
  port def '~ConfirmationPort' :> ConfirmationPort::'~ConfirmationPort', AADLpp::'~DataPort';
  port def ConfirmationEventPort :> EventDataPort { out item itm : ConfirmationEvent :>> itm; }
  port def '~ConfirmationEventPort' :> ConfirmationEventPort::'~ConfirmationEventPort',
      AADLpp::'~EventDataPort';

  //location of block
  attribute def Track;
  item def TrackItem :> AadlData { attribute value : Track :>> value; }
  item def TrackEvent :> AadlEventData { attribute value : Track :>> value; }
  port def TrackPort :> DataPort { out item itm : TrackItem :>> itm; }
  port def '~TrackPort' :> TrackPort::'~TrackPort', AADLpp::'~DataPort';
  port def TrackEventPort :> EventDataPort { out item itm : TrackEvent :>> itm; }
  port def '~TrackEventPort' :> TrackEventPort::'~TrackEventPort',
      AADLpp::'~EventDataPort';

  //block interface between volumes and multiplexer
  port def Block_Group :> FeatureGroup {
    port write_location : '~TrackEventPort';
    port write_value : '~BlockPort';
    port read_location : '~TrackEventPort';
    port read_value : BlockPort;
    port confirmation : ConfirmationEventPort { doc /* indication of success or failure */ }
  }
  port def '~Block_Group' :> AADLpp::'~FeatureGroup' {
    port write_location : TrackEventPort;
    port write_value : BlockPort;
    port read_location : TrackEventPort;
    port read_value : '~BlockPort';
    port confirmation : '~ConfirmationEventPort' { doc /* indication of success or failure */ }
  }
  interface def Block_Group_Connection :> FeatureGroupConnection {
    doc /* connects a Block_Group to a '~Block_Group', each member by its own connection in its own
      * direction */
    end port source : Block_Group;
    end port target : '~Block_Group';
    interface write_location : EventDataConnection
      connect target.write_location to source.write_location;
    interface write_value : DataConnection connect target.write_value to source.write_value;
    interface read_location : EventDataConnection
      connect target.read_location to source.read_location;
    interface read_value : DataConnection connect source.read_value to target.read_value;
    interface confirmation : EventDataConnection connect source.confirmation to target.confirmation;
  }
  interface def '~Block_Group_Connection' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* connects a '~Block_Group' to a Block_Group, each member by its own connection in its own
      * direction */
    end port source : '~Block_Group';
    end port target : Block_Group;
    interface write_location : EventDataConnection
      connect source.write_location to target.write_location;
    interface write_value : DataConnection connect source.write_value to target.write_value;
    interface read_location : EventDataConnection
      connect source.read_location to target.read_location;
    interface read_value : DataConnection connect target.read_value to source.read_value;
    interface confirmation : EventDataConnection connect target.confirmation to source.confirmation;
  }

  //POSIX file system interface
  port def File_System_Interface :> FeatureGroup {
  }
  port def '~File_System_Interface' :> AADLpp::'~FeatureGroup';
  interface def File_System_Interface_ConnectionIn :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's File_System_Interface to a contained part's:  in members down,
      * out members up */
    end port source : File_System_Interface;
    end port target : File_System_Interface;
  }

  //Database interface
  port def Database_Interface :> FeatureGroup {
  }
  port def '~Database_Interface' :> AADLpp::'~FeatureGroup';
  interface def Database_Interface_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Database_Interface to a contained part's:  in members down, out
      * members up */
    end port source : Database_Interface;
    end port target : Database_Interface;
  }

  //	The logical block device multiplexer is the sole client of the raw storage device driver.
  //It imposes a storage policy that assigns portions of the raw device to various other components
  //for their exclusive use.
  //It is possible for the block device multiplexer to manage more than one storage device; on
  //inexpensive products, this will be uncommon.
  //The block device multiplexer is flexible enough to map a set of hardware storage devices to a
  //desired set of logical storage volumes.
  #blackbox part def Logical_Block_Device_Multiplexer :> Thread {
    port logs : Block_Group;
    port files : Block_Group;
    port database : Block_Group;
  }

  #graybox part def 'Logical_Block_Device_Multiplexer.i' :> Logical_Block_Device_Multiplexer {
    //writer and reader need to refined for storage type
    //may add other writer/reader if more than one storage media
    part writer : Device_Drivers::Write_Storage_Device_Driver;
    part reader : Device_Drivers::Fetch_Storage_Device_Driver;
  }

  //volume for logging
  #blackbox part def Logging_Volume :> Thread {
    port sec_log : BLESS_Types::'~UntypedEventPort' { doc /* security occurrence log type */ }
    port fault_log : BLESS_Types::'~UntypedEventPort' { doc /* fault occurrence log type */ }
    port bg : '~Block_Group' { doc /* to block multiplexer */ }
    port get_security_log : '~EventPort';
    port the_security_log : BLESS_Types::UntypedEventPort { doc /* security log type */ }
    port get_fault_log : '~EventPort';
    port the_fault_log : BLESS_Types::UntypedEventPort { doc /* fault log type */ }
  }

  //volumes for database and file system
  #blackbox part def Logical_Volume :> Thread {
    port bg_in : Block_Group { doc /* from file system or database */ }
    port bg_out : '~Block_Group' { doc /* to block multiplexer */ }
  }

  #blackbox part def Medical_Application_File_System :> Thread {
    port filesystem : File_System_Interface;
    port bg_out : '~Block_Group' { doc /* to logical volume */ }
  }

  #blackbox part def Configuration_Database :> Thread {
    port database : Database_Interface;
    port bg_out : '~Block_Group' { doc /* to logical volume */ }
  }

  //this should be in its own partition or virtual machine
  #blackbox part def Storage_Process :> Process {
    port sec_log : BLESS_Types::'~UntypedEventPort' { doc /* security occurrence log type */ }
    port fault_log : BLESS_Types::'~UntypedEventPort' { doc /* fault occurrence log type */ }
    port get_security_log : '~EventPort';
    port the_security_log : BLESS_Types::UntypedEventPort { doc /* security log type */ }
    port get_fault_log : '~EventPort';
    port the_fault_log : BLESS_Types::UntypedEventPort { doc /* fault log type */ }
    port filesystem : File_System_Interface;
    port database : Database_Interface;
  }

  #whitebox part def 'Storage_Process.i' :> Storage_Process {
    part lv : Logging_Volume;  // Logical Volume 1:  Logging
    part mafs : Medical_Application_File_System;
    part cd : Configuration_Database;
    part lv2 : Logical_Volume;  // Logical Volume 2:  Application
    part lv3 : Logical_Volume;  // Logical Volume 3:  Configuration
    part mux : 'Logical_Block_Device_Multiplexer.i';
    interface a : '~Block_Group_Connection' connect lv2.bg_out to mux.files {
      //AADL:  feature group lv2.bg_out <-> mux.files
    }
    interface b : '~Block_Group_Connection' connect lv3.bg_out to mux.database {
      //AADL:  feature group lv3.bg_out <-> mux.database
    }
    interface c : Database_Interface_ConnectionIn connect database to cd.database {
      //AADL:  feature group database -> cd.database
    }
    interface d : '~Block_Group_Connection' connect cd.bg_out to lv3.bg_in {
      //AADL:  feature group cd.bg_out <-> lv3.bg_in
    }
    interface e : '~Block_Group_Connection' connect mafs.bg_out to lv2.bg_in {
      //AADL:  feature group mafs.bg_out <-> lv2.bg_in
    }
    interface f : File_System_Interface_ConnectionIn connect filesystem to mafs.filesystem {
      //AADL:  feature group filesystem <-> mafs.filesystem
    }
    interface g : Block_Group_Connection connect mux.logs to lv.bg;
    interface h : EventDataConnectionIn connect sec_log to lv.sec_log;
    interface i : EventDataConnectionIn connect fault_log to lv.fault_log;
    interface j : EventConnectionIn connect get_security_log to lv.get_security_log;
    interface k : EventDataConnectionOut connect lv.the_security_log to the_security_log;
    interface l : EventConnectionIn connect get_fault_log to lv.get_fault_log;
    interface m : EventDataConnectionOut connect lv.the_fault_log to the_fault_log;
  }
}
