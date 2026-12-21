//Logging.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Logging.aadl
package Logging {
  private import AADLpp::*;
  private import ScalarValues::*;

  //  with
  //    Storage_Services;
  //brl:  the design document section 8 Logging Services does not
  //provide sufficient information to design the AADL
  attribute def Log_Message {
    // a time stamp via the system time
    // an indicator of the source component ID that generated it
    // a vendor defined message
  }
  item def Log_MessageItem :> AadlData { attribute value : Log_Message :>> value; }
  item def Log_MessageEvent :> AadlEventData { attribute value : Log_Message :>> value; }
  port def Log_MessagePort :> DataPort { out item itm : Log_MessageItem :>> itm; }
  port def '~Log_MessagePort' :> Log_MessagePort::'~Log_MessagePort', AADLpp::'~DataPort';
  port def Log_MessageEventPort :> EventDataPort { out item itm : Log_MessageEvent :>> itm; }
  port def '~Log_MessageEventPort' :> Log_MessageEventPort::'~Log_MessageEventPort',
      AADLpp::'~EventDataPort';

  #blackbox part def Logging_Process :> Process;

  #blackbox part def Security_Logger :> Thread;

  #blackbox part def Fault_Logger :> Device;

  #blackbox part def Event_Logger :> Thread;
}
