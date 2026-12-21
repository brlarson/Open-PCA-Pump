//Feature_Groups.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Feature_Groups.aadl
package FG {
  doc
  /*
   * FG.aadl
   * feature groups for Medical_Device_Platform
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;
  //flag renames data Base_Types::Boolean;

  //AADL data model
  //security subsystem
  //wires
  //physical things like fluid, voltage, sound, etc.
  port def Sensing :> FeatureGroup {
    //physical measurements of Physical_Types such as voltage, temperature, luminosity, etc.
  }
  port def '~Sensing' :> AADLpp::'~FeatureGroup';
  interface def Sensing_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Sensing to a contained part's:  in members down, out members up
      * */
    end port source : Sensing;
    end port target : Sensing;
  }

  port def Actuation :> FeatureGroup {
    //physical actions like infuse drug, emit heat, cut, stitch, laser (cutting or illumination),
  }
  port def '~Actuation' :> AADLpp::'~FeatureGroup';
  interface def Actuation_ConnectionOut :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a contained part's Actuation to its container's:  out members up, in members
      * down */
    end port source : Actuation;
    end port target : Actuation;
  }

  port def User_Interface :> FeatureGroup {
    port ui_touch : Physical_Types::'~TouchPort';
    port ui_image : Physical_Types::ImagePort;
    port ui_sound : Physical_Types::SoundPort;
  }
  port def '~User_Interface' :> AADLpp::'~FeatureGroup' {
    port ui_touch : Physical_Types::TouchPort;
    port ui_image : Physical_Types::'~ImagePort';
    port ui_sound : Physical_Types::'~SoundPort';
  }
  interface def User_Interface_ConnectionOut :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a contained part's User_Interface to its container's:  out members up, in
      * members down */
    end port source : User_Interface;
    end port target : User_Interface;
    interface ui_touch : DataConnectionIn connect target.ui_touch to source.ui_touch;
    interface ui_image : DataConnectionOut connect source.ui_image to target.ui_image;
    interface ui_sound : DataConnectionOut connect source.ui_sound to target.ui_sound;
  }

  //feature groups to define interfaces
  //these will be refined to contain the actual signals of the device
  port def Alarm_Indication :> FeatureGroup {
    //alarm and warning indications from the safety subsystem that need to be communicated to the
    //clinician
    port alarm : BLESS_Types::UntypedEventPort;
    port warning : BLESS_Types::UntypedEventPort;
    port info : BLESS_Types::UntypedEventPort;
  }
  port def '~Alarm_Indication' :> AADLpp::'~FeatureGroup' {
    port alarm : BLESS_Types::'~UntypedEventPort';
    port warning : BLESS_Types::'~UntypedEventPort';
    port info : BLESS_Types::'~UntypedEventPort';
  }
  interface def Alarm_Indication_Connection :> FeatureGroupConnection {
    doc /* connects an Alarm_Indication to a '~Alarm_Indication', each member by its own connection
      * in its own direction */
    end port source : Alarm_Indication;
    end port target : '~Alarm_Indication';
    interface alarm : EventDataConnection connect source.alarm to target.alarm;
    interface warning : EventDataConnection connect source.warning to target.warning;
    interface info : EventDataConnection connect source.info to target.info;
  }
  interface def Alarm_Indication_ConnectionOut :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a contained part's Alarm_Indication to its container's:  out members up, in
      * members down */
    end port source : Alarm_Indication;
    end port target : Alarm_Indication;
    interface alarm : EventDataConnectionOut connect source.alarm to target.alarm;
    interface warning : EventDataConnectionOut connect source.warning to target.warning;
    interface info : EventDataConnectionOut connect source.info to target.info;
  }
  interface def Alarm_Indication_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Alarm_Indication to a contained part's:  in members down, out
      * members up */
    end port source : Alarm_Indication;
    end port target : Alarm_Indication;
    interface alarm : EventDataConnectionOut connect target.alarm to source.alarm;
    interface warning : EventDataConnectionOut connect target.warning to source.warning;
    interface info : EventDataConnectionOut connect target.info to source.info;
  }
  interface def '~Alarm_Indication_ConnectionIn' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Alarm_Indication' to a contained part's:  in members down, out
      * members up */
    end port source : '~Alarm_Indication';
    end port target : '~Alarm_Indication';
    interface alarm : EventDataConnectionIn connect source.alarm to target.alarm;
    interface warning : EventDataConnectionIn connect source.warning to target.warning;
    interface info : EventDataConnectionIn connect source.info to target.info;
  }

  // brl 5/16/2020 split Maintnenace fg into in and out parts
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Maintenance :> FeatureGroup {
    //communicate with maintenance processor of non-functional information
    //like fault log, event log, drug library, security provisioning
    port get_event_log : EventPort { doc /* ask Event_Logger for event records */ }
    port get_security_log : EventPort { doc /* ask Security_Logger for security records */ }
    port load_drug_library : BLESS_Types::UntypedEventPort {
      @Assert{k=AssertKind::value; f="<< load_drug_libraryValue : := "+
        "I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";
        doc /* Not in BLESS (communication has no BLESS annex):  the drug library loaded from the
          * maintenance controller is DRUG_LIBRARY, what the iPCA's Drug_Library_Thread's
          * load_drug_library assumes (2026-12-08) */}
    }
    port security_provisioning_response : FeatureGroup;
    port the_event_log : BLESS_Types::'~UntypedPort' { doc /* logged operation events */ }
    port the_security_log : BLESS_Types::'~UntypedPort' { doc /* logged security events */ }
    port security_provisioning_command : FeatureGroup;
  }
  port def '~Maintenance' :> AADLpp::'~FeatureGroup' {
    port get_event_log : '~EventPort' { doc /* ask Event_Logger for event records */ }
    port get_security_log : '~EventPort' { doc /* ask Security_Logger for security records */ }
    port load_drug_library : BLESS_Types::'~UntypedEventPort' {
      @Assert{k=AssertKind::value; f="<< load_drug_libraryValue : := "+
        "I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";
        doc /* Not in BLESS (communication has no BLESS annex):  the drug library loaded from the
          * maintenance controller is DRUG_LIBRARY, what the iPCA's Drug_Library_Thread's
          * load_drug_library assumes (2026-12-08) */}
    }
    port security_provisioning_response : AADLpp::'~FeatureGroup';
    port the_event_log : BLESS_Types::UntypedPort { doc /* logged operation events */ }
    port the_security_log : BLESS_Types::UntypedPort { doc /* logged security events */ }
    port security_provisioning_command : AADLpp::'~FeatureGroup';
  }
  interface def Maintenance_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Maintenance to a contained part's:  in members down, out members
      * up */
    end port source : Maintenance;
    end port target : Maintenance;
    interface get_event_log : EventConnectionOut
      connect target.get_event_log to source.get_event_log;
    interface get_security_log : EventConnectionOut
      connect target.get_security_log to source.get_security_log;
    interface load_drug_library : EventDataConnectionOut
      connect target.load_drug_library to source.load_drug_library;
    interface security_provisioning_response : FeatureConnection
      connect source.security_provisioning_response to target.security_provisioning_response;
    interface the_event_log : DataConnectionIn connect source.the_event_log to target.the_event_log;
    interface the_security_log : DataConnectionIn
      connect source.the_security_log to target.the_security_log;
    interface security_provisioning_command : FeatureConnection
      connect source.security_provisioning_command to target.security_provisioning_command;
  }
  interface def '~Maintenance_Connection' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* connects a '~Maintenance' to a Maintenance, each member by its own connection in its own
      * direction */
    end port source : '~Maintenance';
    end port target : Maintenance;
    interface get_event_log : EventConnection connect target.get_event_log to source.get_event_log;
    interface get_security_log : EventConnection
      connect target.get_security_log to source.get_security_log;
    interface load_drug_library : EventDataConnection
      connect target.load_drug_library to source.load_drug_library;
    interface security_provisioning_response : FeatureGroupConnection
      connect target.security_provisioning_response to source.security_provisioning_response;
    interface the_event_log : DataConnection connect source.the_event_log to target.the_event_log;
    interface the_security_log : DataConnection
      connect source.the_security_log to target.the_security_log;
    interface security_provisioning_command : FeatureGroupConnection
      connect target.security_provisioning_command to source.security_provisioning_command;
  }

  //communication between operations and graphical user interface
  // brl 5/16/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_GUI :> FeatureGroup;
  port def '~Operation_GUI' :> AADLpp::'~FeatureGroup';
  interface def Operation_GUI_Connection :> FeatureGroupConnection {
    doc /* connects an Operation_GUI to a '~Operation_GUI', each member by its own connection in its
      * own direction */
    end port source : Operation_GUI;
    end port target : '~Operation_GUI';
  }

  //communication between safety and graphical user interface
  // brl 5/16/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Safety_GUI :> FeatureGroup;
  port def '~Safety_GUI' :> AADLpp::'~FeatureGroup';

  //communication between operations and graphical user interface
  // brl 5/16/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_Comm :> FeatureGroup;
  port def '~Operation_Comm' :> AADLpp::'~FeatureGroup';
  interface def Operation_Comm_Connection :> FeatureGroupConnection {
    doc /* connects an Operation_Comm to a '~Operation_Comm', each member by its own connection in
      * its own direction */
    end port source : Operation_Comm;
    end port target : '~Operation_Comm';
  }
  interface def '~Operation_Comm_ConnectionOut' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a contained part's '~Operation_Comm' to its container's:  out members up, in
      * members down */
    end port source : '~Operation_Comm';
    end port target : '~Operation_Comm';
  }
  interface def '~Operation_Comm_ConnectionIn' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Operation_Comm' to a contained part's:  in members down, out
      * members up */
    end port source : '~Operation_Comm';
    end port target : '~Operation_Comm';
  }

  // brl 5/16/2020  NOT USED
  //feature group Safety_Comm
  //  --communication between safety and graphical user interface
  //end Safety_Comm;
  //
  //feature group Network_Protocol
  //  --exchange information with network controller
  //end Network_Protocol;
  //information and control between the safety subsystem and the peripherals that perform medical
  //function
  // brl 5/16/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Safety_Peripherals :> FeatureGroup;
  port def '~Safety_Peripherals' :> AADLpp::'~FeatureGroup';
  interface def Safety_Peripherals_Connection :> FeatureGroupConnection {
    doc /* connects a Safety_Peripherals to a '~Safety_Peripherals', each member by its own
      * connection in its own direction */
    end port source : Safety_Peripherals;
    end port target : '~Safety_Peripherals';
  }
  interface def Safety_Peripherals_ConnectionOut :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a contained part's Safety_Peripherals to its container's:  out members up, in
      * members down */
    end port source : Safety_Peripherals;
    end port target : Safety_Peripherals;
  }
  interface def '~Safety_Peripherals_ConnectionIn' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Safety_Peripherals' to a contained part's:  in members down,
      * out members up */
    end port source : '~Safety_Peripherals';
    end port target : '~Safety_Peripherals';
  }

  //information and control between the operation subsystem and the peripherals that perform medical
  //function
  //  brl 5/17/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_Peripherals :> FeatureGroup;
  port def '~Operation_Peripherals' :> AADLpp::'~FeatureGroup';
  interface def Operation_Peripherals_Connection :> FeatureGroupConnection {
    doc /* connects an Operation_Peripherals to a '~Operation_Peripherals', each member by its own
      * connection in its own direction */
    end port source : Operation_Peripherals;
    end port target : '~Operation_Peripherals';
  }
  interface def '~Operation_Peripherals_ConnectionIn' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Operation_Peripherals' to a contained part's:  in members
      * down, out members up */
    end port source : '~Operation_Peripherals';
    end port target : '~Operation_Peripherals';
  }

  //signals between the operation and safety subsystems
  //  brl 5/17/2020
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Operation_Safety :> FeatureGroup;
  port def '~Operation_Safety' :> AADLpp::'~FeatureGroup';
  interface def Operation_Safety_Connection :> FeatureGroupConnection {
    doc /* connects an Operation_Safety to a '~Operation_Safety', each member by its own connection
      * in its own direction */
    end port source : Operation_Safety;
    end port target : '~Operation_Safety';
  }
  interface def '~Operation_Safety_ConnectionOut' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a contained part's '~Operation_Safety' to its container's:  out members up, in
      * members down */
    end port source : '~Operation_Safety';
    end port target : '~Operation_Safety';
  }
  interface def '~Operation_Safety_ConnectionIn' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Operation_Safety' to a contained part's:  in members down, out
      * members up */
    end port source : '~Operation_Safety';
    end port target : '~Operation_Safety';
  }

  //signals from the power subsystem to the safety subsystem; defective battery, voltage out of
  //range, etc
  port def Power_to_Safety :> FeatureGroup {
  }
  port def '~Power_to_Safety' :> AADLpp::'~FeatureGroup';
  interface def Power_to_Safety_Connection :> FeatureGroupConnection {
    doc /* connects a Power_to_Safety to a '~Power_to_Safety', each member by its own connection in
      * its own direction */
    end port source : Power_to_Safety;
    end port target : '~Power_to_Safety';
  }
  interface def '~Power_to_Safety_ConnectionOut' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a contained part's '~Power_to_Safety' to its container's:  out members up, in
      * members down */
    end port source : '~Power_to_Safety';
    end port target : '~Power_to_Safety';
  }
  interface def '~Power_to_Safety_ConnectionIn' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's '~Power_to_Safety' to a contained part's:  in members down, out
      * members up */
    end port source : '~Power_to_Safety';
    end port target : '~Power_to_Safety';
  }

  //signals from the power subsystem to the operation subsystem; using battery power, low battery
  //warning, etc.
  port def Power_to_Operation :> FeatureGroup {
  }
  port def '~Power_to_Operation' :> AADLpp::'~FeatureGroup';
  interface def Power_to_Operation_Connection :> FeatureGroupConnection {
    doc /* connects a Power_to_Operation to a '~Power_to_Operation', each member by its own
      * connection in its own direction */
    end port source : Power_to_Operation;
    end port target : '~Power_to_Operation';
  }

  //control signals for the crytoprocessor
  // SFS (2026-12-16):  merged again, as before brl 5/16-17/2020 split it (for an analysis tool that
  // could not handle a feature group with members in both directions)
  port def Crypto_Control :> FeatureGroup;
  port def '~Crypto_Control' :> AADLpp::'~FeatureGroup';
  interface def Crypto_Control_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Crypto_Control to a contained part's:  in members down, out
      * members up */
    end port source : Crypto_Control;
    end port target : Crypto_Control;
  }
  interface def '~Crypto_Control_Connection' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* connects a '~Crypto_Control' to a Crypto_Control, each member by its own connection in
      * its own direction */
    end port source : '~Crypto_Control';
    end port target : Crypto_Control;
  }

  port def Driver_Control :> FeatureGroup {
    //interface between CPAL mediator and individual device drivers
  }
  port def '~Driver_Control' :> AADLpp::'~FeatureGroup';

  //interfaces to firewall service
  port def Syslog_Interface :> UDP_Socket {
  }
  port def '~Syslog_Interface' :> '~UDP_Socket';
  interface def Syslog_Interface_ConnectionIn :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's Syslog_Interface to a contained part's:  in members down, out
      * members up */
    end port source : Syslog_Interface;
    end port target : Syslog_Interface;
  }
  interface def '~Syslog_Interface_Connection' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* connects a '~Syslog_Interface' to a Syslog_Interface, each member by its own connection
      * in its own direction */
    end port source : '~Syslog_Interface';
    end port target : Syslog_Interface;
  }

  port def Time_Synch_Interface :> UDP_Socket {
  }
  port def '~Time_Synch_Interface' :> '~UDP_Socket';
  interface def Time_Synch_Interface_ConnectionIn :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's Time_Synch_Interface to a contained part's:  in members down,
      * out members up */
    end port source : Time_Synch_Interface;
    end port target : Time_Synch_Interface;
  }
  interface def '~Time_Synch_Interface_Connection' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* connects a '~Time_Synch_Interface' to a Time_Synch_Interface, each member by its own
      * connection in its own direction */
    end port source : '~Time_Synch_Interface';
    end port target : Time_Synch_Interface;
  }

  port def DNS_Proxy_Interface :> UDP_Socket {
  }
  port def '~DNS_Proxy_Interface' :> '~UDP_Socket';
  interface def DNS_Proxy_Interface_ConnectionIn :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's DNS_Proxy_Interface to a contained part's:  in members down, out
      * members up */
    end port source : DNS_Proxy_Interface;
    end port target : DNS_Proxy_Interface;
  }
  interface def '~DNS_Proxy_Interface_Connection' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* connects a '~DNS_Proxy_Interface' to a DNS_Proxy_Interface, each member by its own
      * connection in its own direction */
    end port source : '~DNS_Proxy_Interface';
    end port target : DNS_Proxy_Interface;
  }

  port def Network_Proxy_Interface :> FeatureGroup {
  }
  port def '~Network_Proxy_Interface' :> AADLpp::'~FeatureGroup';
  interface def Network_Proxy_Interface_ConnectionIn :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's Network_Proxy_Interface to a contained part's:  in members down,
      * out members up */
    end port source : Network_Proxy_Interface;
    end port target : Network_Proxy_Interface;
  }
  interface def '~Network_Proxy_Interface_Connection' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* connects a '~Network_Proxy_Interface' to a Network_Proxy_Interface, each member by its
      * own connection in its own direction */
    end port source : '~Network_Proxy_Interface';
    end port target : Network_Proxy_Interface;
  }

  port def TCP_Socket :> FeatureGroup {
  }
  port def '~TCP_Socket' :> AADLpp::'~FeatureGroup';
  interface def TCP_Socket_Connection :> FeatureGroupConnection {
    doc /* connects a TCP_Socket to a '~TCP_Socket', each member by its own connection in its own
      * direction */
    end port source : TCP_Socket;
    end port target : '~TCP_Socket';
  }

  port def UDP_Socket :> FeatureGroup {
  }
  port def '~UDP_Socket' :> AADLpp::'~FeatureGroup';
  interface def UDP_Socket_Connection :> FeatureGroupConnection {
    doc /* connects an UDP_Socket to a '~UDP_Socket', each member by its own connection in its own
      * direction */
    end port source : UDP_Socket;
    end port target : '~UDP_Socket';
  }

  port def NIC_Interface :> FeatureGroup {
  }
  port def '~NIC_Interface' :> AADLpp::'~FeatureGroup';
  interface def NIC_Interface_Connection :> FeatureGroupConnection {
    doc /* connects a NIC_Interface to a '~NIC_Interface', each member by its own connection in its
      * own direction */
    end port source : NIC_Interface;
    end port target : '~NIC_Interface';
  }
  interface def '~NIC_Interface_Connection' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* connects a '~NIC_Interface' to a NIC_Interface, each member by its own connection in its
      * own direction */
    end port source : '~NIC_Interface';
    end port target : NIC_Interface;
  }
  interface def '~NIC_Interface_ConnectionIn' :> FeatureConnection, AADL::FeatureGroupConnection {
    doc /* delegates a container's '~NIC_Interface' to a contained part's:  in members down, out
      * members up */
    end port source : '~NIC_Interface';
    end port target : '~NIC_Interface';
  }

  port def Security_Interface :> FeatureGroup {
    //incoming data
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port algorithm : Security::'~AlgorithmsPort';
    port tag : BLESS_Types::'~StringPort' { doc /* authentication tag */ }
    port source_text : BLESS_Types::'~StringPort';
    port nonce_in : BLESS_Types::'~StringPort';
    //commands
    port sign_message : '~EventPort' { doc /* asymmetric authentication tag generation */ }
    port mac_message : '~EventPort' { doc /* symmetric authentication tag generation */ }
    port verify_signature : '~EventPort' { doc /* check asymmetric authentication */ }
    port verify_mac : '~EventPort' { doc /* check symmetric authentication */ }
    port generate_key : '~EventPort';
    port generate_random_number : '~EventPort';
    port encrypt : '~EventPort';
    port decrypt : '~EventPort';
    //results
    port result_text : BLESS_Types::StringEventPort;
    port nonce_out : BLESS_Types::StringPort;
    port okay : BLESS_Types::BooleanEventPort { doc /* verified, yes */ }
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
  }
  port def '~Security_Interface' :> AADLpp::'~FeatureGroup' {
    port key_label : BLESS_Types::StringPort { doc /* just the name of the key to be used */ }
    port algorithm : Security::AlgorithmsPort;
    port tag : BLESS_Types::StringPort { doc /* authentication tag */ }
    port source_text : BLESS_Types::StringPort;
    port nonce_in : BLESS_Types::StringPort;
    port sign_message : EventPort { doc /* asymmetric authentication tag generation */ }
    port mac_message : EventPort { doc /* symmetric authentication tag generation */ }
    port verify_signature : EventPort { doc /* check asymmetric authentication */ }
    port verify_mac : EventPort { doc /* check symmetric authentication */ }
    port generate_key : EventPort;
    port generate_random_number : EventPort;
    port encrypt : EventPort;
    port decrypt : EventPort;
    port result_text : BLESS_Types::'~StringEventPort';
    port nonce_out : BLESS_Types::'~StringPort';
    port okay : BLESS_Types::'~BooleanEventPort' { doc /* verified, yes */ }
    port operation_failed : '~EventPort' {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : '~EventPort' {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
  }
  interface def '~Security_Interface_Connection' :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* connects a '~Security_Interface' to a Security_Interface, each member by its own
      * connection in its own direction */
    end port source : '~Security_Interface';
    end port target : Security_Interface;
    interface key_label : DataConnection connect source.key_label to target.key_label;
    interface algorithm : DataConnection connect source.algorithm to target.algorithm;
    interface tag : DataConnection connect source.tag to target.tag;
    interface source_text : DataConnection connect source.source_text to target.source_text;
    interface nonce_in : DataConnection connect source.nonce_in to target.nonce_in;
    interface sign_message : EventConnection connect source.sign_message to target.sign_message;
    interface mac_message : EventConnection connect source.mac_message to target.mac_message;
    interface verify_signature : EventConnection
      connect source.verify_signature to target.verify_signature;
    interface verify_mac : EventConnection connect source.verify_mac to target.verify_mac;
    interface generate_key : EventConnection connect source.generate_key to target.generate_key;
    interface generate_random_number : EventConnection
      connect source.generate_random_number to target.generate_random_number;
    interface encrypt : EventConnection connect source.encrypt to target.encrypt;
    interface decrypt : EventConnection connect source.decrypt to target.decrypt;
    interface result_text : EventDataConnection connect target.result_text to source.result_text;
    interface nonce_out : DataConnection connect target.nonce_out to source.nonce_out;
    interface okay : EventDataConnection connect target.okay to source.okay;
    interface operation_failed : EventConnection
      connect target.operation_failed to source.operation_failed;
    interface bad_format : EventConnection connect target.bad_format to source.bad_format;
  }

  port def External_Connections :> FeatureGroup {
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
    port hdmi_bus : ProvidesBusAccess {
      out ref :>> type : Buses::HDMI;
      doc /* external monitor */
    }
    port vga_bus : ProvidesBusAccess {
      out ref :>> type : Buses::VGA;
      doc /* classic monitor interface */
    }
  }
  port def '~External_Connections' :> AADLpp::'~FeatureGroup' {
    port serial_bus : RequiresBusAccess {
      in ref :>> type : Buses::Serial_Bus;
      doc /* 1553 serial bus to text terminal through UART */
    }
    port usb_bus : RequiresBusAccess {
      in ref :>> type : Buses::USB;
      doc /* to USB connector */
    }
    port lvds_bus : RequiresBusAccess {
      in ref :>> type : Buses::LVDS;
      doc /* Low Voltage Differential Signaling (LVDS) */
    }
    port hdmi_bus : RequiresBusAccess {
      in ref :>> type : Buses::HDMI;
      doc /* external monitor */
    }
    port vga_bus : RequiresBusAccess {
      in ref :>> type : Buses::VGA;
      doc /* classic monitor interface */
    }
  }
  interface def External_Connections_ConnectionIn :> FeatureConnection,
      AADL::FeatureGroupConnection {
    doc /* delegates a container's External_Connections to a contained part's:  in members down,
      * out members up */
    end port source : External_Connections;
    end port target : External_Connections;
    interface serial_bus : FeatureConnection connect source.serial_bus to target.serial_bus;
    interface usb_bus : FeatureConnection connect source.usb_bus to target.usb_bus;
    interface lvds_bus : FeatureConnection connect source.lvds_bus to target.lvds_bus;
    interface hdmi_bus : FeatureConnection connect source.hdmi_bus to target.hdmi_bus;
    interface vga_bus : FeatureConnection connect source.vga_bus to target.vga_bus;
  }

  port def Control_Panel_Interface :> FeatureGroup {
  }
  port def '~Control_Panel_Interface' :> AADLpp::'~FeatureGroup';
}
