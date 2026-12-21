//Platform.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Platform.aadl
package Platform {
  doc
  /*
   * Platform.aadl
   * Generic Medical Device Platform
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  //generic functional architecture
  //feature groups
  //hardware
  //virtual machines
  //AADL data model
  //bind hw, sw, and vm
  #blackbox part def Generic_System :> System {
    port external_network : RequiresBusAccess {
      in ref :>> type : Buses::'CAT5.i';
      doc /* physical connection to external network */
    }
    port jack : RequiresBusAccess {
      in ref :>> type : Buses::'Maintenance_Bus.i';
      doc /* physical jack to connect to maintenance controller */
    }
    port connectors : FG::External_Connections {
      doc /* physical connections to USB, HDMI, 1553, LVDS */
    }
    //EXTERNAL EFFECT
    port act : FG::Actuation { doc /* what the device does */ }
    //EXTERNAL PHENOMENON
    port sense : FG::Sensing { doc /* physical input to device */ }
    port ui : FG::User_Interface;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'Generic_System.i' :> Generic_System {
    part func : Functional::'Generic_Medical_Function.i';  // functional medical device architecture
    part serv : Services::'Platform_Services.i';  // ISOSCELES services
    part kernel : Separation::VP;  // virtual platform
    part board : Hardware::'PCB.clock';  // the physical board
    //physical network connection
    //	  e : bus access external_network <-> md.ethernet;
    connection eb connect external_network to board.ethernet {
      //AADL:  bus access external_network <-> board.ethernet
    }
    //maintenance interface
    //	  j : bus access jack <-> md.jack;
    connection jb connect jack to board.maintenance_bus {
      //AADL:  bus access jack <-> board.maintenance_bus
    }
    //sense
    interface s : FG::Sensing_ConnectionIn connect sense to func.sense {
      //AADL:  feature group sense -> func.sense
    }
    interface sb : FG::Sensing_ConnectionIn connect sense to board.sense {
      //AADL:  feature group sense -> board.sense
    }
    //act
    interface a : FG::Actuation_ConnectionOut connect func.act to act {
      //AADL:  feature group func.act -> act
    }
    interface ab : FG::Actuation_ConnectionOut connect board.act to act {
      //AADL:  feature group board.act -> act
    }
    interface con : FG::External_Connections_ConnectionIn connect connectors to board.connectors {
      //AADL:  feature group connectors <-> board.connectors
    }
    interface fui : FG::User_Interface_ConnectionOut connect func.ui to ui {
      //AADL:  feature group func.ui <-> ui
    }
    //		net: bus access serv.to_network -> external_network;
    //		j: bus access serv.jack -> jack;
    //		ai: feature serv.alarm_inactivation -> func.alarm_inactivation;
    //		tu: feature group func.to_user -> serv.to_user;
    //-- brl 5/16/20920 this looks goofy
    //		tc: feature group func.from_comm -> serv.to_comm;
    //		fc: feature group serv.from_comm -> func.to_comm;
    //		al: feature group func.alarm -> serv.alarm;
    //		cc: feature group serv.crypto_control <-> func.crypto_control;
    //-- brl 5/16/2020  comented out because I couldn't figure out direction
    //		fm: feature group serv.to_maintenance -> func.to_maintenance;
    //		tm: feature group func.from_maintenance -> serv.from_maintenance;
    //		us: feature serv.ui_sound -> act.ui_sound;
    //		ui: feature serv.ui_image -> act.ui_image;
    //		ut: feature sense.ui_touch -> serv.ui_touch;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_ui_ui_image : Forward { in :>> port_item = ui.ui_image.itm; }
    action forward_ui_ui_sound : Forward { in :>> port_item = ui.ui_sound.itm; }
    action forward_ui_ui_touch : Forward { in :>> port_item = ui.ui_touch.itm; }
  }

  //system implementation Generic_System.xen
  //	subcomponents
  //	  md : system Functional::Generic_Medical_Device.i;  --functional medical device architecture
  //    serv : system Services::ISOSCELES_Services.i; --ISOSCELES services
  //    xen :  system Separation::vp.xen;  --virtual platform
  //	  board : system Hardware::pcb.i;  --the physical board
  //	connections
  //	  --physical network connection
  //--	  e : bus access external_network <-> md.ethernet;
  //	  eb : bus access external_network <-> board.ethernet;
  //	  --maintenance interface
  //--	  j : bus access jack <-> md.jack;
  //	  jb : bus access jack <-> board.maintenance_bus;
  //	  --sense
  //	  s : feature group sense <-> md.sense;
  //	  sb : feature group sense <-> board.sense;
  //	  --act
  //	  a : feature group act <-> md.act;
  //	  ab : feature group act <-> board.act;
  //	properties
  //		Actual_Processor_Binding => (reference (board.p)) applies to xen.dom0;
  //	  Actual_Memory_Binding => (reference (board.m)) applies to xen.dom0;
  //		--bind services to VMs
  //		Actual_Processor_Binding => (reference (xen.cpal_vm)) applies to serv.cpal;
  //--              Actual_Connection_Binding => (reference (xen_bus)) applies to
  //alarm_user_gw_c,safety_status_c,state_status_c,control_c,display_c;
  //	  Classifier_Matching_Rule => subset;
  //end Generic_System.xen;
}
