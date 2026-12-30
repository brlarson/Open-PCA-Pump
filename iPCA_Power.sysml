//iPCA_Power.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Power.aadl
package iPCA_Power {
  doc
  /*
   * iPCA_Power.aadl
   * Power Subsystem is section 9.2
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;
  //flag renames data Base_Types::Boolean;

  #blackbox part def Power :> Functional::Power {
    //power bus
    port p_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::Power_Bus; }
    port to_safety : iPCA_Feature_Groups::Power_to_Safety_iPCA :>> to_safety;
    port to_operation : iPCA_Feature_Groups::Power_to_Operation_iPCA :>> to_operation;
    //    low_battery_warning: out event port
    //         {BLESS::Assertion=>"<<BATTERY_VOLTAGE < #iPCA_Properties::Low_Battery_Voltage>>";};
    //      --5.1(5) The PCA pump shall detect battery failure.
    //      --5.1(6) If the battery fails, the pump shall issue a defective-battery alarm.
    //    defective_btty: out event port
    //         {BLESS::Assertion=>"<<BATTERY_VOLTAGE <
    //#iPCA_Properties::Defective_Battery_Voltage>>";};
    //    voltage_oor: out event port;   --power supply voltage is out of range
    //      --5.1(2) The user interface must show that the PCA pump is working on battery backup,
    //      --and an estimate of the number of minutes of battery-powered infusion remain.
    //    Using_Battery_Power: out data port Base_Types::Boolean
    //      {BLESS::Assertion=>"<<BATTERY_CURRENT>0>>";};
    //      --remaining battery time estimated by assuming linear voltage decline with stored energy
    //    Remaining_Battery_Time: out data port BLESS_Types::Time
    //      {BLESS::Assertion=>"<<:=REMAINING_BATTERY_TIME>>";};
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'Power.i' :> Power, Functional::'Power.i' {
    part pwr : 'Power_Control.i';  // battery control
    part btty : 'Battery.i';  // the physical battery
    part vcc : 'Power_Supply.i';
    //internal bus
    connection power_to_p_bus connect pwr.p_bus to p_bus {
      doc /* unidirectional */
      //AADL:  bus access pwr.p_bus -> p_bus
    }
    //warnings
    interface dba : EventConnectionOut connect pwr.Defective_Battery to to_safety.defective_btty {
      //AADL:  port pwr.Defective_Battery -> to_safety.defective_btty
    }
    interface lbw_as : EventConnectionOut
        connect pwr.low_battery_warning to to_safety.low_battery_warning {
      //AADL:  port pwr.low_battery_warning -> to_safety.low_battery_warning
    }
    interface lbw_o : EventConnectionOut
        connect pwr.low_battery_warning to to_operation.low_battery_warning {
      //AADL:  port pwr.low_battery_warning -> to_operation.low_battery_warning
    }
    interface rbt : DataConnectionOut
        connect pwr.Remaining_Battery_Time to to_operation.Remaining_Battery_Time {
      //AADL:  port pwr.Remaining_Battery_Time -> to_operation.Remaining_Battery_Time
    }
    interface ubp : DataConnectionOut
        connect pwr.Using_Battery_Power to to_operation.Using_Battery_Power {
      //AADL:  port pwr.Using_Battery_Power -> to_operation.Using_Battery_Power
    }
    interface vor : EventConnectionOut connect pwr.voltage_oor to to_safety.voltage_oor {
      //AADL:  port pwr.voltage_oor -> to_safety.voltage_oor
    }
    //added 2026-12-29
    interface psf : EventConnectionOut connect pwr.supply_failure to to_safety.supply_failure;
    interface bbu : EventConnectionOut connect pwr.battery_backup to to_safety.battery_backup;
    interface npw : EventConnectionOut connect pwr.no_power to to_safety.no_power;
    //measure battery
    interface bv : DataConnection connect btty.Battery_Voltage to pwr.Battery_Voltage;
    interface bc : DataConnection connect btty.Battery_Current to pwr.Battery_Current;
    //measure power supply
    interface psv : DataConnection connect vcc.power_voltage to pwr.Power_Voltage;
    //annex EMV2 (error model, 15 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_to_operation_Remaining_Battery_Time : Forward {
      in :>> port_item = to_operation.Remaining_Battery_Time.itm;
    }
    action forward_to_operation_Using_Battery_Power : Forward {
      in :>> port_item = to_operation.Using_Battery_Power.itm;
    }
    action forward_to_operation_low_battery_warning : Forward {
      in :>> port_item = to_operation.low_battery_warning.itm;
    }
    action forward_to_safety_defective_btty : Forward {
      in :>> port_item = to_safety.defective_btty.itm;
    }
    action forward_to_safety_low_battery_warning : Forward {
      in :>> port_item = to_safety.low_battery_warning.itm;
    }
    action forward_to_safety_voltage_oor : Forward { in :>> port_item = to_safety.voltage_oor.itm; }
    action forward_to_safety_supply_failure : Forward {
      in :>> port_item = to_safety.supply_failure.itm;
    }
    action forward_to_safety_battery_backup : Forward {
      in :>> port_item = to_safety.battery_backup.itm;
    }
    action forward_to_safety_no_power : Forward { in :>> port_item = to_safety.no_power.itm; }
  }

  //this represents the physical battery, it has voltage and current outputs that really are
  //measured by
  //Power_Control, but they need to be modeled as coming from somewhere
  //R6.3.0(1) battery backup
  //Battery is subsection 9.2.1
  #blackbox part def Battery :> Device {
    port Battery_Voltage : Physical_Types::VoltagePort {
      @Assert{k=AssertKind::value; f="<< Battery_VoltageValue : := "+
        "realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) >>";}
    }
    //actual battery voltage, measured by Power_Control
    port Battery_Current : Physical_Types::CurrentPort {
      @Assert{k=AssertKind::value; f="<< Battery_CurrentValue : := "+
        "realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) >>";}
    }
    //actual battery current, measured by Power_Control
  }

  #whitebox part def 'Battery.i' :> Battery {
    //annex EMV2 (error model, 16 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
  }

  //Power_Control represents the battery control logic
  //remaining battery time estimated by assuming linear voltage delcine with stored energy
  //this is, of course, wrong; Li-ion batteries hold flat output voltage until near end-of-life
  //but the point here is not to create sophisticated battery algorithms, but use them in safety
  //decisions
  // section 9.2.2
  //R5.4.1(3) power and battery failure
  //R6.3.0(2) remaining battery minutes
  //R6.3.0(3) remaining battery accuracy
  //R6.3.0(4) low-battery warning
  //R6.3.0(5) battery failure alarm
  //R6.3.0(6): voltage out-of-range warning
  #blackbox part def Power_Control :> Device {
    //the battery control is expected to measure battery voltage and current
    //these are modeled as if the values come from the physical battery
    port Battery_Voltage : Physical_Types::'~VoltagePort' {
      @Assert{k=AssertKind::value; f="<< Battery_VoltageValue : := "+
        "realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) >>";}
    }
    //actual battery voltage,
    port Battery_Current : Physical_Types::'~CurrentPort' {
      @Assert{k=AssertKind::value; f="<< Battery_CurrentValue : := "+
        "realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) >>";}
    }
    //actual battery current
    //R6.3.0(2)  If the estimated battery life remaining is less than DELTAlba = 3 minutes, the pump
    //shall issue a low-battery warning.
    port low_battery_warning : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< LOW_BATTERY() >>";}
    }
    //R6.3.0(5) battery failure alarm: The PCA pump shall detect battery failure and issue a battery
    //failure alarm.
    port Defective_Battery : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< BTTY_FAIL() >>";}
    }
    //R6.3.0(6) voltage out-of-range warning
    port voltage_oor : EventPort {
      doc /* power supply voltage is out of range */
      @Assert{k=AssertKind::guaranty; f="<< VOLTAGE_OOR() >>";}
    }
    port supply_failure : EventPort {
      doc /* the power supply failed (RA(5), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< PS_FAIL() >>";}
    }
    port battery_backup : EventPort {
      doc /* the battery supplies the pump (RA(6), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< BTTY_BACKUP() >>";}
    }
    port no_power : EventPort {
      doc /* the battery is defective and the power supply out of range:  nothing can operate the
        * pump (R5.4.1(3), 2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< BTTY_FAIL() and VOLTAGE_OOR() >>";}
    }
    port Power_Voltage : Physical_Types::'~VoltagePort' {
      doc /* measure power supply voltage */
      @Assert{k=AssertKind::value; f="<< Power_VoltageValue : := "+
        "realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >>";}
    }
    //R6.3.0(2) remaining battery minutes The user interface must show that the PCA pump is working
    //on battery backup,
    //and an estimate of the number of minutes of battery-powered infusion remain.
    port Using_Battery_Power : BLESS_Types::BooleanPort {
      @Assert{k=AssertKind::guaranty; f="<< (I[[Using_Battery_Power::itm::value,now]] = true "+
        "implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and "+
        "(realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies "+
        "I[[Using_Battery_Power::itm::value,now]] = true) >>";
        doc /* BLESS <<BATTERY_CURRENT>0>> on a Boolean data port:  its value is that, true iff
          * the battery current is positive (not that it is, at every instant) */}
    }
    //remaining battery time is a complex, implementation-dependent calculation
    port Remaining_Battery_Time : BLESS_Types::DurationPort {
      @Assert{k=AssertKind::value; f="<< Remaining_Battery_TimeValue : := "+
        "realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>";}
    }
    //power bus
    port p_bus : RequiresBusAccess { in ref :>> type : iPCA_Buses::Power_Bus; }
    attribute :>> Period = iPCA_Properties::Battery_Measurement_Period;
    attribute period_s : Domain::DurationInSeconds = iPCA_Properties::Battery_Measurement_Period_s { doc /* Period, in
        * seconds */ }

    @Assert{n="AXIOM_RBT"; f="<< AXIOM_RBT : : I[[Power_Control::remaining_btty_time,now]] = "+
      "I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]] >>";}
    @Assert{k=AssertKind::'assume'; f="<< AXIOM_RBT() >>";
      doc /* BLESS's axiom:  the ghost remaining battery time is remaining_btty_time's */}

    // BLESS variables
    attribute remaining_btty_time : DurationInSeconds {
      doc /* seconds;  stand-in for implementation dependent calculation */ }
  }

  #whitebox part def 'Power_Control.i' :> Power_Control {
    //annex EMV2 (error model, 7 lines) omitted:  AADL++ has no error model annex
    //end of EMV2
    state Power_Control_States : StateMachine {
      doc
      /*
       * Changes from Power_Control.i's BLESS annex:  the state machine is in the implementation,
       * where the AADL has the annex (2026-12-18), its variables the device type's attributes;
       * "on dispatch" of the periodic device is Elapsed(transitionLinkSource, period_s);  BLESS's
       * concurrent (&) ifs are sequential, each "c ~> out! [] not c ~> skip" an if without else;
       * a voltage is in V, as iPCA_Properties' are, a current in uA;  initial state start is
       * powerOn, done is done_ (never used).
       *
       * Added (2026-12-29):  supply_failure (RA(5)), battery_backup (RA(6)) and no_power
       * (R5.4.1(3)).  A defective battery is not reported as low as well:  the low battery alarm's
       * KVO rate would slow a pump that the mains can go on operating (R5.4.1(3)).
       */
      state powerOn : InitialState;  /* BLESS start */
      state run : CompleteState;
      state done_ : FinalState;  /* never used */

      entry; then powerOn;

      transition bbc0 : Transition
        first powerOn
        then run;

      transition bbc1 : DispatchTransition  // determine all warnings
        first run
        if Elapsed(transitionLinkSource, period_s)  // BLESS:  on dispatch
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then fork warnings;
            then defective;
            then low;
            then out_of_range;
            then failed;
            then neither;
            then backup;
            then on_battery;
            then remaining;
          action defective {
            first start;
            then if Battery_Voltage.itm.value < iPCA_Properties::Defective_Battery_Voltage {
              send new AadlEvent() via Defective_Battery;
            }
            then done;
          }
          action low {
            first start;
            then if Battery_Voltage.itm.value < iPCA_Properties::Low_Battery_Voltage and
                Battery_Voltage.itm.value >= iPCA_Properties::Defective_Battery_Voltage {
              send new AadlEvent() via low_battery_warning;
            }
            then done;
          }
          action out_of_range {
            first start;
            then if Power_Voltage.itm.value < iPCA_Properties::Minimum_Power_Voltage or
                Power_Voltage.itm.value > iPCA_Properties::Maximum_Power_Voltage {
              send new AadlEvent() via voltage_oor;
            }
            then done;
          }
          action failed {
            first start;
            then if Power_Voltage.itm.value < iPCA_Properties::Power_Failure_Voltage {
              send new AadlEvent() via supply_failure;
            }
            then done;
          }
          action neither {
            first start;
            then if Battery_Voltage.itm.value < iPCA_Properties::Defective_Battery_Voltage and
                (Power_Voltage.itm.value < iPCA_Properties::Minimum_Power_Voltage or
                Power_Voltage.itm.value > iPCA_Properties::Maximum_Power_Voltage) {
              send new AadlEvent() via no_power;
            }
            then done;
          }
          action backup {
            first start;
            then if Battery_Current.itm.value > 0.0 [SI::A] {
              send new AadlEvent() via battery_backup;
            }
            then done;
          }
          action on_battery {
            first start;
            then if Battery_Current.itm.value > 0.0 [SI::A] {
              assign Using_Battery_Power.itm.value := true;
            } else {
              assign Using_Battery_Power.itm.value := false;
            }
            then send Using_Battery_Power.itm via Using_Battery_Power {
              @Assert{k=AssertKind::pre; f="<< (I[[Using_Battery_Power::itm::value,now]] = true "+
                "implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0) and "+
                "(realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies "+
                "I[[Using_Battery_Power::itm::value,now]] = true) >>";} }
            then done;
          }
          action remaining {  // fudge calculation of remaining battery time
            @Assert{k=AssertKind::pre; f="<< AXIOM_RBT() >>";}
            first start;
            then assign Remaining_Battery_Time.itm.value := remaining_btty_time {
              @Assert{k=AssertKind::post; f="<< realOf(I[[Remaining_Battery_Time::itm::value,now]]) = "+
                "realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>";} }
            then send Remaining_Battery_Time.itm via Remaining_Battery_Time;
            then done;
          }
          first defective then joined;
          first low then joined;
          first out_of_range then joined;
          first failed then joined;
          first neither then joined;
          first backup then joined;
          first on_battery then joined;
          first remaining then joined;
          join joined;
          then done;
        }
        then run;
    }
  }

  #blackbox part def Power_Supply :> Device {
    port power_voltage : Physical_Types::VoltagePort {
      doc /* monitor power supply voltage */
      @Assert{k=AssertKind::value; f="<< power_voltageValue : := "+
        "realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >>";}
    }
  }

  #whitebox part def 'Power_Supply.i' :> Power_Supply;
}
