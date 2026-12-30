import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PWC_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `PWC_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PWC_0.Power_Control.i

/-! ### Power_Control.i::bbc1

Power_Control.i: <<M(run) and x>> A <<M(run)>> for bbc1: run-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [249] << ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
           and (forall u~Instant in birth(run) ., now are
                  not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)) >>
S [252] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [240] << true >>
```

Reduced in `PWC_1` (its obligations derived from `Power_Control.i::bbc1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PWC_0.Power_Control.i
