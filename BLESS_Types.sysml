//BLESS_Types.sysml
//converted from artifact-open-pca-aadl/bless-props/aadl/packages/BLESS_Types.aadl

package BLESS_Types {
  doc
  /*
   * BLESS's basic types, and the AADL++ items and ports carrying them and AADL's Base_Types
   * (IPI's methodology:  specialize AadlData/AadlEventData for the value, and
   * DataPort/EventDataPort for the item, out; conjugate for in).
   *
   * Changes from BLESS_Types.aadl:
   *   - each data type is an attribute def specializing the ScalarValues type BLESS::Typed names
   *     ("integer", "natural", "real", "string", "boolean");  the Supported_Operators and
   *     Supported_Relations properties are KerML's operators on those types;
   *   - Fixed_Point ("rational") is a Real;  time ("quantity s") is a Real number of seconds, as
   *     SFS formulas read time;
   *   - the models' "flag renames data BLESS_Types::Boolean" (or Base_Types::Boolean) and their
   *     ports of Base_Types::String/Boolean/Integer are these types' ports;
   *   - BLESS's units annex (SI.aadl) has no counterpart:  a physical quantity is an ISQ one
   *     (Physical_Types);  a drug's rate, volume or weight a Real in its unit (iPCA_Types).
   * Untyped data ports (AADL "data port;" with no classifier) carry an Untyped item.
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  attribute def Integer :> ScalarValues::Integer { doc /* BLESS::Typed => "integer" */ }
  attribute def Natural :> ScalarValues::Natural { doc /* BLESS::Typed => "natural" */ }
  attribute def Real :> ScalarValues::Real { doc /* BLESS::Typed => "real" */ }
  attribute def String :> ScalarValues::String { doc /* BLESS::Typed => "string" */ }
  attribute def Fixed_Point :> ScalarValues::Real { doc /* BLESS::Typed => "rational" */ }
  attribute def flag :> ScalarValues::Boolean { doc /* BLESS::Typed => "boolean" */ }

  // items and ports

  item def BooleanItem :> AadlData { attribute value : ScalarValues::Boolean :>> value; }
  item def BooleanEvent :> AadlEventData { attribute value : ScalarValues::Boolean :>> value; }
  port def BooleanPort :> DataPort { out item itm : BooleanItem :>> itm; }
  port def '~BooleanPort' :> BooleanPort::'~BooleanPort', AADLpp::'~DataPort';
  port def BooleanEventPort :> EventDataPort { out item itm : BooleanEvent :>> itm; }
  port def '~BooleanEventPort' :> BooleanEventPort::'~BooleanEventPort',
      AADLpp::'~EventDataPort';

  item def StringItem :> AadlData { attribute value : ScalarValues::String :>> value; }
  item def StringEvent :> AadlEventData { attribute value : ScalarValues::String :>> value; }
  port def StringPort :> DataPort { out item itm : StringItem :>> itm; }
  port def '~StringPort' :> StringPort::'~StringPort', AADLpp::'~DataPort';
  port def StringEventPort :> EventDataPort { out item itm : StringEvent :>> itm; }
  port def '~StringEventPort' :> StringEventPort::'~StringEventPort',
      AADLpp::'~EventDataPort';

  item def IntegerItem :> AadlData { attribute value : ScalarValues::Integer :>> value; }
  item def IntegerEvent :> AadlEventData { attribute value : ScalarValues::Integer :>> value; }
  port def IntegerPort :> DataPort { out item itm : IntegerItem :>> itm; }
  port def '~IntegerPort' :> IntegerPort::'~IntegerPort', AADLpp::'~DataPort';
  port def IntegerEventPort :> EventDataPort { out item itm : IntegerEvent :>> itm; }
  port def '~IntegerEventPort' :> IntegerEventPort::'~IntegerEventPort',
      AADLpp::'~EventDataPort';

  // BLESS::Typed => "time" (quantity s):  Domain::TimeInSeconds, seconds since start-of-operation
  item def TimeItem :> AadlData { attribute value : Domain::TimeInSeconds :>> value; }
  item def TimeEvent :> AadlEventData { attribute value : Domain::TimeInSeconds :>> value; }
  port def TimePort :> DataPort { out item itm : TimeItem :>> itm; }
  port def '~TimePort' :> TimePort::'~TimePort', AADLpp::'~DataPort';
  port def TimeEventPort :> EventDataPort { out item itm : TimeEvent :>> itm; }
  port def '~TimeEventPort' :> TimeEventPort::'~TimeEventPort', AADLpp::'~EventDataPort';

  // a duration in seconds (BLESS time used as how long, not when):  Domain::DurationInSeconds
  item def DurationItem :> AadlData { attribute value : Domain::DurationInSeconds :>> value; }
  item def DurationEvent :> AadlEventData { attribute value : Domain::DurationInSeconds :>> value; }
  port def DurationPort :> DataPort { out item itm : DurationItem :>> itm; }
  port def '~DurationPort' :> DurationPort::'~DurationPort', AADLpp::'~DataPort';
  port def DurationEventPort :> EventDataPort { out item itm : DurationEvent :>> itm; }
  port def '~DurationEventPort' :> DurationEventPort::'~DurationEventPort',
      AADLpp::'~EventDataPort';

  item def UntypedItem :> AadlData { doc /* the data of an AADL data port with no classifier */ }
  item def UntypedEvent :> AadlEventData {
    doc /* the data of an AADL event data port with no classifier */ }
  port def UntypedPort :> DataPort { out item itm : UntypedItem :>> itm; }
  port def '~UntypedPort' :> UntypedPort::'~UntypedPort', AADLpp::'~DataPort';
  port def UntypedEventPort :> EventDataPort { out item itm : UntypedEvent :>> itm; }
  port def '~UntypedEventPort' :> UntypedEventPort::'~UntypedEventPort',
      AADLpp::'~EventDataPort';
}
