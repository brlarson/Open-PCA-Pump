//Physical_Types.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/physical/aadl/packages/Physical_Types.aadl
//and propertysets/Physical_Properties.aadl

package Physical_Types {
  doc
  /*
   * Physical quantities, and the AADL++ items and ports that carry them.
   *
   * Changes from Physical_Types.aadl:
   *   - a BLESS quantity ("quantity mlph", "quantity ml", ...) is a Real in its unit, with no
   *     unit, as SFS formulas read it (realOf), as PO-SA's Percent is;  the units annex
   *     (mlph, mgpl, ppm, uA) is the unit each type's doc names;
   *   - Physical_Properties' unit types (Voltage_Units, Fluid_Flow_Rate_Units, ...), used by
   *     iPCA_Properties, are those of ISQ (iPCA_Properties' values are ISQ quantities).
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  attribute def Voltage :> Real {
    doc /* electrical potential measurement, V (BLESS quantity V) */ }
  attribute def Current :> Real {
    doc /* electrical current measurement, mA (BLESS quantity mA) */ }
  attribute def FluidFlow :> Real {
    doc /* physical liquid flow, ml per hour (BLESS quantity mlph;  Fluid_Flow) */ }
  attribute def FluidVolume :> Real {
    doc /* physical liquid volume, ml (BLESS quantity ml;  Fluid_Volume) */ }
  attribute def LightWavelength :> Real {
    doc /* nm (BLESS quantity nm;  Light_Wavelength) */ }
  attribute def LightIntensity :> Real {
    doc /* candela (BLESS quantity C;  Light_Intensity) */ }
  attribute def Touch { doc /* clinician pressing buttons or touch screen */ }
  attribute def Image { doc /* user interface visual */ }
  attribute def Sound { doc /* user interface sound */ }
  attribute def Minute :> Integer { doc /* minutes (BLESS time) */ }

  // items and ports

  item def VoltageItem :> AadlData { attribute value : Voltage :>> value; }
  item def VoltageEvent :> AadlEventData { attribute value : Voltage :>> value; }
  port def VoltagePort :> DataPort { out item itm : VoltageItem :>> itm; }
  port def '~VoltagePort' :> VoltagePort::'~VoltagePort', AADLpp::'~DataPort';
  port def VoltageEventPort :> EventDataPort { out item itm : VoltageEvent :>> itm; }
  port def '~VoltageEventPort' :> VoltageEventPort::'~VoltageEventPort',
      AADLpp::'~EventDataPort';

  item def CurrentItem :> AadlData { attribute value : Current :>> value; }
  item def CurrentEvent :> AadlEventData { attribute value : Current :>> value; }
  port def CurrentPort :> DataPort { out item itm : CurrentItem :>> itm; }
  port def '~CurrentPort' :> CurrentPort::'~CurrentPort', AADLpp::'~DataPort';
  port def CurrentEventPort :> EventDataPort { out item itm : CurrentEvent :>> itm; }
  port def '~CurrentEventPort' :> CurrentEventPort::'~CurrentEventPort',
      AADLpp::'~EventDataPort';

  item def FluidFlowItem :> AadlData { attribute value : FluidFlow :>> value; }
  item def FluidFlowEvent :> AadlEventData { attribute value : FluidFlow :>> value; }
  port def FluidFlowPort :> DataPort { out item itm : FluidFlowItem :>> itm; }
  port def '~FluidFlowPort' :> FluidFlowPort::'~FluidFlowPort', AADLpp::'~DataPort';
  port def FluidFlowEventPort :> EventDataPort { out item itm : FluidFlowEvent :>> itm; }
  port def '~FluidFlowEventPort' :> FluidFlowEventPort::'~FluidFlowEventPort',
      AADLpp::'~EventDataPort';

  item def FluidVolumeItem :> AadlData { attribute value : FluidVolume :>> value; }
  item def FluidVolumeEvent :> AadlEventData { attribute value : FluidVolume :>> value; }
  port def FluidVolumePort :> DataPort { out item itm : FluidVolumeItem :>> itm; }
  port def '~FluidVolumePort' :> FluidVolumePort::'~FluidVolumePort', AADLpp::'~DataPort';
  port def FluidVolumeEventPort :> EventDataPort { out item itm : FluidVolumeEvent :>> itm; }
  port def '~FluidVolumeEventPort' :> FluidVolumeEventPort::'~FluidVolumeEventPort',
      AADLpp::'~EventDataPort';

  item def LightWavelengthItem :> AadlData { attribute value : LightWavelength :>> value; }
  port def LightWavelengthPort :> DataPort { out item itm : LightWavelengthItem :>> itm; }
  port def '~LightWavelengthPort' :> LightWavelengthPort::'~LightWavelengthPort',
      AADLpp::'~DataPort';

  item def LightIntensityItem :> AadlData { attribute value : LightIntensity :>> value; }
  port def LightIntensityPort :> DataPort { out item itm : LightIntensityItem :>> itm; }
  port def '~LightIntensityPort' :> LightIntensityPort::'~LightIntensityPort',
      AADLpp::'~DataPort';

  item def TouchItem :> AadlData { attribute value : Touch :>> value; }
  item def TouchEvent :> AadlEventData { attribute value : Touch :>> value; }
  port def TouchPort :> DataPort { out item itm : TouchItem :>> itm; }
  port def '~TouchPort' :> TouchPort::'~TouchPort', AADLpp::'~DataPort';
  port def TouchEventPort :> EventDataPort { out item itm : TouchEvent :>> itm; }
  port def '~TouchEventPort' :> TouchEventPort::'~TouchEventPort', AADLpp::'~EventDataPort';

  item def ImageItem :> AadlData { attribute value : Image :>> value; }
  port def ImagePort :> DataPort { out item itm : ImageItem :>> itm; }
  port def '~ImagePort' :> ImagePort::'~ImagePort', AADLpp::'~DataPort';

  item def SoundItem :> AadlData { attribute value : Sound :>> value; }
  port def SoundPort :> DataPort { out item itm : SoundItem :>> itm; }
  port def '~SoundPort' :> SoundPort::'~SoundPort', AADLpp::'~DataPort';

  item def MinuteItem :> AadlData { attribute value : Minute :>> value; }
  item def MinuteEvent :> AadlEventData { attribute value : Minute :>> value; }
  port def MinutePort :> DataPort { out item itm : MinuteItem :>> itm; }
  port def '~MinutePort' :> MinutePort::'~MinutePort', AADLpp::'~DataPort';
  port def MinuteEventPort :> EventDataPort { out item itm : MinuteEvent :>> itm; }
  port def '~MinuteEventPort' :> MinuteEventPort::'~MinuteEventPort', AADLpp::'~EventDataPort';
}
