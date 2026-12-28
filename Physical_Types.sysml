//Physical_Types.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/physical/aadl/packages/Physical_Types.aadl
//and propertysets/Physical_Properties.aadl

package Physical_Types {
  doc
  /*
   * Physical quantities, and the AADL++ items and ports that carry them.
   *
   * Changes from Physical_Types.aadl:
   *   - a BLESS quantity ("quantity mlph", "quantity ml", ...) is an ISQ quantity (2026-12-28;
   *     before, a Real in that unit).  In SysML a type has no unit, only a literal does,
   *     1.5 [SI::V], so each doc names BLESS's unit only for the record;
   *   - SFS formulas read a quantity by realOf(...), its magnitude in the coherent SI unit:  V, A,
   *     m^3/s, m^3, m, cd, s, whatever unit the literal it came from has (6 [SI::min] is 360);
   *   - Physical_Properties' unit types (Voltage_Units, Fluid_Flow_Rate_Units, ...) are the SI
   *     library's units.
   */
  private import AADLpp::*;

  attribute def Voltage :> ISQElectromagnetism::ElectricPotentialDifferenceValue {
    doc /* electrical potential measurement, ISQ voltage (BLESS quantity V) */ }
  attribute def Current :> ISQBase::ElectricCurrentValue {
    doc /* electrical current measurement (BLESS quantity mA) */ }
  attribute def FluidFlow :> ISQMechanics::VolumeFlowRateValue {
    doc /* physical liquid flow (BLESS quantity mlph;  Fluid_Flow) */ }
  attribute def FluidVolume :> ISQSpaceTime::VolumeValue {
    doc /* physical liquid volume (BLESS quantity ml;  Fluid_Volume) */ }
  attribute def LightWavelength :> ISQBase::LengthValue {
    doc /* ISQ wavelength, a length (BLESS quantity nm;  Light_Wavelength) */ }
  attribute def LightIntensity :> ISQBase::LuminousIntensityValue {
    doc /* ISQ luminous intensity (BLESS quantity C, candela;  Light_Intensity) */ }
  attribute def Touch { doc /* clinician pressing buttons or touch screen */ }
  attribute def Image { doc /* user interface visual */ }
  attribute def Sound { doc /* user interface sound */ }
  attribute def Minute :> ISQBase::DurationValue {
    doc /* a duration (BLESS time), which the pump's users give in minutes */ }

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
