//iPCA_Types.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Types.aadl

package iPCA_Types {
  doc
  /*
   * Types used by the PCA pump, and the AADL++ items and ports that carry them (IPI's
   * methodology:  specialize AadlData/AadlEventData for the value, and DataPort/EventDataPort
   * for the item, out; conjugate for in).
   *
   * Changes from iPCA_Types.aadl:
   *   - the BLESS Typedef annex's enumerations are enum defs, named as the data components that
   *     use them (alarms is AlarmType, Alarm_Type's BLESS::Typed), CamelCase;  its records are
   *     attribute defs, its arrays ordered sequences bounded by iPCA_Properties' sizes;
   *   - a BLESS quantity (mlph, ml, mg, mgpl, min) is an ISQ quantity (2026-12-28), read by SFS
   *     formulas in SI's units (realOf);  quantity whole is Natural;  time is seconds (Domain::TimeInSeconds);
   *   - the data components with Data_Model properties (Flow_Rate's Integer_16, ...) are the
   *     attribute defs of their BLESS::Typed types;  Data_Model properties are not kept;
   *   - Event_Record's union of Start_Patient_Bolus_Event and Stop_Patient_Bolus_Event is the
   *     record BLESS types it as (a time stamp);
   *   - the data commented out in AADL (Milliliter, Milliliter_Per_Hour, ...) are left out.
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  // the BLESS Typedef annex's enumerations

  enum def AlarmType {
    doc /* alarms (BLESS alarms;  Alarm_Type), but those for RAM, ROM, CPU and thread monitor
      * failures (2026-12-30):  hardware halts the pump for them, with no alarm (R6.4.0(6)) */
    enum Pump_Overheated;
    enum Defective_Battery;
    enum Low_Battery;
    enum POST_Failure;
    enum Air_In_Line;
    enum upstream_occlusion;
    enum downstream_occlusion;
    enum Empty_Reservoir;
    enum basal_overinfusion;
    enum bolus_overinfusion;
    enum square_bolus_overinfusion;
    enum Power_Supply_Failure { doc /* added, as the next two, 2026-12-29:  RA(5) */ }
    enum Alert_Stop_Start { doc /* R5.5.0(18) */ }
    enum Open_Door { doc /* R6.2.0(8) */ }
    enum No_Alarm;
  }
  enum def WarningType {
    doc /* warnings (BLESS warnings;  Warning_Type) */
    enum at_max_drug_per_hour;
    enum Soft_Limit;
    enum Low_Reservoir;
    enum Priming_Failure;
    enum basal_underinfusion;
    enum bolus_underinfusion;
    enum square_bolus_underinfusion;
    enum Input_Needed;
    enum Long_Pause;
    enum drug_not_in_library;
    enum hard_limit_violated;
    enum voltage_oor;
    enum Battery_Backup { doc /* added, as the next, 2026-12-29:  RA(6) */ }
    enum Security_Fault;
    enum No_Warning;
  }
  enum def StatusType {
    doc /* what rate is being pumped (BLESS status;  Status_Type) */
    enum Stopped;
    enum Bolus;
    enum Basal;
    enum KVO;
    enum Square_Bolus;
  }
  enum def Message {
    doc /* messages displayed on the control panel (BLESS message) */
    enum No_Message;
    enum POST_failure;
    enum turn_off;
    enum If_Beep_Press_Stop_Button;
    enum Scan_Badge;
    enum Scan_Wristband;
    enum Scan_Rx;
    enum Clinician_Not_Authenticated;
    enum Patient_Not_Authenticated;
    enum Prescription_Not_Authenticated;
    enum hard_limit_violated;
    enum Soft_Limit_Rejected;
    enum Insert_Vial_Close_Door_and_Attach_Infusion_Set {
      doc /* was Insert_Vial_and_Close_Door (2026-12-31) */ }
    enum Press_start_to_begin_priming;
    enum Press_stop_to_end_priming;
    enum Priming_Failure;
    enum Insert_Needle_Then_Press_Start;
    enum Press_Stop_Again_To_End_Infusion_Press_Start_To_Resume_Infusion;
    enum Attach_Tube;
    enum Sound_Failure;
    enum drug_not_in_library;
    enum Remove_Needle_Then_Press_Stop;
    enum Remove_Vial_Then_Press_Stop;
    enum Replace_Vial_With_Flushing_Liquid_Then_Press_Flush {
      doc /* added, as the next two, 2026-12-29:  UC8.2 */ }
    enum Flushing_Press_Stop_To_End { doc /* UC8.5 */ }
    enum Remove_Flushing_Liquid_Then_Press_Stop { doc /* UC8.6 */ }
    enum Press_Start_To_Begin_Bolus { doc /* added, as the next, 2026-12-29:  UC3.2 */ }
    enum Inactivity_Timeout { doc /* RA(4) */ }
    enum Scan_Badge_Or_Check_Scanner { doc /* added 2026-12-30:  RA(7) */ }
  }
  enum def PcaSound {
    doc /* sounds made by the control panel (BLESS pca_sound;  Sound) */
    enum Silence;
    enum Beep;
  }
  enum def AlarmInactivation {
    doc /* alarm signal inactivation states, IEC 60601-1-8/FDIS AAA.201.8 (BLESS alarm_inactivation;
      * Alarm_Inactivation) */
    enum On;
    enum Alarm_Off;
    enum Alarm_Paused;
    enum Audio_Off;
    enum Audio_Paused;
  }
  enum def LastAction {
    doc /* the last action of the rate controller (BLESS last_action) */
    enum PowerOn { doc /* none since power on:  nothing is to be infused (2027-01-02) */ }
    enum SafetyStopPump;
    enum StopButton;
    enum KVOcommand;
    enum KVOalarm;
    enum TooMuchJuice;
    enum PatientButton;
    enum ResumeSquareBolus;
    enum ResumeBasal;
    enum StartSquareBolus;
    enum SquareBolusDone;
    enum StartPriming { doc /* to prime, or to flush (2026-12-29):  both pump at Prime_Rate */ }
    enum EndPriming { doc /* or flushing */ }
    enum StartButton;
  }
  enum def PumpingMode {
    doc /* (BLESS pumping_mode;  Pumping_Mode) */
    enum Off;
    enum KVO;
    enum Patient_Bolus;
    enum Clinician_Bolus;
    enum Basal;
    enum Priming {
      doc /* added 2026-12-29:  Pumping_Mode's doc lists it, the BLESS type doesn't;  flushing too */ }
  }
  enum def InfusionType {
    doc /* used for over- and under-infusion alarms (BLESS infusion_mode;  Infusion_Type) */
    enum Bolus_Infusion;
    enum Square_Infusion;
    enum Basal_Infusion;
    enum KVO_Infusion;
  }
  enum def PumpFaultType {
    doc /* (BLESS pump_fault;  Pump_Fault_Type) */
    enum priming_failure;
    enum pump_hpt;
    enum bubble;
    enum upstream_occlusion;
    enum downstream_occlusion;
    enum Overinfusion;
    enum Underinfusion;
  }

  // quantities

  attribute def FlowRate :> ISQMechanics::VolumeFlowRateValue {
    doc /* dose rate, read by realOf in m^3/s (BLESS flow_rate, quantity mlph;  Flow_Rate) */ }
  attribute def DrugVolume :> ISQSpaceTime::VolumeValue {
    doc /* volume of vtbi, read by realOf in m^3 (BLESS drug_volume, quantity ml;  Drug_Volume) */ }
  attribute def DrugWeight :> ISQBase::MassValue { doc /* a mass (BLESS quantity mg;  Drug_Weight) */ }
  attribute def DrugConcentration :> ISQChemistryMolecular::MassConcentrationValue {
    doc /* mass of drug in a volume (BLESS quantity mgpl;  Drug_Concentration) */ }
  attribute def DrugCode :> Natural {
    doc /* what drug, concentration and volume is in the reservoir (BLESS drug_code, quantity
      * whole;  Drug_Code) */ }
  attribute def DoseRateUnit :> String {
    doc /* unit of dose rates specified by the pharmacy (Dose_Rate_Unit) */ }
  attribute def InfusionUnit :> String { doc /* unit of vtbi (Infusion_Unit) */ }
  attribute def PulseRate :> Natural { doc /* pulses per minute, 0 .. 1000 (Pulse_Rate) */ }
  attribute def Percent :> Natural { doc /* 0 .. 100 (Percent) */ }
  attribute def MinuteCount :> Integer { doc /* (Minute_Count) */ }
  attribute def SecondCount :> Integer { doc /* (Second_Count) */ }

  // records and arrays

  attribute def DrugRecord {
    doc /* pharmacy data for a drug that may be used with the pump (BLESS drug_record;
      * Drug_Record) */
    attribute code : DrugCode { doc /* unique identifier for this drug/concentration */ }
    attribute name : String { doc /* generic drug name */ }
    attribute dose_rate_unit : DoseRateUnit {
      doc /* the unit of drug dose (for example milliliters/hour) */ }
    attribute vtbi_unit : InfusionUnit { doc /* the unit of vtbi (for example milliliter) */ }
    attribute amount : DrugWeight { doc /* the weight of the drug dissolved in the diluent */ }
    attribute concentration : DrugConcentration { doc /* drug concentration, as prescribed */ }
    attribute vtbi_lower_soft : DrugVolume {
      doc /* lower soft limit of drug volume to be infused */ }
    attribute vtbi_lower_hard : DrugVolume {
      doc /* lower hard limit of drug volume to be infused */ }
    attribute vtbi_typical : DrugVolume { doc /* typical drug volume to be infused */ }
    attribute vtbi_upper_soft : DrugVolume {
      doc /* upper soft limit of drug volume to be infused */ }
    attribute vtbi_upper_hard : DrugVolume {
      doc /* upper hard limit of drug volume to be infused */ }
    attribute basal_rate_lower_soft : FlowRate {
      doc /* lower soft limit of basal drug dose rate */ }
    attribute basal_rate_lower_hard : FlowRate {
      doc /* lower hard limit of basal drug dose rate */ }
    attribute basal_rate_typical : FlowRate { doc /* typical basal drug dose rate */ }
    attribute basal_rate_upper_soft : FlowRate {
      doc /* upper soft limit of basal drug dose rate */ }
    attribute basal_rate_upper_hard : FlowRate {
      doc /* upper hard limit of basal drug dose rate */ }
    attribute patient_bolus_rate_upper_soft : FlowRate {
      doc /* upper soft limit of the rate of a patient-requested bolus (added 2026-12-29) */ }
    attribute patient_bolus_rate_upper_hard : FlowRate {
      doc /* upper hard limit of the rate of a patient-requested bolus (added 2026-12-29) */ }
    attribute bolus_typical : DrugVolume { doc /* typical value of bolus volume */ }
    attribute square_bolus_rate_typical : FlowRate {
      doc /* typical rate of clinician-commanded bolus */ }
  }

  attribute def DrugLibrary {
    doc /* drug records for all drugs approved by the hospital pharmacy (BLESS drug_library,
      * array [Drug_Library_Size] of drug_record;  Drug_Library) */
    attribute records : DrugRecord[0..500] ordered nonunique;
  }

  attribute def Prescription {
    doc /* (BLESS prescription_record;  Prescription) */
    attribute patient : String;
    attribute drug_name : String;
    attribute code : DrugCode;
    attribute concentration : DrugConcentration;
    attribute initial_volume : DrugVolume;
    attribute basal_flow_rate : FlowRate;
    attribute patient_bolus_rate : FlowRate;
    attribute vtbi : DrugVolume;
    attribute max_drug_per_hour : DrugVolume { doc /* maximum drug allowed per hour */ }
    attribute minimum_time_between_bolus : Physical_Types::Minute {
      doc /* minutes (quantity min) between bolus doses;  a Minute (2026-12-09), the type of
        * Prescription_Checker's port it is put out at */ }
    attribute date_rx_filled : String;
    attribute prescriber : String { doc /* prescribing physician */ }
    attribute pharmacist : String;
  }

  attribute def FaultRecord {
    doc /* record of a fault for the log (BLESS fault_record;  Fault_Record) */
    attribute alarm : AlarmType;
    attribute warning : WarningType;
    attribute occurrence_time : Domain::TimeInSeconds;
  }

  attribute def FaultLog {
    doc /* records of faults (BLESS fault_log, array [Fault_Log_Size] of fault_record;
      * Fault_Log) */
    attribute records : FaultRecord[0..1000] ordered nonunique;
  }

  attribute def EventRecord {
    doc /* record of an event for the log (BLESS event_record;  Event_Record, a union of
      * Start_Patient_Bolus_Event and Stop_Patient_Bolus_Event) */
    attribute time_stamp : Domain::TimeInSeconds;
    attribute what : LoggedEvent { doc /* SFS new (2026-12-29):  what happened then */ }
  }

  enum def LoggedEvent {
    doc /* SFS new (2026-12-29):  what an EventRecord records;  so far, what Boss_Thread, the event
      * log's one source, senses or does */
    enum Power_On { doc /* the power switch was pressed */ }
    enum POST_Failed { doc /* power-on self-test failed */ }
    enum POST_Passed { doc /* power-on self-test passed */ }
    enum Audio_Confirmed { doc /* the clinician heard the beep and pressed stop */ }
    enum Audio_Not_Confirmed { doc /* nobody pressed stop in time */ }
    enum Badge_Scanned;
    enum Clinician_Authenticated;
    enum Clinician_Not_Authenticated;
    enum Wristband_Scanned;
    enum Patient_Authenticated;
    enum Patient_Not_Authenticated;
    enum Prescription_Scanned;
    enum Prescription_Authenticated;
    enum Prescription_Not_Authenticated;
    enum Drug_Not_In_Library;
    enum Hard_Limit_Violated;
    enum Soft_Limit_Rejected { doc /* the clinician rejected a soft limit exception */ }
    enum Prescription_Approved;
    enum Inactivity_Timeout { doc /* EC24, added 2026-12-30 */ }
    enum Clinician_Reauthenticated { doc /* after it */ }
    enum Door_Closed { doc /* the vial is inserted */ }
    enum Ready_To_Prime { doc /* the time to attach the tube is over */ }
    enum Priming_Started;
    enum Priming_Stopped { doc /* by the stop button:  the pump is primed */ }
    enum Priming_Failed { doc /* not stopped in time */ }
    enum Infusion_Started;
    enum Infusion_Stopped { doc /* by the stop button */ }
    enum Infusion_Resumed { doc /* by the start button, after a stop */ }
    enum Start_Pressed { doc /* while infusing:  resumes only from a KVO rate commanded over the network */ }
    enum Reservoir_Low { doc /* EC20, added, as the next, 2026-12-30 */ }
    enum Reservoir_Empty { doc /* EC21:  the infusion ends */ }
    enum Maximum_Dose_Reached { doc /* EC13, added, as the next two, 2026-12-31 */ }
    enum Held_At_KVO { doc /* an alarm or warning holds the pump at the KVO rate:  the Fault Log says which */ }
    enum Halted_By_Alarm { doc /* an alarm stopped the pump:  the Fault Log says which */ }
    enum Infusion_Ended { doc /* stop pressed again after a stop */ }
    enum Failure_Acknowledged { doc /* the stop button, pressed after a failure, ends the infusion */ }
    enum Failure_Timed_Out { doc /* nobody pressed stop after a failure:  the infusion ends */ }
    enum Needle_Removed;
    enum Flushing_Started { doc /* the flush button was pressed */ }
    enum Flushing_Stopped { doc /* by the stop button */ }
    enum Vial_Removed { doc /* the flushing liquid that replaced it, too */ }
    enum Turned_Off;
  }

  attribute def StartPatientBolusEvent { doc /* (Start_Patient_Bolus_Event) */ }
  attribute def StopPatientBolusEvent { doc /* (Stop_Patient_Bolus_Event) */ }

  attribute def EventLog {
    doc /* records of events (BLESS event_log, array [Event_Log_Size] of event_record;
      * Event_Log) */
    attribute records : EventRecord[0..1500] ordered nonunique;
  }

  attribute def ScanData { doc /* data from the scanner, TBD (Scan_Data_Type) */ }
  attribute def PKI_name { doc /* name presented to public-key infrastructure */ }
  attribute def PKI_key { doc /* key matching name from public-key infrastructure */ }

  // items and ports

  item def AlarmTypeItem :> AadlData { attribute value : AlarmType :>> value; }
  item def AlarmTypeEvent :> AadlEventData { attribute value : AlarmType :>> value; }
  port def AlarmTypePort :> DataPort { out item itm : AlarmTypeItem :>> itm; }
  port def '~AlarmTypePort' :> AlarmTypePort::'~AlarmTypePort', AADLpp::'~DataPort';
  port def AlarmTypeEventPort :> EventDataPort { out item itm : AlarmTypeEvent :>> itm; }
  port def '~AlarmTypeEventPort' :> AlarmTypeEventPort::'~AlarmTypeEventPort',
      AADLpp::'~EventDataPort';

  item def WarningTypeItem :> AadlData { attribute value : WarningType :>> value; }
  item def WarningTypeEvent :> AadlEventData { attribute value : WarningType :>> value; }
  port def WarningTypePort :> DataPort { out item itm : WarningTypeItem :>> itm; }
  port def '~WarningTypePort' :> WarningTypePort::'~WarningTypePort', AADLpp::'~DataPort';
  port def WarningTypeEventPort :> EventDataPort { out item itm : WarningTypeEvent :>> itm; }
  port def '~WarningTypeEventPort' :> WarningTypeEventPort::'~WarningTypeEventPort',
      AADLpp::'~EventDataPort';

  item def StatusTypeItem :> AadlData { attribute value : StatusType :>> value; }
  item def StatusTypeEvent :> AadlEventData { attribute value : StatusType :>> value; }
  port def StatusTypePort :> DataPort { out item itm : StatusTypeItem :>> itm; }
  port def '~StatusTypePort' :> StatusTypePort::'~StatusTypePort', AADLpp::'~DataPort';
  port def StatusTypeEventPort :> EventDataPort { out item itm : StatusTypeEvent :>> itm; }
  port def '~StatusTypeEventPort' :> StatusTypeEventPort::'~StatusTypeEventPort',
      AADLpp::'~EventDataPort';

  item def MessageItem :> AadlData { attribute value : Message :>> value; }
  item def MessageEvent :> AadlEventData { attribute value : Message :>> value; }
  port def MessagePort :> DataPort { out item itm : MessageItem :>> itm; }
  port def '~MessagePort' :> MessagePort::'~MessagePort', AADLpp::'~DataPort';
  port def MessageEventPort :> EventDataPort { out item itm : MessageEvent :>> itm; }
  port def '~MessageEventPort' :> MessageEventPort::'~MessageEventPort',
      AADLpp::'~EventDataPort';

  item def PcaSoundItem :> AadlData { attribute value : PcaSound :>> value; }
  item def PcaSoundEvent :> AadlEventData { attribute value : PcaSound :>> value; }
  port def PcaSoundPort :> DataPort { out item itm : PcaSoundItem :>> itm; }
  port def '~PcaSoundPort' :> PcaSoundPort::'~PcaSoundPort', AADLpp::'~DataPort';
  port def PcaSoundEventPort :> EventDataPort { out item itm : PcaSoundEvent :>> itm; }
  port def '~PcaSoundEventPort' :> PcaSoundEventPort::'~PcaSoundEventPort',
      AADLpp::'~EventDataPort';

  item def AlarmInactivationItem :> AadlData { attribute value : AlarmInactivation :>> value; }
  item def AlarmInactivationEvent :> AadlEventData { attribute value : AlarmInactivation :>> value; }
  port def AlarmInactivationPort :> DataPort { out item itm : AlarmInactivationItem :>> itm; }
  port def '~AlarmInactivationPort' :> AlarmInactivationPort::'~AlarmInactivationPort', AADLpp::'~DataPort';
  port def AlarmInactivationEventPort :> EventDataPort { out item itm : AlarmInactivationEvent :>> itm; }
  port def '~AlarmInactivationEventPort' :> AlarmInactivationEventPort::'~AlarmInactivationEventPort',
      AADLpp::'~EventDataPort';

  item def PumpingModeItem :> AadlData { attribute value : PumpingMode :>> value; }
  item def PumpingModeEvent :> AadlEventData { attribute value : PumpingMode :>> value; }
  port def PumpingModePort :> DataPort { out item itm : PumpingModeItem :>> itm; }
  port def '~PumpingModePort' :> PumpingModePort::'~PumpingModePort', AADLpp::'~DataPort';
  port def PumpingModeEventPort :> EventDataPort { out item itm : PumpingModeEvent :>> itm; }
  port def '~PumpingModeEventPort' :> PumpingModeEventPort::'~PumpingModeEventPort',
      AADLpp::'~EventDataPort';

  item def FlowRateItem :> AadlData { attribute value : FlowRate :>> value; }
  item def FlowRateEvent :> AadlEventData { attribute value : FlowRate :>> value; }
  port def FlowRatePort :> DataPort { out item itm : FlowRateItem :>> itm; }
  port def '~FlowRatePort' :> FlowRatePort::'~FlowRatePort', AADLpp::'~DataPort';
  port def FlowRateEventPort :> EventDataPort { out item itm : FlowRateEvent :>> itm; }
  port def '~FlowRateEventPort' :> FlowRateEventPort::'~FlowRateEventPort',
      AADLpp::'~EventDataPort';

  item def DrugVolumeItem :> AadlData { attribute value : DrugVolume :>> value; }
  item def DrugVolumeEvent :> AadlEventData { attribute value : DrugVolume :>> value; }
  port def DrugVolumePort :> DataPort { out item itm : DrugVolumeItem :>> itm; }
  port def '~DrugVolumePort' :> DrugVolumePort::'~DrugVolumePort', AADLpp::'~DataPort';
  port def DrugVolumeEventPort :> EventDataPort { out item itm : DrugVolumeEvent :>> itm; }
  port def '~DrugVolumeEventPort' :> DrugVolumeEventPort::'~DrugVolumeEventPort',
      AADLpp::'~EventDataPort';

  item def DrugCodeItem :> AadlData { attribute value : DrugCode :>> value; }
  item def DrugCodeEvent :> AadlEventData { attribute value : DrugCode :>> value; }
  port def DrugCodePort :> DataPort { out item itm : DrugCodeItem :>> itm; }
  port def '~DrugCodePort' :> DrugCodePort::'~DrugCodePort', AADLpp::'~DataPort';
  port def DrugCodeEventPort :> EventDataPort { out item itm : DrugCodeEvent :>> itm; }
  port def '~DrugCodeEventPort' :> DrugCodeEventPort::'~DrugCodeEventPort',
      AADLpp::'~EventDataPort';

  item def DrugRecordItem :> AadlData { attribute value : DrugRecord :>> value; }
  item def DrugRecordEvent :> AadlEventData { attribute value : DrugRecord :>> value; }
  port def DrugRecordPort :> DataPort { out item itm : DrugRecordItem :>> itm; }
  port def '~DrugRecordPort' :> DrugRecordPort::'~DrugRecordPort', AADLpp::'~DataPort';
  port def DrugRecordEventPort :> EventDataPort { out item itm : DrugRecordEvent :>> itm; }
  port def '~DrugRecordEventPort' :> DrugRecordEventPort::'~DrugRecordEventPort',
      AADLpp::'~EventDataPort';

  item def DrugLibraryItem :> AadlData { attribute value : DrugLibrary :>> value; }
  item def DrugLibraryEvent :> AadlEventData { attribute value : DrugLibrary :>> value; }
  port def DrugLibraryPort :> DataPort { out item itm : DrugLibraryItem :>> itm; }
  port def '~DrugLibraryPort' :> DrugLibraryPort::'~DrugLibraryPort', AADLpp::'~DataPort';
  port def DrugLibraryEventPort :> EventDataPort { out item itm : DrugLibraryEvent :>> itm; }
  port def '~DrugLibraryEventPort' :> DrugLibraryEventPort::'~DrugLibraryEventPort',
      AADLpp::'~EventDataPort';

  item def PrescriptionItem :> AadlData { attribute value : Prescription :>> value; }
  item def PrescriptionEvent :> AadlEventData { attribute value : Prescription :>> value; }
  port def PrescriptionPort :> DataPort { out item itm : PrescriptionItem :>> itm; }
  port def '~PrescriptionPort' :> PrescriptionPort::'~PrescriptionPort', AADLpp::'~DataPort';
  port def PrescriptionEventPort :> EventDataPort { out item itm : PrescriptionEvent :>> itm; }
  port def '~PrescriptionEventPort' :> PrescriptionEventPort::'~PrescriptionEventPort',
      AADLpp::'~EventDataPort';

  item def FaultRecordItem :> AadlData { attribute value : FaultRecord :>> value; }
  item def FaultRecordEvent :> AadlEventData { attribute value : FaultRecord :>> value; }
  port def FaultRecordPort :> DataPort { out item itm : FaultRecordItem :>> itm; }
  port def '~FaultRecordPort' :> FaultRecordPort::'~FaultRecordPort', AADLpp::'~DataPort';
  port def FaultRecordEventPort :> EventDataPort { out item itm : FaultRecordEvent :>> itm; }
  port def '~FaultRecordEventPort' :> FaultRecordEventPort::'~FaultRecordEventPort',
      AADLpp::'~EventDataPort';

  item def FaultLogItem :> AadlData { attribute value : FaultLog :>> value; }
  item def FaultLogEvent :> AadlEventData { attribute value : FaultLog :>> value; }
  port def FaultLogPort :> DataPort { out item itm : FaultLogItem :>> itm; }
  port def '~FaultLogPort' :> FaultLogPort::'~FaultLogPort', AADLpp::'~DataPort';
  port def FaultLogEventPort :> EventDataPort { out item itm : FaultLogEvent :>> itm; }
  port def '~FaultLogEventPort' :> FaultLogEventPort::'~FaultLogEventPort',
      AADLpp::'~EventDataPort';

  item def EventRecordItem :> AadlData { attribute value : EventRecord :>> value; }
  item def EventRecordEvent :> AadlEventData { attribute value : EventRecord :>> value; }
  port def EventRecordPort :> DataPort { out item itm : EventRecordItem :>> itm; }
  port def '~EventRecordPort' :> EventRecordPort::'~EventRecordPort', AADLpp::'~DataPort';
  port def EventRecordEventPort :> EventDataPort { out item itm : EventRecordEvent :>> itm; }
  port def '~EventRecordEventPort' :> EventRecordEventPort::'~EventRecordEventPort',
      AADLpp::'~EventDataPort';

  item def EventLogItem :> AadlData { attribute value : EventLog :>> value; }
  item def EventLogEvent :> AadlEventData { attribute value : EventLog :>> value; }
  port def EventLogPort :> DataPort { out item itm : EventLogItem :>> itm; }
  port def '~EventLogPort' :> EventLogPort::'~EventLogPort', AADLpp::'~DataPort';
  port def EventLogEventPort :> EventDataPort { out item itm : EventLogEvent :>> itm; }
  port def '~EventLogEventPort' :> EventLogEventPort::'~EventLogEventPort',
      AADLpp::'~EventDataPort';

  item def ScanDataItem :> AadlData { attribute value : ScanData :>> value; }
  item def ScanDataEvent :> AadlEventData { attribute value : ScanData :>> value; }
  port def ScanDataPort :> DataPort { out item itm : ScanDataItem :>> itm; }
  port def '~ScanDataPort' :> ScanDataPort::'~ScanDataPort', AADLpp::'~DataPort';
  port def ScanDataEventPort :> EventDataPort { out item itm : ScanDataEvent :>> itm; }
  port def '~ScanDataEventPort' :> ScanDataEventPort::'~ScanDataEventPort',
      AADLpp::'~EventDataPort';

  item def MinuteCountItem :> AadlData { attribute value : MinuteCount :>> value; }
  item def MinuteCountEvent :> AadlEventData { attribute value : MinuteCount :>> value; }
  port def MinuteCountPort :> DataPort { out item itm : MinuteCountItem :>> itm; }
  port def '~MinuteCountPort' :> MinuteCountPort::'~MinuteCountPort', AADLpp::'~DataPort';
  port def MinuteCountEventPort :> EventDataPort { out item itm : MinuteCountEvent :>> itm; }
  port def '~MinuteCountEventPort' :> MinuteCountEventPort::'~MinuteCountEventPort',
      AADLpp::'~EventDataPort';
}
