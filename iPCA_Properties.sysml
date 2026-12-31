//iPCA_Properties.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/property
//sets/iPCA_Properties.aadl

package iPCA_Properties {
  doc
  /*
   * Properties of the PCA pump.  A time is an AADL Time, a DurationValue, to set AADL properties
   * (a thread's Period), and also a Domain::DurationInSeconds, a Real number of seconds (_s), as
   * SFS formulas and FlatStates triggers read time.  A voltage, a flow rate or a
   * volume is an ISQ quantity (Physical_Types, iPCA_Types), its literal's unit the one the pump's
   * users know.  Formulas read it in SI's units (realOf).
   *
   * Changes from iPCA_Properties.aadl:
   *   - a property that applies to components (Battery_Measurement_Period to
   *     iPCA_Power::Power_Control, Commanded_Drug_Flow_Rate_Tolerance to
   *     iPCA_Peripherals::Mechanical_Pump_func, ...) is an attribute with the value AADL gives
   *     it, its doc naming what it applies to;
   *   - Max_Rate and Patient_Button_Rate_Constant, 10 mlPerMinute, are 600 mL/h;
   *   - the risk-assessment properties, EMV2::DistributionSpecifications (all Poisson), are
   *     their ProbabilityValues:  AADL++ has no error model annex.
   */
  private import ScalarValues::*;
  private import ISQBase::DurationValue;

  attribute def iPCA_Properties {
    doc
    /*
     * The pump's properties, each the same for every pump:  its value is bound here, not a default.
     * They are in an attribute def, not directly in the package (2026-12-30).  An element that reads
     * them has them as props, attribute props : iPCA_Properties::iPCA_Properties, and reads
     * props.KVO_Rate.  The def has the package's name so that a formula names a property as it does
     * any feature, by its def and its name:  I[[iPCA_Properties::KVO_Rate,now]].
     */

    // 6.3 Power Supply

    attribute Battery_Measurement_Period : DurationValue = 1 [SI::min] {
      doc /* applies to iPCA_Power::Power_Control */ }
    attribute Battery_Measurement_Period_s : Domain::DurationInSeconds = 60.0 as Domain::DurationInSeconds;
    attribute Battery_Power_Duration : DurationValue = 10 [SI::min] {
      doc /* R6.3.0(1) The PCA pump shall continue to infuse for 10 minutes during interruption of
        * mains electricity supply, either continuously or spread over an hour.  Applies to
        * iPCA_Power::Power_Control */ }
    attribute Full_Battery_Voltage : Physical_Types::Voltage = 5.0 [SI::V] {
      doc /* fully-charged battery voltage chosen arbitrarily;  applies to
        * iPCA_Power::Power_Control */ }
    attribute Low_Battery_Voltage : Physical_Types::Voltage = 1.5 [SI::V] {
      doc /* AADL 1500mV:  R6.3.0(4) If the estimated battery life remaining is less than
        * 3 minutes, the pump shall issue a low-battery warning;  (3 min/10 min) * 5V = 1.5V;
        * applies to iPCA_Power::Power_Control */ }
    attribute Defective_Battery_Voltage : Physical_Types::Voltage = 0.5 [SI::V] {
      doc /* AADL 500mV:  R6.3.0(5) battery failure alarm;  applies to
        * iPCA_Power::Power_Control */ }
    attribute Maximum_Power_Voltage : Physical_Types::Voltage = 6.0 [SI::V] {
      doc /* R6.3.0(6) voltage out-of-range warning;  applies to iPCA_Power::Power_Control */ }
    attribute Minimum_Power_Voltage : Physical_Types::Voltage = 4.0 [SI::V] {
      doc /* applies to iPCA_Power::Power_Control */ }
    attribute Power_Failure_Voltage : Physical_Types::Voltage = 1.0 [SI::V] {
      doc /* RA(5):  under this, the power supply has failed, and is not just out of range;  a design
        * choice (2026-12-29), to be validated;  applies to iPCA_Power::Power_Control */ }

    // alarms and the clinician (2026-12-29)

    attribute Alarm_Pause_Duration_s : Domain::DurationInSeconds = 600.0 as Domain::DurationInSeconds {
      doc /* 10 minutes, Delta_ap:  how long alarms stay paused (R5.4.3(5));  applies to
        * iPCA_Safety_Subsystem::Alarm_Signal_Thread */ }
    attribute Alert_Sequence_Period_s : Domain::DurationInSeconds = 600.0 as Domain::DurationInSeconds {
      doc /* 10 minutes:  three alert-stop-start sequences in it stop the pump (R5.5.0(18));  applies
        * to iPCA_Safety_Subsystem::Alert_Sequence_Watcher */ }
    attribute Inactivity_Timeout_s : Domain::DurationInSeconds = 180.0 as Domain::DurationInSeconds {
      doc /* 3 minutes, Delta_to:  how long an authenticated clinician may do nothing (RA(4));
        * applies to iPCA_Boss::Boss_Thread, iPCA_Operation_Threads::Clinician_Bolus_Authorizer */ }
    attribute Inactivity_Display_s : Domain::DurationInSeconds = 3.0 as Domain::DurationInSeconds {
      doc /* Delta_dt:  how long "inactivity timeout" is displayed (RA(4)) */ }
    attribute Network_Timeout_s : Domain::DurationInSeconds = 30.0 as Domain::DurationInSeconds {
      doc /* with no message from the network this long, its connection is lost (R5.4.4(2)).  The
        * Requirements give no figure:  a design choice (2026-12-29), to be validated;  applies to
        * iPCA_Communication::iPCA_Network_Interface_Thread */ }

    // drug flow

    attribute Commanded_Drug_Flow_Rate_Tolerance : iPCA_Types::FlowRate = 0.5 [SI::mL/SI::h] {
      doc /* the pump must move fluid within this tolerance (R4.1.0(3);  AADL's 1.0);  applies to
        * iPCA_Peripherals::Mechanical_Pump_func */ }
    attribute Measured_Drug_Flow_Rate_Tolerance : Real = 0.01 {
      doc /* of the flow, 1 %:  the flow sensors must be this near it (R5.1.0(1), 2026-12-30);  applies to
        * iPCA_Peripherals::Upstream_Monitor_func, iPCA_Peripherals::Downstream_Monitor_func */ }
    attribute Basal_Flow_Periods : Natural = 60000 {
      doc /* 5 minutes, in PCA_Periods:  how long the basal flow may be out of tolerance (R5.4.0(2),
        * (3));  applies to iPCA_Safety_Subsystem::Flow_Rate_Checker, as the next four do */ }
    attribute Patient_Bolus_Flow_Periods : Natural = 2000 {
      doc /* 10 seconds, in PCA_Periods:  a patient's bolus's (R5.4.0(4), (5);  decided 2026-12-29) */ }
    attribute Clinician_Bolus_Flow_Periods : Natural = 12000 {
      doc /* 1 minute, in PCA_Periods:  a clinician's bolus's (R5.4.0(6), (7);  decided 2026-12-29) */ }
    attribute Free_Flow_Factor : Natural = 2 {
      doc /* a flow over this many times its setting is free flow (decided 2026-12-29) */ }
    attribute Flow_Settling_Periods : Natural = 200 {
      doc /* 1 second, in PCA_Periods:  how long after a change of mode or setting before free flow and
        * stopped flow are looked for, for the flow to follow it (a design choice, 2026-12-29) */ }
    attribute Maximum_Drug_Per_Hour_Tolerance : iPCA_Types::DrugVolume = 3.0 [SI::mL] {
      doc /* buffer volume for max drug per hour to drop to KVO rate before exceeding;  applies to
        * iPCA_Operation_Threads::Max_Drug_Per_Hour_Watcher */ }

    attribute Drug_Library_Size : Natural = 500;
    attribute Fault_Log_Size : Natural = 1000 { doc /* fault log records (R5.6.0(7));  AADL's 150 */ }
    attribute Event_Log_Size : Natural = 1500 { doc /* maximum number of event log records */ }

    attribute KVO_Rate_Constant : iPCA_Types::FlowRate = 1.0 [SI::mL/SI::h] { doc /* keep-vein-open rate */ }
    attribute KVO_Rate : iPCA_Types::FlowRate = KVO_Rate_Constant { doc /* applies to all */ }
    attribute PCA_Period : DurationValue = 0.005 [SI::s];
    attribute PCA_Period_s : Domain::DurationInSeconds = 0.005 as Domain::DurationInSeconds;
    attribute Stepper_Period : DurationValue = 0.063 [SI::s] {
      doc /* period of control to stepper motor */ }
    attribute Stepper_Period_s : Domain::DurationInSeconds = 0.063 as Domain::DurationInSeconds;
    attribute Max_Rate : iPCA_Types::FlowRate = 600.0 [SI::mL/SI::h] {
      doc /* max rate of infusion (AADL 10 mlPerMinute) */ }
    attribute Prime_Rate : iPCA_Types::FlowRate = Max_Rate {
      doc /* rate of infusion during pump priming, and flushing (2026-12-29);  applies to all */ }
    attribute Prime_Time_Constant : DurationValue = 6 [SI::s];
    attribute Prime_Time : DurationValue = Prime_Time_Constant {
      doc /* duration of priming;  applies to all */ }
    attribute Prime_Time_s : Domain::DurationInSeconds = 6.0 as Domain::DurationInSeconds;
    attribute Priming_Volume_Constant : iPCA_Types::DrugVolume = 1.0 [SI::mL];
    attribute Priming_Volume : iPCA_Types::DrugVolume = Priming_Volume_Constant {
      doc /* volume pumped to prime (= rate * time);  applies to all */ }
    attribute Patient_Button_Rate_Constant : iPCA_Types::FlowRate = 600.0 [SI::mL/SI::h] {
      doc /* AADL 10 mlPerMinute */ }
    attribute Patient_Button_Rate : iPCA_Types::FlowRate = Patient_Button_Rate_Constant {
      doc /* patient button rate, effectively max rate;  applies to all */ }
    attribute Maximum_Bolus_Duration : DurationValue = 21600 [SI::s] {
      doc /* 6 hours, the longest a clinician's bolus may take (R4.3.0(5), Delta_ccb_max;  2026-12-29) */ }
    attribute Service_Thread_Period : DurationValue = 1 [SI::s] {
      doc /* background thread dispatch period */ }
    attribute Service_Thread_Period_s : Domain::DurationInSeconds = 1.0 as Domain::DurationInSeconds;

    attribute Samples_Per_Hour : Natural = 3600;
    attribute Near_Max_Drug_Per_Hour_Factor : Real = 0.95 {
      doc /* "near" when at least 95% of max drug per hour limit */ }

    attribute Least_Measured_Flow_Rate : iPCA_Types::FlowRate = 0.1 [SI::mL/SI::h] {
      doc /* a flow measured no more than this is taken for none (2026-12-30;  until then the sensors'
        * tolerance, now a percentage, was used);  applies to iPCA_Safety_Subsystem::Flow_Rate_Checker,
        * iPCA_Operation_Threads::Reservoir_Volume_Tracker */ }
    attribute Low_Reservoir_Volume : iPCA_Types::DrugVolume = 1.0 [SI::mL] {
      doc /* V_lra:  with less drug left, the reservoir is low (R5.8.0(9), 2026-12-30);  applies to
        * iPCA_Operation_Threads::Reservoir_Volume_Tracker, as the next does */ }
    attribute Empty_Reservoir_Volume : iPCA_Types::DrugVolume = 0.5 [SI::mL] {
      doc /* V_ers:  with less drug left, the reservoir is empty (R5.8.0(10)) */ }
    attribute Badge_Scan_Timeout_s : Domain::DurationInSeconds = 60.0 as Domain::DurationInSeconds {
      doc /* 1 minute:  with no badge scanned this long, the clinician is asked to scan it or check the
        * scanner (RA(7), 2026-12-30);  applies to iPCA_Boss::Boss_Thread,
        * iPCA_Operation_Threads::Clinician_Reauthenticator */ }

    // risk-assessment properties:  failure rates for error sources and the likelihood that a
    // failure will be undetected (EMV2::DistributionSpecification, Poisson;  ProbabilityValues
    // chosen arbitrarily)

    attribute POSTfailureRate : Real = 1.2E-7 { doc /* rate at which POST fails */ }
    attribute POSTfailureToDetectRate : Real = 1.3E-10 { doc /* error rate of detection of POST
        * failure */ }
    attribute RAMfailureRate : Real = 1.4E-9 { doc /* rate at which RAM fails */ }
    attribute RAMseuRate : Real = 1.5E-5 { doc /* error rate of RAM single-event upsets */ }
    attribute ROMfailureRate : Real = 1.4E-7 { doc /* rate at which ROM fails */ }
    attribute ROMfailureToDetectRate : Real = 1.5E-10 {
      doc /* error rate of detection of ROM failure */ }
    attribute CPUfailureRate : Real = 1.4E-7 { doc /* rate at which CPU fails */ }
    attribute CPUfailureToDetectRate : Real = 1.5E-10 {
      doc /* error rate of detection of CPU failure */ }
    attribute ThreadFailureRate : Real = 1.4E-7 { doc /* rate at which Thread fails */ }
    attribute ThreadFailureToDetectRate : Real = 1.5E-10 { doc /* error rate of detection of Thread
        * failure */ }
    attribute HWfailureRate : Real = 1.6E-7 { doc /* rate at which HW fails */ }
    attribute HWfailureToDetectRate : Real = 1.7E-10 {
      doc /* error rate of detection of HW failure */ }
    attribute LEDfailureRate : Real = 1.8E-7 { doc /* rate at which LED fails */ }
    attribute FaultLogFailureRate : Real = 1.9E-7 { doc /* rate at which fault log fails */ }
    attribute AlarmThreadFailureRate : Real = 2.0E-8 { doc /* rate at which alarm thread fails */ }
    attribute TouchScreenFailureRate : Real = 2.0E-9 { doc /* rate at which control panel touch screen
        * fails */ }
    attribute SpeakerFailureRate : Real = 2.0E-10 {
      doc /* rate at which control panel speaker fails */ }
    attribute DrugLibraryFailureRate : Real = 2.1E-10 { doc /* rate at which drug library fails */ }
    attribute ThirdPartyButtonRate : Real = 2.3E-1 { doc /* rate at which third-parties press the
        * patient button */ }
    attribute TooSoonButtonRate : Real = 0.1 { doc /* rate at which patients press the patient button
        * before another bolus is allowed */ }
    attribute OperatorErrorRate : Real = 2.4E-3 {
      doc /* rate that clinicians make operator errors */ }
    attribute PatientButtonFailureRate : Real = 2.5E-8 { doc /* rate that patient's button fails */ }
    attribute ReservoirOcclusionRate : Real = 2.6E-6 { doc /* rate of reservoir occlusion */ }
    attribute ReservoirFailureRate : Real = 2.6E-9 { doc /* rate at which drug reservoir fails */ }
    attribute ReservoirFalsePositiveRate : Real = 2.7E-10 { doc /* rate at which drug reservoir
        * falsely indicates low or empty reservoir, or door open */ }
    attribute FalsePositiveRate : Real = 2.8E-8 { doc /* rate faults are mistakenly detected */ }
    attribute PumpFailureRate : Real = 2.9E-8 { doc /* rate of mechanical pump failure */ }
    attribute PumpEmbolismRate : Real = 1.9E-8 { doc /* rate mechanical pump introduces air-in-line
        * embolism */ }
    attribute UpstreamMonitorFailureRate : Real = 3.0E-8 {
      doc /* rate of upstream monitor failure */ }
    attribute DownstreamMonitorFailureRate : Real = 3.1E-8 {
      doc /* rate of downstream monitor failure */ }
    attribute ScannerFailureRate : Real = 3.2E-8 { doc /* rate of scanner failure */ }
    attribute BadDataRate : Real = 3.0E-5 { doc /* rate of general value errors */ }
    attribute BusAdapterFailureRate : Real = 3.3E-8 { doc /* rate of ice bus adapter failure */ }
    attribute MaintenanceControllerFailureRate : Real = 3.4E-8 { doc /* rate of maintenance controller
        * failure */ }
    attribute ThreadControllerFailureRate : Real = 0.0 { doc /* rate of thread failure */ }
    attribute TPMFailureRate : Real = 3.5E-9 { doc /* rate of TPM failure */ }
    attribute BatteryFailureRate : Real = 3.6E-6 { doc /* rate of battery failure */ }
    attribute FaultManagerFailureRate : Real = 3.6E-6 { doc /* rate of fault manager failure */ }
    attribute WrongDrugKindRate : Real = 1.2E-3;
  }
}
