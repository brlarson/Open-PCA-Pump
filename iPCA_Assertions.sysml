//iPCA_Assertions.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Assertions.aadl

package iPCA_Assertions {
  doc
  /*
   * The PCA pump's BLESS Assertion annex library:  its ghost variables and labelled assertions,
   * global, as BLESS's are, one value for every component:  I[[iPCA_Assertions::RxOKAY,now]].
   * The threads state their own (Rate_Controller's HALT(), ..., Prescription_Checker's
   * Rx_VALID(), ...), over their variables and their ghosts bound to their ports, as PO-SA's
   * threads do;  the ports' assertions call these.
   *
   * Changes from iPCA_Assertions.aadl:
   *   - the ghost variables are package-level #Ghost attributes;  BLESS's quantities (mlph, ml,
   *     min, V, uA) are ISQ quantities (iPCA_Types, Physical_Types), time an Instant,
   *     quantity whole a Natural;  the assertions are package-level @Asserts over them;
   *   - a Boolean ghost used as a condition is G = true;  BLESS's B@x is I[[...B,x]] = true;
   *     #iPCA_Properties::P (a property's value) is I[[iPCA_Properties::P,now]];  BLESS's
   *     quantity literals (0.0 mlph) are numbers;  false is 0 = 1 (there is no formula false);
   *   - BLESS's enumeration-predicate mappings ("a~alarms +=> Pump_Overheated -> PUMP_OVERHEATED,
   *     ...") are values (AssertKind::value):  the first literal whose predicate holds
   *     (ALARM_TYPE, WARNING_TYPE), or, for INFUSION_CLASS, a predicate:  each literal implies
   *     its predicate;  BLESS's [ c1 -> e1, ... ] (PUMP_RATE) is if c1 then e1 else ...;
   *   - BLESS's arrays are 0-based:  DRUG_LIBRARY[j].code is the code at position j + 1 of the
   *     library's records, KerML's seq#(i) (1-based);
   *   - the ghosts BTTY_FAIL, LOW_BATTERY and VOLTAGE_OOR (commented out in AADL) are the
   *     assertions of those names.
   * An enumeration literal is written as SysML names it, LastAction::StartPriming (or with its
   * package, iPCA_Types::LastAction::StartPriming;  Lean SFS.enumItem, 2026-12-01).
   */
  private import ScalarValues::*;
  private import Domain::*;
  private import Assert::*;
  private import AssertKinds::*;

  // ghost variables

  #Ghost attribute INFUSION_RATE : iPCA_Types::FlowRate {
    doc /* actual rate of drug infusion into patient, must be within tolerance of commanded and
      * measured rates (quantity mlph) */ }
  #Ghost attribute MEASURED_FLOW_RATE : iPCA_Types::FlowRate {
    doc /* the flow the downstream monitor measures, to the patient (BLESS's MEASURED_FLOW_RATE, in a
      * comment;  2026-12-29) */ }
  #Ghost attribute FAULT_LOG : iPCA_Types::FaultLog {
    doc /* contents of fault log held by fault_logger */ }
  #Ghost attribute EVENT_LOG : iPCA_Types::EventLog {
    doc /* every event event_logger received, in order;  its log holds the last of them */ }
  #Ghost attribute DRUG_LIBRARY : iPCA_Types::DrugLibrary {
    doc /* contents of drug library held by drug_library_thread */ }
  #Ghost attribute DRUG_CODE : iPCA_Types::DrugCode { doc /* (quantity whole) */ }
  #Ghost attribute POST_FAIL : Boolean { doc /* power-on self test failure detected */ }
  #Ghost attribute RAM_FAIL : Boolean { doc /* random-access memory failure detected */ }
  #Ghost attribute ROM_FAIL : Boolean { doc /* read-only memory failure detected */ }
  #Ghost attribute CPU_FAIL : Boolean { doc /* processor failure detected */ }
  #Ghost attribute TM_FAIL : Boolean { doc /* thread monitor failure detected */ }
  #Ghost attribute BASAL_OVER_INFUSION : Boolean {
    doc /* infusion greater than basal rate+tolerance detected during basal infusion */ }
  #Ghost attribute BOLUS_OVER_INFUSION : Boolean {
    doc /* infusion greater than bolus rate+tolerance detected during bolus infusion */ }
  #Ghost attribute SQUARE_OVER_INFUSION : Boolean {
    doc /* infusion greater than square bolus rate+tolerance detected during square bolus infusion */ }
  #Ghost attribute AIR_IN_LINE : Boolean { doc /* bubble detected */ }
  #Ghost attribute EMPTY_RESERVOIR : Boolean { doc /* reservoir contents, calculated, less than minimum */ }
  #Ghost attribute PUMP_OVERHEATED : Boolean { doc /* pump is above allowed temperature */ }
  #Ghost attribute DOWNSTREAM_OCCLUSION : Boolean {
    doc /* blockage between pump and patient detected */ }
  #Ghost attribute UPSTREAM_OCCLUSION : Boolean {
    doc /* blockage between reservoir and pump detected */ }
  #Ghost attribute MAX_DOSE_INFUSED : Boolean { doc /* maximum dose reached */ }
  #Ghost attribute BOLUS_WITHHELD : Boolean {
    doc /* a patient's bolus was withheld, which would have passed the maximum dose, and the
      * warning of it not reset;  the pump goes on at its rate (R4.2.0(5), 2026-12-29) */ }
  #Ghost attribute BASAL_UNDER_INFUSION : Boolean {
    doc /* infusion less than basal rate-tolerance detected during basal infusion */ }
  #Ghost attribute BOLUS_UNDER_INFUSION : Boolean {
    doc /* infusion less than bolus rate-tolerance detected during bolus infusion */ }
  #Ghost attribute SQUARE_UNDER_INFUSION : Boolean {
    doc /* infusion less than square bolus rate-tolerance detected during square bolus infusion */ }
  #Ghost attribute LOW_RESERVOIR : Boolean {
    doc /* reservoir contents, calculated, less than warning threshold */ }
  #Ghost attribute LONG_PAUSE : Boolean {
    doc /* long pause in user input:  what Clinician_Bolus_Authorizer's time-out finds */ }
  #Ghost attribute SECURITY_FAULT : Boolean {
    doc /* error during a security operation (2026-12-29) */ }
  #Ghost attribute FIRST_OF_THREE : Real {
    doc /* when (seconds) the clinician's start ended the alert-stop-start sequence before the last:
      * Alert_Sequence_Watcher's one_before (2026-12-29) */ }
  #Ghost attribute ALARM_INACTIVATION : Boolean {
    doc /* value held within control panel about whether alarms are inactivated */ }
  #Ghost attribute APP_CONNECTED : Boolean { doc /* control app is controlling this PCA pump */ }
  #Ghost attribute PRESCRIBED_BASAL_RATE : iPCA_Types::FlowRate {
    doc /* intended rate for basal infusion (quantity mlph) */ }
  #Ghost attribute PRESCRIBED_BOLUS_RATE : iPCA_Types::FlowRate {
    doc /* intended rate for bolus infusion (quantity mlph) */ }
  #Ghost attribute PRESCRIBED_KVO_RATE : iPCA_Types::FlowRate {
    doc /* intended rate for keep-vein-open infusion (quantity mlph) */ }
  #Ghost attribute PRESCRIBED_VTBI : iPCA_Types::DrugVolume {
    doc /* intended volume to be infused, myRx.vtbi in Prescription_Checker (quantity ml) */ }
  #Ghost attribute SQUARE_BOLUS_DURATION : Physical_Types::Minute {
    doc /* time for infusion of clinician-requested bolus (quantity min), Rate_Controller's
      * square_duration */ }
  #Ghost attribute XXXX : Boolean { doc /* dummy placeholder */ }
  #Ghost attribute BATTERY_VOLTAGE : Physical_Types::Voltage {
    doc /* battery voltage from the battery to the power system (BLESS quantity mV) */ }
  #Ghost attribute BATTERY_CURRENT : Physical_Types::Current {
    doc /* battery current from the battery to the power system (quantity uA) */ }
  #Ghost attribute REMAINING_BATTERY_TIME : Domain::DurationInSeconds {
    doc /* time left to run on battery backup, seconds (BLESS quantity min;  but Power_Control's
      * AXIOM_RBT makes it remaining_btty_time, seconds, and Remaining_Battery_Time a time) */ }
  #Ghost attribute NO_ALARM : Boolean;
  #Ghost attribute NO_WARNING : Boolean;
  #Ghost attribute SOFT_LIMIT : Boolean;
  #Ghost attribute INPUT_NEEDED : Boolean;
  #Ghost attribute DRUG_NOT_IN_LIBRARY : Boolean;
  #Ghost attribute HARD_LIMIT_VIOLATED : Boolean;
  #Ghost attribute PRIME_FAIL : Boolean;
  #Ghost attribute MINIMUM_TIME_BETWEEN_BOLUS : Physical_Types::Minute {
    doc /* (quantity min;  read by realOf in seconds) */ }
  #Ghost attribute PATIENT_BUTTON_REQUEST : Boolean;
  #Ghost attribute LAST_PATIENT_BOLUS : Instant { doc /* (time) */ }
  #Ghost attribute RxOKAY : Boolean {
    doc /* equivalent to Rx_APPROVED() in Prescription_Checker.i */ }
  #Ghost attribute PATIENT_BOLUS_RATE : iPCA_Types::FlowRate { doc /* (quantity mlph) */ }
  #Ghost attribute SQUARE_BOLUS_RATE : iPCA_Types::FlowRate { doc /* (quantity mlph) */ }
  #Ghost attribute BASAL_RATE : iPCA_Types::FlowRate { doc /* (quantity mlph) */ }
  #Ghost attribute LAST_ACTION_A : iPCA_Types::LastAction;
  #Ghost attribute CLINICIAN_APPROVED_SOFT_LIMIT : Boolean;
  #Ghost attribute MAX_DRUG_PER_HOUR : iPCA_Types::DrugVolume { doc /* (quantity ml) */ }
  #Ghost attribute DRUG_IN_LAST_HOUR : iPCA_Types::DrugVolume {
    doc /* the drug infused in the last hour, as Max_Drug_Per_Hour_Watcher last sampled it, at most
      * a second ago (2026-12-29) */ }
  #Ghost attribute NEW_EVENT_RECORD : iPCA_Types::EventRecord;
  #Ghost attribute DOOR_OPEN : Boolean {
    doc /* the reservoir door is open:  used by the ports' assertions, not declared in the
      * annex */ }
  #Ghost attribute POWER_VOLTAGE : Physical_Types::Voltage { doc /* (quantity V) */ }
  #Ghost attribute PATIENT_PRESCRIPTION : iPCA_Types::Prescription {
    doc /* prescription read from drug label */ }

  // assertions

  @Assert{n="NDF"; f="<< NDF : k~Nat : not (exists j~Nat that j < k and "+
    "I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = "+
    "I[[iPCA_Assertions::DRUG_CODE,now]]) >>";
    doc /* there is NO entry in the first k of the drug library having the drug code (BLESS
      * DRUG_LIBRARY[j].code, 0-based, is #(j + 1)) */}
  @Assert{n="ALERT_STOP_START"; f="<< ALERT_STOP_START : : seconds(now) - "+
    "realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <= "+
    "realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) >>";
    doc /* R5.5.0(18) alert-stop-start sequence, three in ten minutes, one of them ending now (the
      * clinician's start):  the first of them ended no longer ago than that (2026-12-29;  BLESS
      * false) */}
  @Assert{n="IMMEDIATE_ALARM"; f="<< IMMEDIATE_ALARM : : (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)^(-1) >>";
    doc /* alarm requiring immediate clinician attention */}
  @Assert{n="PROMPT_ALARM"; f="<< PROMPT_ALARM : : (ALERT_STOP_START() or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true or "+
    "I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true or "+
      "I[[iPCA_Assertions::PUMP_OVERHEATED,now]] "+
    "= true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true or "+
    "I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true)^(-1) >>";
    doc /* alarm requiring prompt clinician attention */}
  @Assert{n="DELAYED_ALARM"; f="<< DELAYED_ALARM : : (BTTY_BACKUP() or PS_FAIL() or "+
    "I[[iPCA_Assertions::SECURITY_FAULT,now]] = true or "+
    "I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true or LOW_BATTERY() or "+
    "I[[iPCA_Assertions::LONG_PAUSE,now]] = true or VOLTAGE_OOR() or "+
    "I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true or "+
    "I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true or "+
    "I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)^(-1) >>";
    doc /* warning requiring clinician attention, sometime */}
  @Assert{n="HW_FAIL"; f="<< HW_FAIL : : I[[iPCA_Assertions::POST_FAIL,now]] = true or "+
    "I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true or "+
    "I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::TM_FAIL,now]] = true or "+
    "BTTY_FAIL() or PS_FAIL() or VOLTAGE_OOR() >>";
    doc /* hardware-detected failure, processor and threads may not be functioning */}
  @Assert{n="INFUSION_CLASS"; f="<< INFUSION_CLASS : s~Anything : (s = StatusType::Stopped implies "+
    "realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) = 0) and (s = StatusType::Bolus implies "+
    "I[[iPCA_Assertions::XXXX,now]] = true) and (s = StatusType::Basal implies "+
    "I[[iPCA_Assertions::XXXX,now]] = true) and (s = StatusType::KVO implies "+
    "I[[iPCA_Assertions::XXXX,now]] = true) and (s = StatusType::Square_Bolus implies "+
    "I[[iPCA_Assertions::XXXX,now]] = true) >>";
    doc /* alarm type sent to network manager:  BLESS's enumeration-predicate mapping (s~status +=>
      * Stopped -> ..., ...), each literal implying its predicate */}
  @Assert{k=AssertKind::value; n="ALARM_TYPE"; f="<< ALARM_TYPE : returns AlarmType := if I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true then "+
    "AlarmType::Pump_Overheated else if BTTY_FAIL() then AlarmType::Defective_Battery else if "+
    "LOW_BATTERY() then AlarmType::Low_Battery else if I[[iPCA_Assertions::POST_FAIL,now]] = true "+
    "then AlarmType::POST_Failure else if I[[iPCA_Assertions::AIR_IN_LINE,now]] = true then "+
    "AlarmType::Air_In_Line else if I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true then "+
    "AlarmType::upstream_occlusion else if I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true "+
    "then AlarmType::downstream_occlusion else if I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = "+
      "true "+
    "then AlarmType::Empty_Reservoir else if I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true "+
    "then AlarmType::basal_overinfusion else if I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = "+
    "true then AlarmType::bolus_overinfusion else if "+
      "I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] "+
    "= true then AlarmType::square_bolus_overinfusion else if PS_FAIL() then "+
    "AlarmType::Power_Supply_Failure else if ALERT_STOP_START() then AlarmType::Alert_Stop_Start "+
    "else if I[[iPCA_Assertions::DOOR_OPEN,now]] = true then AlarmType::Open_Door else "+
    "AlarmType::No_Alarm >>";
    doc /* the meaning of each alarm type:  BLESS's enumeration-predicate mapping (a~alarms +=>
      * Pump_Overheated -> PUMP_OVERHEATED, ...), the first literal whose predicate holds; No_Alarm
      * (NO_ALARM) last.  BLESS also had RAM_FAIL, ROM_FAIL, CPU_FAIL and TM_FAIL here, each with an
      * alarm type of its own, removed 2026-12-30:  for them hardware halts the pump, lights the
      * failure LED and logs the fault, with no alarm, as threads can't be assumed to be operating
      * (R6.4.0(6)).  They are still conditions of HW_FAIL and STOP_PUMP:  the pump stops for
      * them all the same */}
  @Assert{k=AssertKind::value; n="WARNING_TYPE"; f="<< WARNING_TYPE : returns WarningType := if I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true "+
    "or I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true "+
    "then WarningType::at_max_drug_per_hour else if I[[iPCA_Assertions::SOFT_LIMIT,now]] = true "+
    "then WarningType::Soft_Limit else if I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true then "+
    "WarningType::Low_Reservoir else if I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true "+
      "then "+
    "WarningType::basal_underinfusion else if I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = "+
      "true "+
    "then WarningType::bolus_underinfusion else if "+
      "I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] "+
    "= true then WarningType::square_bolus_underinfusion else if "+
    "I[[iPCA_Assertions::INPUT_NEEDED,now]] = true then WarningType::Input_Needed else if "+
    "I[[iPCA_Assertions::LONG_PAUSE,now]] = true then WarningType::Long_Pause else if "+
    "I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true then WarningType::drug_not_in_library "+
    "else if I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true then "+
    "WarningType::hard_limit_violated else if VOLTAGE_OOR() then WarningType::voltage_oor else if "+
    "I[[iPCA_Assertions::PRIME_FAIL,now]] = true then WarningType::Priming_Failure else if "+
    "BTTY_BACKUP() then WarningType::Battery_Backup else if "+
    "I[[iPCA_Assertions::SECURITY_FAULT,now]] = true then WarningType::Security_Fault else "+
    "WarningType::No_Warning >>";
    doc /* the meaning of each warning type, as ALARM_TYPE's */}
  @Assert{n="STOP_PUMP"; f="<< STOP_PUMP : : I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or "+
    "(BTTY_FAIL() and VOLTAGE_OOR()) or ALERT_STOP_START() or "+
    "I[[iPCA_Assertions::TM_FAIL,now]] = true or I[[iPCA_Assertions::RAM_FAIL,now]] = true or "+
    "I[[iPCA_Assertions::ROM_FAIL,now]] = true or I[[iPCA_Assertions::CPU_FAIL,now]] = true or "+
    "I[[iPCA_Assertions::AIR_IN_LINE,now]] = true or "+
    "I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or "+
    "I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true or "+
    "I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";
    doc /* conditions for stopping the pump;  RAM, ROM and CPU failures added (not in BLESS,
      * 2026-12-08), runtime hardware failures on which Error_Detector halts;  not POST_FAIL,
      * a power-on self-test failure, before any pumping;  a battery failure only with the power
      * supply out of range too (R5.4.1(3), 2026-12-29;  BLESS the battery's alone) */}
  @Assert{n="PUMP_KVO"; f="<< PUMP_KVO : : I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true or "+
    "I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true or LOW_BATTERY() or "+
    "I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true or "+
    "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";
    doc /* conditions for pumping at KVO rate;  the last two, of R5.4.1(2)'s table, not in BLESS
      * (2026-12-29) */}
  @Assert{n="PATIENT_REQUEST_NOT_TOO_SOON"; f="<< PATIENT_REQUEST_NOT_TOO_SOON : x~Instant : I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = "+
    "true and not (exists t~Instant that seconds(x) - "+
    "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < "+
    "seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)) >>";
    doc /* the patient requested a bolus at x, and none was allowed in the minimum time between
      * boluses before it (a duration, in seconds;  BLESS's open interval ,,);  it calls itself,
      * so it states a primitive */}
  @Assert{n="PATIENT_REQUEST_TOO_SOON"; f="<< PATIENT_REQUEST_TOO_SOON : x~Instant : I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = "+
    "true and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,x]]) and "+
    "seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <= "+
    "seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,x]]) >>";}
  @Assert{n="HALT"; f="<< HALT : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn >>";
    doc /* pump at 0 if stop button, or safety architecture says, or done priming */}
  @Assert{n="KVO_RATE"; f="<< KVO_RATE : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice >>";
    doc /* pump at KVO rate when commanded, some alarms, or exceeded hourly limit */}
  @Assert{n="PB_RATE"; f="<< PB_RATE : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton >>";
    doc /* patient button pressed, and allowed */}
  @Assert{n="CCB_RATE"; f="<< CCB_RATE : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus >>";
    doc /* clinician-commanded bolus start or resumption after patient bolus */}
  @Assert{n="PRIME_RATE"; f="<< PRIME_RATE : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming >>";
    doc /* priming pump */}
  @Assert{n="BASAL_RATE_A"; f="<< BASAL_RATE_A : : I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartButton or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeBasal or "+
    "I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SquareBolusDone >>";
    doc /* regular infusion */}
  @Assert{k=AssertKind::value; n="PATIENT_BOLUS_FLOW"; f="<< PATIENT_BOLUS_FLOW : returns Real := "+
    "if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) "+
    "<= realOf(I[[iPCA_Properties::Max_Rate,now]]) "+
    "then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) "+
    "else realOf(I[[iPCA_Properties::Max_Rate,now]]) >>";
    doc /* R4.2.0(2):  the patient's bolus rate in addition to the basal rate, but no more than the
      * pump's maximum (2026-12-29) */}
  @Assert{k=AssertKind::value; n="CLINICIAN_BOLUS_FLOW"; f="<< CLINICIAN_BOLUS_FLOW : returns Real := "+
    "if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) / realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + "+
    "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]]) "+
    "then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) / realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + "+
    "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]) >>";
    doc /* R4.3.0(2):  the volume to be infused over the clinician's bolus's duration, in addition to
      * the basal rate, but no more than the pump's maximum (2026-12-29) */}
  @Assert{n="BOLUS_DURATION_IN_LIMITS"; f="<< BOLUS_DURATION_IN_LIMITS : : "+
    "realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0 and "+
    "realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >= "+
    "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) and "+
    "realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <= "+
    "realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) >>";
    doc /* R4.3.0(5), (6):  the clinician's bolus's duration is at least the minimum time between a
      * patient's boluses, and at most 6 hours (2026-12-29) */}
  @Assert{k=AssertKind::value; n="PUMP_RATE"; f="<< PUMP_RATE : returns Real := if HALT() then 0 else if KVO_RATE() then "+
    "realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if PB_RATE() then "+
    "PATIENT_BOLUS_FLOW() else if CCB_RATE() then CLINICIAN_BOLUS_FLOW() else if PRIME_RATE() then "+
    "realOf(I[[iPCA_Properties::Prime_Rate,now]]) else "+
      "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) "+
    ">>";
    doc /* the infusion flow rate:  0 after stop pump completely (from safety architecture),
      * clinician pressed stop button;  KVO rate after KVO rate command, exceeded max drug per hour,
      * some alarms;  the bolus's rate and the basal rate, up to the pump's maximum, during
      * patient-requested and clinician-commanded infusion;  priming rate during pump priming;  basal rate otherwise
      * (BLESS's last case, BASAL_RATE_A(), is the else).  LAST_ACTION_A is la within
      * Rate_Controller */}
  @Assert{k=AssertKind::value; n="PUMPING_MODE"; f="<< PUMPING_MODE : returns PumpingMode := "+
    "if HALT() then PumpingMode::Off else if KVO_RATE() then PumpingMode::KVO "+
    "else if PB_RATE() then PumpingMode::Patient_Bolus "+
    "else if CCB_RATE() then PumpingMode::Clinician_Bolus "+
    "else if PRIME_RATE() then PumpingMode::Priming else PumpingMode::Basal >>";
    doc /* why the pump pumps at PUMP_RATE(), case by case (2026-12-29) */}
  @Assert{n="LAST_A"; f="<< LAST_A : : 0 = 1 >>";
    doc /* BLESS false */}
  @Assert{n="DRUG_RECORD_HAS_CODE"; f="<< DRUG_RECORD_HAS_CODE : d~Occurrence, drugRecord~AFeature, drugCode~Anything : "+
    "I[[d::drugRecord::code,now]] = drugCode >>";
    doc /* the drug record has the drug code:  BLESS's drugRecord~drug_record, a value, is a feature
      * drugRecord of d here, as a value's field has no counterpart in the formula language */}
  @Assert{n="LOW_BATTERY"; f="<< LOW_BATTERY : : realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < "+
    "realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) >>";}
  @Assert{n="BTTY_FAIL"; f="<< BTTY_FAIL : : realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < "+
    "realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) >>";}
  @Assert{n="PS_FAIL"; f="<< PS_FAIL : : realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < "+
    "realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) >>";
    doc /* the power supply failed (RA(5);  a ghost Boolean until 2026-12-29) */}
  @Assert{n="BTTY_BACKUP"; f="<< BTTY_BACKUP : : realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) "+
    "> 0 >>";
    doc /* the battery supplies the pump (RA(6);  a ghost Boolean until 2026-12-29) */}
  @Assert{n="VOLTAGE_OOR"; f="<< VOLTAGE_OOR : : realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < "+
    "realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or "+
    "realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > "+
    "realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) >>";}
  @Assert{k=AssertKind::value; n="DLS"; f="<< DLS : returns Nat := valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>";}
  @Assert{n="PATIENT_AT_MAX_DRUG_PER_HOUR"; f="<< PATIENT_AT_MAX_DRUG_PER_HOUR : : TOTAL_DRUG_IN_LAST_HOUR() >= "+
    "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";
    doc /* the total drug in previous hour is at (or above) its limit */}
  @Assert{n="PATIENT_NEAR_MAX_DRUG_PER_HOUR"; f="<< PATIENT_NEAR_MAX_DRUG_PER_HOUR : : TOTAL_DRUG_IN_LAST_HOUR() >= "+
    "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) * "+
    "realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) >>";
    doc /* the total drug in previous hour is at least 95% of its limit */}
  @Assert{n="BOLUS_PASSES_MAX_DRUG_PER_HOUR"; f="<< BOLUS_PASSES_MAX_DRUG_PER_HOUR : : "+
    "realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) + "+
    "realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) > "+
    "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";
    doc /* a bolus started now would take the drug infused in an hour past its limit (R4.2.0(5),
      * 2026-12-29) */}
  @Assert{k=AssertKind::value; n="TOTAL_DRUG_IN_LAST_HOUR"; f="<< TOTAL_DRUG_IN_LAST_HOUR : returns Real := (sumof i~Nat in 1 .. "+
    "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that "+
    "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) >>";
    doc /* sum of delivered infusion rate for each second in previous hour, a volume:  this assumes
      * that the Period of the thread is 1 s, so there are 3600 samples in an hour; INFUSION_RATE is
      * read in m^3/s, so each second's is INFUSION_RATE * 1 s, that many m^3 (BLESS's
      * INFUSION_RATE^(-i) * 1.0 s) */}

  #Ghost attribute UPSTREAM_FLOW_RATE : iPCA_Types::FlowRate {
    doc /* the flow the upstream monitor measures, from the reservoir (2026-12-30) */ }
}
