//iPCA_Operation_Threads.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Operation_Threads.aadl
package iPCA_Operation_Threads {
  doc
  /*
   * iPCA_Operation_Threads.aadl
   * holds threads for PCA_Operation::Operation_Thread_Group.i
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import SequenceFunctions::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;
  //flag renames data BLESS_Types::Boolean;

  //  Base_Types,
  //  iPCA_Security,
  //  iPCA_Feature_Groups,
  //detects when the maximum drug allowed per hour is reached
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Max_Drug_Per_Hour_Watcher :> Thread {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    port near_max_drug_per_hour : BLESS_Types::BooleanEventPort {
      doc /* near maximum drug infused in any hour */
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>";}
    }
    port at_max_drug_per_hour : BLESS_Types::BooleanEventPort {
      doc /* at maximum drug infused in any hour */
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_AT_MAX_DRUG_PER_HOUR() >>";}
    }
    port drug_in_last_hour : iPCA_Types::DrugVolumePort {
      doc /* drug infused in the last hour, to this second (2026-12-29) */
      @Assert{k=AssertKind::value; f="<< drug_in_last_hourValue : := "+
        "realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) >>";}
      @Assert{k=AssertKind::guaranty; f="<< realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = "+
        "(sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that "+
        "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s)) >>";
        doc /* the total of the last hour's samples, the latest at this dispatch */}
    }
    port infusion_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* rate to pump */
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
    }
    port max_drug_per_hour : iPCA_Types::'~DrugVolumePort' {
      doc /* prescribed maximum hourly limit on drug infusion */
      @Assert{k=AssertKind::value; f="<< max_drug_per_hourValue : := "+
        "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";}
    }
    //maximum drug infused in any hour
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Periodic);
    attribute :>> Period = props.Service_Thread_Period;
    attribute period_s : Domain::DurationInSeconds = props.Service_Thread_Period_s {
      doc /* Period, in seconds */ }  //update outputs every 1s
  }

  #whitebox part def 'Max_Drug_Per_Hour_Watcher.i' :> Max_Drug_Per_Hour_Watcher {
    doc
    /*
     * The watcher keeps the infusion rate at each second of the last hour, and their total.  Each
     * second it tells the rate controller and the alarm thread when the drug infused in the last
     * hour is at its limit (iPCA_Assertions' PATIENT_AT_MAX_DRUG_PER_HOUR), and when it is near
     * it.
     *
     * The AADL has no BLESS annex for it (an exercise for the reader);  this one is SFS's
     * (2026-12-28), after PO-SA's SpO2 moving average:
     *   - it is dispatched each second (Period), and watches from the first:  nothing is infused
     *     before operation starts, so an hour not yet over is one whose earlier rates were 0
     *     (NONE_BEFORE), and it need not wait for its window to fill;
     *   - at a dispatch it first compares, then adds the rate now:  TOTAL_DRUG_IN_LAST_HOUR's
     *     samples are those 1 to 3600 periods ago;
     *   - it sends at each second the limit is reached, not only when it is first reached:  a
     *     receiver may take it up at any of them.  It never sends false:  the ports' guaranties
     *     are of every event, and a receiver on an event port (Rate_Controller) sees no value;
     *   - it puts out the new total each second, for Patient_Bolus_Checker to tell whether a bolus
     *     would pass the limit before it is started (2026-12-29);
     *   - AADL's Hybrid dispatch protocol is Periodic here:  it has no in event port, so its
     *     period is its only dispatch, and its inputs are frozen at it.
     * d in its assertions is how many periods ago the latest sample was taken:  1 from the
     * dispatch until this second's is added, 0 after.
     */
    //annex EMV2 (error model, 27 lines) omitted:  AADL++ has no error model annex
    //end of EMV2

    @Assert{n="HOLD"; f="<< HOLD : n,d~Nat : forall s~Nat are s < n implies "+
      "realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) = "+
      "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + d)) >>";
      doc /* the n latest samples are kept, the latest first */}
    @Assert{n="NONE_BEFORE"; f="<< NONE_BEFORE : n,d~Nat : "+
      "n < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) implies "+
      "(forall s~Nat are n <= s implies "+
      "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + d)) = 0) >>";
      doc /* until there are samples of a whole hour, nothing was infused before the first */}
    @Assert{n="TOTAL"; f="<< TOTAL : d~Nat : realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = "+
      "(sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that "+
      "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + d))) >>";
      doc /* the total is that of the last hour's samples */}
    @Assert{n="WINDOW"; f="<< WINDOW : d~Nat : "+
      "HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), d) and "+
      "NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), d) and TOTAL(d) and "+
      "valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= "+
      "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";
      doc /* the last hour's samples, the latest d periods ago */}
    @Assert{k=AssertKind::invariant; n="LAST_HOUR"; f="<< LAST_HOUR : : WINDOW(0) >>";
      doc /* between dispatches, the samples are the last hour's up to the last dispatch */}
    @Assert{k=AssertKind::'assume'; n="SAMPLED"; f="<< SAMPLED : : "+
      "realOf(I[[infusion_flow_rate::itm::value,now]]) = "+
      "(realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0 >>";
      doc /* the rate it reads, frozen at its dispatch, is the rate infused then:  the mechanical
        * pump's contract, that it infuses at the rate it is given */}
    @Assert{k=AssertKind::'assume'; n="STEADY_LIMIT"; f="<< STEADY_LIMIT : : "+
      "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) = "+
      "(realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0 >>";
      doc /* the prescribed limit does not change between a dispatch and what it sends */}

    @Assert{k=AssertKind::'assume'; n="IN_LAST_HOUR"; f="<< IN_LAST_HOUR : : "+
      "realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = "+
      "realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>";
      doc /* what the ghost DRUG_IN_LAST_HOUR is:  total */}
    @Assert{k=AssertKind::'assume'; n="MAX_DOSE"; f="<< MAX_DOSE : : PATIENT_AT_MAX_DRUG_PER_HOUR() "+
      "implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true >>";
      doc /* what the ghost MAX_DOSE_INFUSED is, which Alarm_Thread assumes when told:  the drug in
        * the last hour is at its limit (2027-01-01) */}

    attribute samples : iPCA_Types::FlowRate[0..3600] ordered nonunique {
      doc /* the infusion rate at each second of the last hour, the latest first */ }
    attribute num_samples : Natural := 0 { doc /* how many, until there are an hour's */ }
    attribute total : iPCA_Types::DrugVolume := 0.0 [SI::mL] {
      doc /* the drug infused in the last hour:  each second's rate, for 1 s */ }

    state Max_Drug_Per_Hour_WatcherStates : StateMachine {
      state powerOn : InitialState {
        @Assert{k=AssertKind::stateAssertion;
          f="<< I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 0 and "+
            "realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = 0 and "+
            "(forall s~Nat are (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s) = 0) >>";
          doc /* nothing is infused before operation starts */} }
      state watching : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< LAST_HOUR() >>";} }
      state check_max : ExecutionState {
        @Assert{k=AssertKind::stateAssertion; f="<< WINDOW(1) >>";} }
      state check_near : ExecutionState {
        @Assert{k=AssertKind::stateAssertion; f="<< WINDOW(1) >>";} }
      state sample : ExecutionState {
        @Assert{k=AssertKind::stateAssertion; f="<< WINDOW(1) >>";} }

      // powerOn, the InitialState, is entered at start

      transition begin : Transition
        first powerOn
        then watching;

      transition each_second : DispatchTransition
        first watching
        if Elapsed(transitionLinkSource, period_s)
        then check_max;

      transition at_max : Transition  // too much juice
        first check_max
        if total >= max_drug_per_hour.itm.value
        do action {
          first start;
          then assign at_max_drug_per_hour.itm.value := true {
            @Assert{k=AssertKind::post;
              f="<< WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >>";} }
          then send at_max_drug_per_hour.itm via at_max_drug_per_hour;
          then done;
        }
        then check_near;

      transition below_max : Transition
        first check_max
        if total < max_drug_per_hour.itm.value
        then check_near;

      transition near_max : Transition
        first check_near
        if total >=
          max_drug_per_hour.itm.value * props.Near_Max_Drug_Per_Hour_Factor
        do action {
          first start;
          then assign near_max_drug_per_hour.itm.value := true {
            @Assert{k=AssertKind::post;
              f="<< WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>";} }
          then send near_max_drug_per_hour.itm via near_max_drug_per_hour;
          then done;
        }
        then sample;

      transition below_near : Transition
        first check_near
        if total <
          max_drug_per_hour.itm.value * props.Near_Max_Drug_Per_Hour_Factor
        then sample;

      transition fill : Transition  // not yet an hour of samples:  add this second's
        first sample
        if num_samples < props.Samples_Per_Hour
        do action {
          first start;
          then assign total := total + infusion_flow_rate.itm.value * 1 [SI::s] {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";} }
          then assign drug_in_last_hour.itm.value := total {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and "+
                "realOf(I[[drug_in_last_hour::itm::value,now]]) = "+
                "realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>";} }
          then send drug_in_last_hour.itm via drug_in_last_hour {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";} }
          then assign samples := (infusion_flow_rate.itm.value, samples) {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1, 0) and "+
                "NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";} }
          then assign num_samples := num_samples + 1;
          then done;
        }
        then watching;

      transition slide : Transition  // an hour of samples:  this second's in, the oldest out
        first sample
        if num_samples == props.Samples_Per_Hour
        do action {
          first start;
          then assign total := total + infusion_flow_rate.itm.value * 1 [SI::s] - samples#(num_samples) * 1 [SI::s] {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";} }
          then assign drug_in_last_hour.itm.value := total {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) and "+
                "realOf(I[[drug_in_last_hour::itm::value,now]]) = "+
                "realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>";} }
          then send drug_in_last_hour.itm via drug_in_last_hour {
            @Assert{k=AssertKind::post;
              f="<< HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and "+
                "TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = "+
                "valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>";} }
          then assign samples := (infusion_flow_rate.itm.value,
            subsequence(samples, 1, (num_samples - 1) as Positive));
          then done;
        }
        then watching;
    }
  }

  //rate control is the most important function, and the trickiest to specify
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Rate_Controller :> Thread {
    doc
    /*
     * The rate controller sets the infusion flow rate:  0 after the safety architecture's
     * stop, the stop button or the end of priming or flushing;  the KVO rate on command, for some alarms or
     * when the maximum drug per hour is exceeded;  the patient bolus rate during a patient
     * button bolus;  the vtbi over the chosen duration during a clinician-commanded bolus;  the
     * prime rate while priming or flushing;  otherwise the basal rate (iPCA_Assertions' PUMP_RATE).  A
     * bolus is infused in addition to the basal rate, but at no more than the pump's maximum
     * (R4.2.0(2), R4.3.0(2)).
     *
     * Changes from Rate_Controller.i's BLESS annex:
     *   - the state machine is in the implementation, where the AADL has the annex (2026-12-18),
     *     its variables the thread type's attributes;  BLESS's assertions HALT, KVO_RATE, ...
     *     (iPCA_Assertions, over the ghost LAST_ACTION_A) are stated over the variable la itself,
     *     which AXIOM_LA (la = LAST_ACTION_A) made the same;  PATIENT_BOLUS_RATE,
     *     SQUARE_BOLUS_RATE, BASAL_RATE and PRESCRIBED_VTBI are #Ghost attributes bound to the in
     *     ports' values;  RxOKAY is iPCA_Assertions' ghost;
     *   - pb_duration is a duration, vtbi / rate, as BLESS's units made it (ml / mlph);
     *   - a transition from several states (alarm_halt, alarm_kvo) is one transition from each,
     *     named <name>_<state>;  a dispatch on "p or q" (prd, alarm_halt) is one transition for
     *     each, named <name>_<p>, as each takes its own event (accept via p);  a dispatch on an
     *     event port takes the event first, accept AadlEvent via p;
     *   - "on dispatch p" is Arrived(p), "timeout (p) d" is Timeout(p, d), d in seconds;
     *   - an output to a data port (infusion_flow_rate!(e)) assigns its item's value, then
     *     sends it, send infusion_flow_rate.itm via infusion_flow_rate (2026-12-08:  the port's
     *     value and guaranties are checked at the send, ReduceAtomic's SendDataPort);
     *   - initial state PowerOn is powerOn, as SFS names an initial state;  tla (time of last
     *     action), which the annex never assigns, is when the clinician's bolus last began or
     *     resumed (2026-12-29);
     *   - the outlines keep what the next state's assertion needs:  AXIOM_LA() is the
     *     variable itself, and PATIENT_REQUEST_NOT_TOO_SOON(now), the port's assumption, is
     *     left out of patient_button's and pb_square's;
     *   - the ports' BLESS assertions and values call iPCA_Assertions' (global, as BLESS's
     *     are):  PATIENT_REQUEST_NOT_TOO_SOON(now), PATIENT_AT_MAX_DRUG_PER_HOUR().
     *   - the stop button stops infusion (R5.5.0(6), 2026-12-28), which no transition of the annex
     *     did:  Boss_Thread, which handles the button, sends halt_infusion, and stop_<state>, from
     *     each state that infuses, halts.  From WaitForStart Boss_Thread's begin_infusion, on
     *     'start', resumes at the basal rate (R5.5.0(22)), a bolus being abandoned;  but not from
     *     PumpingSuspended, after a stop at the KVO rate, which was for an alarm or warning, or an
     *     alarm that stops the pump, while stopped (alarm_halt_WaitForStart_<p>):  stop, then
     *     start, does not get round it.
     *   - a KVO rate commanded over the network (UC4) is told from an alarm's (2026-12-28), which
     *     the annex took on the same port:  network_kvo_<state> leads to PumpNetworkKVORate, last
     *     action KVOcommand, which the annex named but never set.  From there 'start' resumes at the
     *     basal rate (resume_network_kvo, UC5), a bolus being abandoned, and stop waits for
     *     'start';  an alarm or warning leads where it does from the states that infuse, to
     *     PumpKVORate or PumpingSuspended, from which 'start' does not resume.
     *   - Pumping_Mode, which no transition of the annex sends, is sent after each
     *     infusion_flow_rate (2026-12-29), so Flow_Rate_Checker can tell a bolus from the basal
     *     rate.
     *   - the clinician's bolus takes the duration the clinician chose (2026-12-29), which the annex
     *     never read:  choose_duration records it, at the basal rate, and it holds until another is
     *     chosen;  until one is, it is vtbi / square_bolus_rate, the prescription's typical rate, as
     *     in the annex.  A request is checked first (CheckDuration):  with a duration outside
     *     BOLUS_DURATION_IN_LIMITS() (R4.3.0(5), (6)) the bolus is refused, infusion goes on at the
     *     basal rate, and bolus_refused tells the control panel.
     *   - the clinician's bolus ends when it has been infused for its duration (2026-12-29):
     *     square_remaining is what is left of it on entering PumpCCBRate, Elapsed(...) its end, and
     *     pb_square, which suspends it for a patient's bolus, takes off the time since tla.  The
     *     annex's timeout (cp_clinician_request_bolus) square_duration counted the patient's bolus too, cutting
     *     the clinician's short, and was never seen, so the bolus never ended, if it fell within the patient's.
     *     Its volume is the vtbi, and its duration must not be changed during it (2027-01-02;  VolumeDelivered.lean).
     *   - an alarm's KVO rate commanded while stopped (alarm_kvo_WaitForStart) leaves the pump
     *     stopped, and 'start' does not resume;  and an alarm is heard while priming, which it
     *     stops, and at an alarm's KVO rate (alarm_halt_PumpKVORate_<p>;  2026-12-29).  A KVO rate
     *     commanded over the network while stopped changes nothing:  'start', the clinician's
     *     decision (UC5), resumes at the basal rate.
     *   - flushing (UC8, 2026-12-29):  on begin_flushing, only from WaitForStart or PumpingSuspended,
     *     stopped, the pump runs at the prime rate until end_flushing, or an alarm that stops it.
     *     Its last actions are priming's, StartPriming and EndPriming, and so is its Pumping_Mode:
     *     it pumps as priming does, and Flow_Rate_Checker checks neither.  An alarm's or a warning's
     *     KVO rate does nothing:  the needle is out, so there is no vein to keep open.  It ends in
     *     PumpingSuspended, from which there is only flushing again, so no 'start' infuses the
     *     flushing liquid (Flushing.lean).
     *   - in ports pause_infusion, resume_infusion and network_stop_pump, which no transition read,
     *     are removed (2026-12-29).
     *   - from power on until the pump is primed it puts out rate 0 and mode Off (go, 2027-01-02).  The
     *     annex put out neither until priming, though Flow_Rate_Checker compares both every 5 ms, and
     *     Alarm_Thread reads the mode when the door is opened, as it is to insert the vial.  The last
     *     action is then PowerOn, for which HALT() holds, as it does in every state before Priming.
     * A formula writes an enumeration literal as SysML names it, LastAction::StartPriming (or
     * iPCA_Types::LastAction::StartPriming;  Lean SFS.enumItem).
     */
    @Assert{n="HALT"; f="<< HALT : : I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or "+
      "I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = "+
        "LastAction::EndPriming or I[[Rate_Controller::la,now]] = LastAction::PowerOn >>";
      doc /* pump at 0 if stop button, or safety architecture says, or done priming, or not yet primed */}
    @Assert{n="KVO_RATE"; f="<< KVO_RATE : : I[[Rate_Controller::la,now]] = LastAction::KVOcommand or "+
      "I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = "+
        "LastAction::TooMuchJuice >>";
      doc /* pump at KVO rate when commanded, some alarms, or exceeded hourly limit */}
    @Assert{n="PB_RATE"; f="<< PB_RATE : : I[[Rate_Controller::la,now]] = LastAction::PatientButton >>";
      doc /* patient button pressed, and allowed */}
    @Assert{n="CCB_RATE"; f="<< CCB_RATE : : I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus or "+
      "I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus >>";
      doc /* clinician-commanded bolus start or resumption after patient bolus */}
    @Assert{n="PRIME_RATE"; f="<< PRIME_RATE : : I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";
      doc /* priming pump, or flushing it */}
    @Assert{n="BASAL_RATE_A"; f="<< BASAL_RATE_A : : I[[Rate_Controller::la,now]] = LastAction::StartButton or "+
      "I[[Rate_Controller::la,now]] = LastAction::ResumeBasal or I[[Rate_Controller::la,now]] = "+
        "LastAction::SquareBolusDone >>";
      doc /* regular infusion */}
    @Assert{k=AssertKind::value; n="PATIENT_BOLUS_FLOW"; f="<< PATIENT_BOLUS_FLOW : returns Real := "+
      "if realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[Rate_Controller::BASAL_RATE,now]]) "+
      "<= realOf(I[[iPCA_Properties::Max_Rate,now]]) "+
      "then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[Rate_Controller::BASAL_RATE,now]]) "+
      "else realOf(I[[iPCA_Properties::Max_Rate,now]]) >>";
      doc /* R4.2.0(2):  the patient's bolus rate in addition to the basal rate, but no more than the
        * pump's maximum (2026-12-29).  At the maximum the bolus is short by the basal rate's
        * excess for its duration, as pb_duration is still vtbi / patient_bolus_rate */}
    @Assert{k=AssertKind::value; n="CLINICIAN_BOLUS_FLOW"; f="<< CLINICIAN_BOLUS_FLOW : returns Real := "+
      "if realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::square_duration,now]]) + "+
      "realOf(I[[Rate_Controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]]) "+
      "then realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::square_duration,now]]) + "+
      "realOf(I[[Rate_Controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]) >>";
      doc /* R4.3.0(2):  the vtbi over the chosen duration, in addition to the basal rate, but no more
        * than the pump's maximum (2026-12-29) */}
    @Assert{k=AssertKind::value; n="PUMP_RATE"; f="<< PUMP_RATE : returns Real := "+
      "if HALT() then 0 else if KVO_RATE() then realOf(I[[iPCA_Properties::KVO_Rate,now]]) "+
      "else if PB_RATE() then PATIENT_BOLUS_FLOW() else if CCB_RATE() then CLINICIAN_BOLUS_FLOW() "+
      "else if PRIME_RATE() then realOf(I[[iPCA_Properties::Prime_Rate,now]]) "+
      "else realOf(I[[Rate_Controller::BASAL_RATE,now]]) >>";
      doc /* the infusion flow rate the last action calls for (iPCA_Assertions' PUMP_RATE);
        * BLESS's last case, BASAL_RATE_A(), is the else */}
    @Assert{n="RATE_OUT"; f="<< RATE_OUT : : realOf(I[[infusion_flow_rate::itm::value,now]]) = "+
      "PUMP_RATE() >>";
      doc /* the infusion flow rate put out is the one the last action calls for (2026-12-08):
        * what each assignment to infusion_flow_rate establishes, and its send puts out */}
    @Assert{k=AssertKind::value; n="PUMPING_MODE"; f="<< PUMPING_MODE : returns PumpingMode := "+
      "if HALT() then PumpingMode::Off else if KVO_RATE() then PumpingMode::KVO "+
      "else if PB_RATE() then PumpingMode::Patient_Bolus "+
      "else if CCB_RATE() then PumpingMode::Clinician_Bolus "+
      "else if PRIME_RATE() then PumpingMode::Priming else PumpingMode::Basal >>";
      doc /* the pumping mode of the last action, case by case as PUMP_RATE (iPCA_Assertions'
        * PUMPING_MODE;  2026-12-29) */}
    @Assert{n="MODE_OUT"; f="<< MODE_OUT : : I[[Pumping_Mode::itm::value,now]] = "+
      "PUMPING_MODE() >>";
      doc /* the pumping mode put out is the last action's (2026-12-29) */}
    @Assert{n="RxOKAY"; f="<< RxOKAY : : I[[iPCA_Assertions::RxOKAY,now]] = true >>";
      doc /* the prescription was approved (iPCA_Assertions' ghost RxOKAY) */}
    @Assert{n="PB_DURATION_A"; f="<< PB_DURATION_A : : realOf(I[[Rate_Controller::pb_duration,now]]) = "+
      "realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / "+
        "realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]) >>";
      doc /* patient button duration = vtbi / patient_bolus_rate, in seconds */}

    //pump control
    port infusion_flow_rate : iPCA_Types::FlowRatePort {
      doc /* rate to pump */
      @Assert{k=AssertKind::value; f="<< infusion_flow_rateValue : := PUMP_RATE() >>";}
    }
    //pump mode
    port Pumping_Mode : iPCA_Types::PumpingModePort {
      doc /* why it pumps at the rate it does, for Flow_Rate_Checker (2026-12-29) */
      @Assert{k=AssertKind::value; f="<< Pumping_ModeValue : := PUMPING_MODE() >>";}
    }
    //status (what rate being pumped)
    port system_status : iPCA_Types::StatusTypeEventPort;
    //from boss thread
    port begin_infusion : '~EventPort' {
      doc /* the prescription approved for infusion */
      @Assert{k=AssertKind::'assume'; f="<< RxOKAY() >>";}
    }
    port begin_priming : '~EventPort' { doc /* clinician pressed "prime" button */ }
    port end_priming : '~EventPort' { doc /* clinician pressed "off" button */ }
    port begin_flushing : '~EventPort' { doc /* clinician pressed "flush" button (2026-12-29) */ }
    port end_flushing : '~EventPort' { doc /* clinician pressed "stop" button while flushing (2026-12-29) */ }
    port halt_infusion : '~EventPort' { doc /* clinician pressed "stop" button */ }
    //from prescription checker
    port square_bolus_rate : iPCA_Types::'~FlowRatePort' {
      @Assert{k=AssertKind::value; f="<< square_bolus_rateValue : := "+
        "realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>";}
    }
    port patient_bolus_rate : iPCA_Types::'~FlowRatePort' {
      @Assert{k=AssertKind::value; f="<< patient_bolus_rateValue : := "+
        "realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>";}
    }
    port basal_rate : iPCA_Types::'~FlowRatePort' {
      @Assert{k=AssertKind::value; f="<< basal_rateValue : := "+
        "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) >>";}
    }
    port vtbi : iPCA_Types::'~DrugVolumePort' {
      @Assert{k=AssertKind::value; f="<< vtbiValue : := "+
        "realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>";}
    }
    port minimum_time_between_bolus : Physical_Types::'~MinutePort' {
      doc /* the shortest duration of a clinician's bolus (R4.3.0(6);  2026-12-29) */
      @Assert{k=AssertKind::value; f="<< minimum_time_between_bolusValue : := "+
        "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
    }
    //from safety
    port hw_detected_failure : '~EventPort';
    port stop_pumping_completely : '~EventPort' { doc /* stop the pump */ }
    port pump_at_KVO_rate : '~EventPort' { doc /* keep vein open, for an alarm or warning */ }
    port alarm : iPCA_Types::'~AlarmTypeEventPort' { doc /* alarm indication */ }
    port warning : iPCA_Types::'~WarningTypeEventPort' { doc /* warning indication */ }
    //actions
    port patient_request_not_too_soon : '~EventPort' {
      doc /* patient pressed bolus button not too soon */
      @Assert{k=AssertKind::'assume';
        f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";}
    }
    //reservoir
    port door_open : BLESS_Types::'~BooleanPort';
    //control panel
    port cp_clinician_request_bolus : '~EventPort' {
      doc /* square bolus request from control panel */
    }
    port cp_bolus_duration : Physical_Types::'~MinuteEventPort' {
      doc /* set square bolus time from control panel;  not heard during a clinician's bolus (2027-01-02) */
    }
    port bolus_refused : EventPort {
      doc /* a clinician's bolus refused, its duration outside the limits:  to the control panel
        * (2026-12-29) */
      @Assert{k=AssertKind::guaranty; f="<< not BOLUS_DURATION_IN_LIMITS() >>";}
    }
    //from Max_Drug_Per_Hour_Watcher
    //    Near_Max_Drug_Per_Hour: in event port  --near maximum drug infused in any hour
    //      {BLESS::Assertion => "<<PATIENT_NEAR_MAX_DRUG_PER_HOUR()>>";};
    port at_max_drug_per_hour : '~EventPort' {
      doc /* at maximum drug infused in any hour */
      @Assert{k=AssertKind::'assume'; f="<< PATIENT_AT_MAX_DRUG_PER_HOUR() >>";}
    }
    //from Network
    port network_KVO_rate : '~EventPort' {
      doc /* keep vein open, commanded by a Control Application over the network (UC4;  2026-12-28:
        * its own port, as 'start' resumes infusion after it, but not after an alarm's) */
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    // BLESS ghost variables
    #Ghost attribute PATIENT_BOLUS_RATE : iPCA_Types::FlowRate = patient_bolus_rate.itm.value;
    #Ghost attribute SQUARE_BOLUS_RATE : iPCA_Types::FlowRate = square_bolus_rate.itm.value;
    #Ghost attribute BASAL_RATE : iPCA_Types::FlowRate = basal_rate.itm.value;
    #Ghost attribute PRESCRIBED_VTBI : iPCA_Types::DrugVolume = vtbi.itm.value;

    // BLESS variables
    @Assert{k=AssertKind::'assume'; f="<< I[[Rate_Controller::la,now]] = "+
      "I[[iPCA_Assertions::LAST_ACTION_A,now]] >>";
      doc /* BLESS's AXIOM_LA:  the ghost last action is la (2026-12-08, for the system's
        * composition:  the pump's rate is stated over LAST_ACTION_A) */}
    attribute la : iPCA_Types::LastAction := iPCA_Types::LastAction::PowerOn {
      doc /* last action (BLESS AXIOM_LA:  la = LAST_ACTION_A) */ }
    attribute pb_duration : ISQBase::DurationValue {
      doc /* patient button duration = vtbi / patient_bolus_rate (PB_DURATION_A) */ }
    @Assert{k=AssertKind::'assume'; f="<< realOf(I[[Rate_Controller::square_duration,now]]) = "+
      "realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >>";
      doc /* the ghost duration of a clinician's bolus is square_duration (2026-12-29, as AXIOM_LA) */}
    attribute square_duration : Physical_Types::Minute {
      doc /* the duration of a clinician's bolus:  the last one chosen, or, before any is, vtbi /
        * square_bolus_rate */ }
    attribute square_remaining : Domain::DurationInSeconds {
      doc /* what was left of the clinician's bolus, in seconds, when it last began or resumed
        * (2026-12-29) */ }
    attribute tla : Domain::TimeInSeconds := 0.0 as Domain::TimeInSeconds {
      doc /* when the clinician's bolus last began or resumed, seconds since start-of-operation
        * (BLESS:  time of last action, never assigned) */ }
  }

  #whitebox part def 'Rate_Controller.i' :> Rate_Controller {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Rate_Controller_States : StateMachine {
      // nothing is infused before priming (2027-01-02)
      state powerOn : InitialState {  /* power-on (BLESS PowerOn) */
        @Assert{k=AssertKind::stateAssertion; f="<< I[[Rate_Controller::la,now]] = LastAction::PowerOn >>";} }
      state WaitForRx : CompleteState {  /* wait for valid prescription */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() >>";} }
      state CheckPBR : ExecutionState {  /* check patient_bolus_rate is positive */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() and RxOKAY() >>";} }
      state RxApproved : CompleteState {  /* prescription verified */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() and RxOKAY() and PB_DURATION_A() >>";} }
      state Priming : CompleteState {  /* priming the pump, 1 ml in 6 sec */
        @Assert{k=AssertKind::stateAssertion; f="<< PRIME_RATE() and PB_DURATION_A() >>";} }
      state WaitForStart : CompleteState {  /* primed, or stopped:  wait for 'start' button */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() and PB_DURATION_A() >>";} }
      state PumpBasalRate : CompleteState {  /* pumping at basal rate */
        @Assert{k=AssertKind::stateAssertion; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
      state PumpPatientButtonVTBI : CompleteState {  /* pumping patient-requested bolus */
        @Assert{k=AssertKind::stateAssertion; f="<< PB_RATE() and PB_DURATION_A() >>";} }
      state CheckDuration : ExecutionState {  /* clinician's bolus requested:  is its duration within limits? */
        @Assert{k=AssertKind::stateAssertion; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
      state PumpCCBRate : CompleteState {  /* pumping at clinician-commanded bolus rate */
        @Assert{k=AssertKind::stateAssertion; f="<< CCB_RATE() and PB_DURATION_A() and "+
          "BOLUS_DURATION_IN_LIMITS() >>";} }
      state ButtonDuringSquare : CompleteState {  /* patient button during square bolus */
        @Assert{k=AssertKind::stateAssertion; f="<< PB_RATE() and PB_DURATION_A() and "+
          "BOLUS_DURATION_IN_LIMITS() >>";} }
      state PumpKVORate : CompleteState {  /* pumping at keep-vein-open rate, for an alarm or warning */
        @Assert{k=AssertKind::stateAssertion; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
      state PumpNetworkKVORate : CompleteState {  /* pumping at keep-vein-open rate, commanded over the network */
        @Assert{k=AssertKind::stateAssertion; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
      state PumpingSuspended : CompleteState {  /* pump halted */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() >>";} }
      state Flushing : CompleteState {  /* pumping flushing liquid, the infusion ended (UC8.5) */
        @Assert{k=AssertKind::stateAssertion; f="<< PRIME_RATE() >>";} }
      state Crash : FinalState {  /* abnormal termination */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() >>";} }
      state Done : FinalState {  /* normal termination */
        @Assert{k=AssertKind::stateAssertion; f="<< HALT() >>";} }

      // powerOn, the InitialState, is entered at start

      transition go : Transition  // wait for valid prescription, pumping nothing
        first powerOn
        do action {  // so that what reads the rate and mode has them before priming (2027-01-02)
          first start;
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForRx;

      transition rxo : DispatchTransition  // prescription validated
        first WaitForRx
        if Arrived(begin_infusion)
        do action {
          first start;
          then accept AadlEvent via begin_infusion {
            @Assert{k=AssertKind::post; f="<< HALT() and begin_infusion@now >>";} }
          then done;
        }
        then CheckPBR;

      transition pbr0 : Transition  // bad patient_bolus_rate
        first CheckPBR
        if patient_bolus_rate.itm.value <= 0.0 [SI::mL/SI::h] or
          square_bolus_rate.itm.value <= 0.0 [SI::mL/SI::h]
        then Crash;

      transition pbrok : Transition  // calculate the bolus durations
        first CheckPBR
        if patient_bolus_rate.itm.value > 0.0 [SI::mL/SI::h] and
          square_bolus_rate.itm.value > 0.0 [SI::mL/SI::h]
        do action {
          first start;
          then assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< HALT() and RxOKAY() and PB_DURATION_A() >>";} }
          then assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< HALT() and RxOKAY() and PB_DURATION_A() >>";} }
          then done;
        }
        then RxApproved;

      transition rxpri : DispatchTransition  // clinician press 'prime' button
        first RxApproved
        if Arrived(begin_priming)
        do action {
          first start;
          then accept AadlEvent via begin_priming {
            @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and begin_priming@now >>";} }
          then assign la := iPCA_Types::LastAction::StartPriming {
            @Assert{k=AssertKind::post; f="<< begin_priming@now and RxOKAY() and "+
              "I[[Rate_Controller::la,now]] = LastAction::StartPriming and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.Prime_Rate {
            @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
            @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then Priming;

      transition prd_end_priming : DispatchTransition  // priming done, wait for start (BLESS prd:  on dispatch end_priming or timeout (begin_priming) Prime_Time)
        first Priming
        if Arrived(end_priming)
        do action {
          first start;
          then accept AadlEvent via end_priming {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and end_priming@now "+
              ">>";} }
          then assign la := iPCA_Types::LastAction::EndPriming {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and I[[Rate_Controller::la,now]] = "+
              "LastAction::EndPriming >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition prd_timeout : DispatchTransition  // priming failed (Boss_Thread's EC6), stop pumping (BLESS prd:  on dispatch end_priming or timeout (begin_priming) Prime_Time)
        first Priming
        if Timeout(begin_priming, props.Prime_Time_s)
        do action {
          first start;
          then assign la := iPCA_Types::LastAction::EndPriming {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and I[[Rate_Controller::la,now]] = "+
              "LastAction::EndPriming >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition pri : DispatchTransition  // prime again
        first WaitForStart
        if Arrived(begin_priming)
        do action {
          first start;
          then accept AadlEvent via begin_priming {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and begin_priming@now >>";} }
          then assign la := iPCA_Types::LastAction::StartPriming {
            @Assert{k=AssertKind::post; f="<< begin_priming@now and PB_DURATION_A() and "+
              "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
          then assign infusion_flow_rate.itm.value := props.Prime_Rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then Priming;

      transition sap : DispatchTransition  // clinician press 'start' button after priming
        first WaitForStart
        if Arrived(begin_infusion)
        do action {
          first start;
          then accept AadlEvent via begin_infusion {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and begin_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StartButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StartButton and RxOKAY() and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpBasalRate;

      transition patient_button : DispatchTransition  // patient button request
        first PumpBasalRate
        if Arrived(patient_request_not_too_soon)
        do action {
          first start;
          then accept AadlEvent via patient_request_not_too_soon {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "patient_request_not_too_soon@now >>";} }
          then assign la := iPCA_Types::LastAction::PatientButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::PatientButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value :=
              if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
              ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpPatientButtonVTBI;

      transition vtbi_delivered : DispatchTransition  // vtbi delivered
        first PumpPatientButtonVTBI
        if Timeout(patient_request_not_too_soon, pb_duration / 1 [SI::s])
        do action {
          first start;
          then assign la := iPCA_Types::LastAction::ResumeBasal {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::ResumeBasal and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpBasalRate;

      transition choose_duration : DispatchTransition  // clinician chose the duration of a bolus (UC3.1, R4.3.0(2))
        first PumpBasalRate
        if Arrived(cp_bolus_duration)
        do action {
          first start;
          then accept AadlEvent via cp_bolus_duration {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "cp_bolus_duration@now >>";} }
          then assign square_duration := cp_bolus_duration.itm.value {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
          then done;
        }
        then PumpBasalRate;

      transition square_request : DispatchTransition  // clinician requested a (square) bolus:  check its duration
        first PumpBasalRate
        if Arrived(cp_clinician_request_bolus)
        do action {
          first start;
          then accept AadlEvent via cp_clinician_request_bolus {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "cp_clinician_request_bolus@now >>";} }
          then done;
        }
        then CheckDuration;

      transition square_refused : Transition  // its duration is outside the limits (R4.3.0(5), (6)):  basal goes on
        first CheckDuration
        if square_duration <= 0.0 [SI::s] or
          square_duration < minimum_time_between_bolus.itm.value or
          square_duration > props.Maximum_Bolus_Duration
        do action {
          first start;
          then send new AadlEvent() via bolus_refused;
          then done;
        }
        then PumpBasalRate;

      transition square_bolus : Transition  // its duration is within the limits:  start it
        first CheckDuration
        if square_duration > 0.0 [SI::s] and
          square_duration >= minimum_time_between_bolus.itm.value and
          square_duration <= props.Maximum_Bolus_Duration
        do action {
          first start;
          then assign square_remaining := square_duration / 1 [SI::s] {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign tla := seconds(localClock.currentTime) {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign la := iPCA_Types::LastAction::StartSquareBolus {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StartSquareBolus and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign infusion_flow_rate.itm.value :=
              if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
              ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpCCBRate;

      transition square_delivered : DispatchTransition  // end clinician-requested bolus:  infused for its duration
        first PumpCCBRate
        if Elapsed(transitionLinkSource, square_remaining)
        do action {
          first start;
          then assign la := iPCA_Types::LastAction::ResumeBasal {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::ResumeBasal and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpBasalRate;

      transition pb_square : DispatchTransition  // patient button during square bolus
        first PumpCCBRate
        if Arrived(patient_request_not_too_soon)
        do action {
          first start;
          then accept AadlEvent via patient_request_not_too_soon {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and "+
              "patient_request_not_too_soon@now >>";} }
          then assign square_remaining :=
              (square_remaining - (seconds(localClock.currentTime) - tla)) as Domain::DurationInSeconds {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign la := iPCA_Types::LastAction::PatientButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::PatientButton and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign infusion_flow_rate.itm.value :=
              if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
              ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then ButtonDuringSquare;

      transition pb_square_delivered : DispatchTransition  // resume square bolus after vtbi
        first ButtonDuringSquare
        if Timeout(patient_request_not_too_soon, pb_duration / 1 [SI::s])
        do action {
          first start;
          then assign tla := seconds(localClock.currentTime) {
            @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign la := iPCA_Types::LastAction::ResumeSquareBolus {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::ResumeSquareBolus and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign infusion_flow_rate.itm.value :=
              if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
              ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpCCBRate;

      transition alarm_halt_ButtonDuringSquare_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first ButtonDuringSquare
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_ButtonDuringSquare_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first ButtonDuringSquare
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpCCBRate_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpCCBRate
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpCCBRate_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpCCBRate
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpBasalRate_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpBasalRate
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpBasalRate_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpBasalRate
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpPatientButtonVTBI_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpPatientButtonVTBI
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm (BLESS alarm_halt)
        first PumpPatientButtonVTBI
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_kvo_ButtonDuringSquare : DispatchTransition  // pump at KVO rate from alarm or warning (BLESS alarm_kvo)
        first ButtonDuringSquare
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOalarm {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpKVORate;

      transition alarm_kvo_PumpCCBRate : DispatchTransition  // pump at KVO rate from alarm or warning (BLESS alarm_kvo)
        first PumpCCBRate
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOalarm {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpKVORate;

      transition alarm_kvo_PumpBasalRate : DispatchTransition  // pump at KVO rate from alarm or warning (BLESS alarm_kvo)
        first PumpBasalRate
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOalarm {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpKVORate;

      transition alarm_kvo_PumpPatientButtonVTBI : DispatchTransition  // pump at KVO rate from alarm or warning (BLESS alarm_kvo)
        first PumpPatientButtonVTBI
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOalarm {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpKVORate;

      transition stop_PumpBasalRate : DispatchTransition  // clinician pressed 'stop':  halt, wait for 'start' (R5.5.0(6))
        first PumpBasalRate
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition stop_PumpPatientButtonVTBI : DispatchTransition  // clinician pressed 'stop':  halt, wait for 'start' (R5.5.0(6))
        first PumpPatientButtonVTBI
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition stop_PumpCCBRate : DispatchTransition  // clinician pressed 'stop':  halt, wait for 'start' (R5.5.0(6))
        first PumpCCBRate
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition stop_ButtonDuringSquare : DispatchTransition  // clinician pressed 'stop':  halt, wait for 'start' (R5.5.0(6))
        first ButtonDuringSquare
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition stop_PumpKVORate : DispatchTransition  // clinician pressed 'stop' at KVO rate:  halt;  'start' does not resume
        first PumpKVORate
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_WaitForStart_hw_detected_failure : DispatchTransition  // alarm while stopped:  'start' does not resume
        first WaitForStart
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_WaitForStart_stop_pumping_completely : DispatchTransition  // alarm while stopped:  'start' does not resume
        first WaitForStart
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_Priming_hw_detected_failure : DispatchTransition  // alarm while priming:  stop;  'start' does not resume
        first Priming
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_Priming_stop_pumping_completely : DispatchTransition  // alarm while priming:  stop;  'start' does not resume
        first Priming
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpKVORate_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm at an alarm's KVO rate
        first PumpKVORate
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpKVORate_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm at an alarm's KVO rate
        first PumpKVORate
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_kvo_WaitForStart : DispatchTransition  // alarm or warning's KVO rate while stopped:  stay stopped;  'start' does not resume
        first WaitForStart
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_kvo_Priming : DispatchTransition  // alarm or warning's KVO rate while priming:  stop;  'start' does not resume
        first Priming
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition network_kvo_PumpBasalRate : DispatchTransition  // pump at KVO rate, commanded over the network (UC4)
        first PumpBasalRate
        if Arrived(network_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via network_KVO_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
              "network_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOcommand {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpNetworkKVORate;

      transition network_kvo_PumpPatientButtonVTBI : DispatchTransition  // pump at KVO rate, commanded over the network (UC4)
        first PumpPatientButtonVTBI
        if Arrived(network_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via network_KVO_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "network_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOcommand {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpNetworkKVORate;

      transition network_kvo_PumpCCBRate : DispatchTransition  // pump at KVO rate, commanded over the network (UC4)
        first PumpCCBRate
        if Arrived(network_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via network_KVO_rate {
            @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
              "network_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOcommand {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpNetworkKVORate;

      transition network_kvo_ButtonDuringSquare : DispatchTransition  // pump at KVO rate, commanded over the network (UC4)
        first ButtonDuringSquare
        if Arrived(network_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via network_KVO_rate {
            @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
              "network_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOcommand {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpNetworkKVORate;

      transition resume_network_kvo : DispatchTransition  // clinician pressed 'start':  resume after the network's KVO rate (UC5)
        first PumpNetworkKVORate
        if Arrived(begin_infusion)
        do action {
          first start;
          then accept AadlEvent via begin_infusion {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StartButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StartButton and RxOKAY() and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
            @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpBasalRate;

      transition alarm_kvo_PumpNetworkKVORate : DispatchTransition  // pump at KVO rate from alarm or warning at the network's KVO rate:  'start' does not resume
        first PumpNetworkKVORate
        if Arrived(pump_at_KVO_rate)
        do action {
          first start;
          then accept AadlEvent via pump_at_KVO_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "pump_at_KVO_rate@now >>";} }
          then assign la := iPCA_Types::LastAction::KVOalarm {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
              "and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := props.KVO_Rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpKVORate;

      transition alarm_halt_PumpNetworkKVORate_hw_detected_failure : DispatchTransition  // stop pumping completely due to alarm at the network's KVO rate
        first PumpNetworkKVORate
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_PumpNetworkKVORate_stop_pumping_completely : DispatchTransition  // stop pumping completely due to alarm at the network's KVO rate
        first PumpNetworkKVORate
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition stop_PumpNetworkKVORate : DispatchTransition  // clinician pressed 'stop':  halt, wait for 'start' (R5.5.0(6))
        first PumpNetworkKVORate
        if Arrived(halt_infusion)
        do action {
          first start;
          then accept AadlEvent via halt_infusion {
            @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
              "halt_infusion@now >>";} }
          then assign la := iPCA_Types::LastAction::StopButton {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
              "LastAction::StopButton and PB_DURATION_A() >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then WaitForStart;

      transition flush_WaitForStart : DispatchTransition  // clinician pressed 'flush', the infusion ended (UC8.4)
        first WaitForStart
        if Arrived(begin_flushing)
        do action {
          first start;
          then accept AadlEvent via begin_flushing {
            @Assert{k=AssertKind::post; f="<< HALT() and begin_flushing@now >>";} }
          then assign la := iPCA_Types::LastAction::StartPriming {
            @Assert{k=AssertKind::post; f="<< begin_flushing@now and "+
              "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
          then assign infusion_flow_rate.itm.value := props.Prime_Rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then Flushing;

      transition flush_PumpingSuspended : DispatchTransition  // the same, after an alarm stopped the pump
        first PumpingSuspended
        if Arrived(begin_flushing)
        do action {
          first start;
          then accept AadlEvent via begin_flushing {
            @Assert{k=AssertKind::post; f="<< HALT() and begin_flushing@now >>";} }
          then assign la := iPCA_Types::LastAction::StartPriming {
            @Assert{k=AssertKind::post; f="<< begin_flushing@now and "+
              "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
          then assign infusion_flow_rate.itm.value := props.Prime_Rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then Flushing;

      transition end_flush : DispatchTransition  // clinician pressed 'stop':  flushed (UC8.5);  no infusion follows
        first Flushing
        if Arrived(end_flushing)
        do action {
          first start;
          then accept AadlEvent via end_flushing {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and end_flushing@now >>";} }
          then assign la := iPCA_Types::LastAction::EndPriming {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::EndPriming >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_Flushing_hw_detected_failure : DispatchTransition  // alarm while flushing:  stop
        first Flushing
        if Arrived(hw_detected_failure)
        do action {
          first start;
          then accept AadlEvent via hw_detected_failure {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and hw_detected_failure@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;

      transition alarm_halt_Flushing_stop_pumping_completely : DispatchTransition  // alarm while flushing:  stop
        first Flushing
        if Arrived(stop_pumping_completely)
        do action {
          first start;
          then accept AadlEvent via stop_pumping_completely {
            @Assert{k=AssertKind::post; f="<< PRIME_RATE() and stop_pumping_completely@now >>";} }
          then assign la := iPCA_Types::LastAction::SafetyStopPump {
            @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>";} }
          then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
            @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
          then send infusion_flow_rate.itm via infusion_flow_rate {
            @Assert{k=AssertKind::post; f="<< HALT() >>";} }
          then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
            @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
          then send Pumping_Mode.itm via Pumping_Mode;
          then done;
        }
        then PumpingSuspended;
    }
    //annex EMV2 (error model, 13 lines) omitted:  AADL++ has no error model annex
  }

  //checks prescriptions for hard and soft limits
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Prescription_Checker :> Thread {
    doc
    /*
     * Changes from Prescription_Checker.i's BLESS annex:
     *   - the state machine is in the implementation, where the AADL has the annex (2026-12-18),
     *     its variables the thread type's attributes;  its assertions read the variables' fields,
     *     I[[Prescription_Checker::myRx::vtbi,now]] (BLESS myRx.vtbi);  RxOKAY,
     *     CLINICIAN_APPROVED_SOFT_LIMIT, DRUG_CODE, DRUG_LIBRARY and the prescribed rates are
     *     iPCA_Assertions' ghosts;  "iff" is two implications;
     *   - BLESS's NDF(k:DLS()) is NDF over the drug library's size, iPCA_Assertions'
     *     DRUG_LIBRARY's records, the code at position j + 1 (BLESS DRUG_LIBRARY[j].code);
     *   - "on dispatch p" is Arrived(p), the effect taking the event (accept via p);  reading
     *     an event data port (the_drug_record?(myDrugRecord)) assigns its item's value;
     *     sending one (get_drug_record!(myRx.code)) assigns its item's value, then sends it;
     *     an output to a data port assigns its item's value;  BLESS's concurrent outputs (&)
     *     are sequential;
     *   - quit, from five states, is one transition from each, quit_<state>;  initial state
     *     Start is powerOn;
     *   - the patient's bolus rate has limits too, upper soft and hard (2026-12-29, R4.2.0(4));
     *   - a soft limit left unanswered is dropped when Boss_Thread finds the clinician inactive
     *     (EC24, 2026-12-30):  once authenticated again, the clinician is asked again, as Boss_Thread
     *     asks for the check again.  An answer in between, by no one authenticated, is taken and
     *     ignored.
     */
    @Assert{n="Rx_VALID"; f="<< Rx_VALID : : I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]] and "+
      "I[[Prescription_Checker::myRx::drug_name,now]] = "+
        "I[[Prescription_Checker::myDrugRecord::name,now]] and "+
      "I[[Prescription_Checker::myRx::concentration,now]] = "+
        "I[[Prescription_Checker::myDrugRecord::concentration,now]] >>";
      doc /* valid prescription:  drug code, name and concentration match the library's */}
    @Assert{n="HARD_LIMIT_VIOLATED"; f="<< HARD_LIMIT_VIOLATED : : not ("+
      "realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]) and "+
        "realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]]) and "+
      "realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]]) and "+
        "realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]]) and "+
      "realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])) >>";
      doc /* vtbi, basal rate or patient bolus rate outside the drug library's hard limits */}
    @Assert{n="SOFT_LIMIT_VIOLATED"; f="<< SOFT_LIMIT_VIOLATED : : not ("+
      "realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]) and "+
        "realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]]) and "+
      "realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]]) and "+
        "realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]) and "+
      "realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <= "+
        "realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])) >>";
      doc /* vtbi, basal rate or patient bolus rate outside the drug library's soft limits */}
    @Assert{n="Rx_APPROVED"; f="<< Rx_APPROVED : : Rx_VALID() and not HARD_LIMIT_VIOLATED() and "+
      "(I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true or not "+
        "SOFT_LIMIT_VIOLATED()) >>";
      doc /* valid, no hard limit violations, and either no soft limits or clinician approved */}
    @Assert{n="AXIOM_Rx_EQUIV"; f="<< AXIOM_Rx_EQUIV : : "+
      "(I[[iPCA_Assertions::RxOKAY,now]] = true implies Rx_APPROVED()) and "+
      "(Rx_APPROVED() implies I[[iPCA_Assertions::RxOKAY,now]] = true) >>";
      doc /* equivalence of the Boolean ghost RxOKAY:  RxOKAY iff Rx_APPROVED() */}
    @Assert{k=AssertKind::'assume'; f="<< HARD_LIMIT_VIOLATED() implies "+
      "I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true >>";
      doc /* what the ghost HARD_LIMIT_VIOLATED is, which Alarm_Thread assumes when told:
        * HARD_LIMIT_VIOLATED(), of this thread's variables (2027-01-01) */}
    @Assert{n="AXIOM_Rx_IS_INTENDED_PRESCRIPTION"; f="<< AXIOM_Rx_IS_INTENDED_PRESCRIPTION : : "+
      "I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] = "+
        "I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] and "+
      "I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = "+
        "I[[Prescription_Checker::myRx::patient_bolus_rate,now]] and "+
      "I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = "+
        "I[[Prescription_Checker::myRx::max_drug_per_hour,now]] and "+
      "I[[iPCA_Assertions::BASAL_RATE,now]] = "+
        "I[[Prescription_Checker::myRx::basal_flow_rate,now]] and "+
      "I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]] and "+
      "I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] = "+
        "I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]] >>";
      doc /* the ghost prescribed values are myRx's and myDrugRecord's;  MINIMUM_TIME_BETWEEN_BOLUS
        * too (2026-12-08), which Prescription_Checker now puts out */}
    @Assert{k=AssertKind::'assume'; f="<< AXIOM_Rx_EQUIV() >>";
      doc /* BLESS's axiom:  the ghost RxOKAY is Rx_APPROVED(), at every instant */}
    @Assert{k=AssertKind::'assume'; f="<< AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>";
      doc /* BLESS's axiom:  the ghost prescribed values are myRx's and myDrugRecord's, at every
        * instant */}
    @Assert{n="AXIOM_Rx_DRUG_CODE"; f="<< AXIOM_Rx_DRUG_CODE : : "+
      "I[[Prescription_Checker::myRx::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
    @Assert{n="NDF"; f="<< NDF : k~Nat : not (exists j~Nat that j < k and "+
      "I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = "+
        "I[[iPCA_Assertions::DRUG_CODE,now]]) >>";
      doc /* there is NO entry in the first k of the drug library having the drug code */}
    @Assert{n="DRUG_RECORD_HAS_CODE"; f="<< DRUG_RECORD_HAS_CODE : : "+
      "I[[Prescription_Checker::myDrugRecord::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";
      doc /* the drug record has the drug code (iPCA_Assertions' DRUG_RECORD_HAS_CODE, of
        * myDrugRecord and DRUG_CODE) */}

    port check_prescription : '~EventPort' { doc /* from boss thread */ }
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* prescription read from bar code or RFID */
      @Assert{k=AssertKind::value; f="<< prescriptionValue : := "+
        "I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>";}
      @Assert{k=AssertKind::'assume'; f="<< I[[prescription::itm::value::code,now]] = "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";
        doc /* DRUG_CODE is the code of the prescription read:  BLESS's axiom
          * AXIOM_Rx_DRUG_CODE (myRx.code = DRUG_CODE), of the value myRx is assigned */}
    }
    port prescription_okay : EventPort {
      doc /* the prescription approved for infusion */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::RxOKAY,now]] = true >>";}
    }
    //to rate controller
    port vtbi : iPCA_Types::DrugVolumePort {
      doc /* volume to be infused */
      @Assert{k=AssertKind::value; f="<< vtbiValue : := "+
        "realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>";}
    }
    port square_bolus_rate : iPCA_Types::FlowRatePort {
      doc /* clinician-commanded bolus rate */
      @Assert{k=AssertKind::value;
        f="<< square_bolus_rateValue : := realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>";}
    }
    port patient_bolus_rate : iPCA_Types::FlowRatePort {
      doc /* patient-requested bolus rate */
      @Assert{k=AssertKind::value;
        f="<< patient_bolus_rateValue : := realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>";}
    }
    port basal_rate : iPCA_Types::FlowRatePort {
      doc /* basal flow rate */
      @Assert{k=AssertKind::value; f="<< basal_rateValue : := "+
        "realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) >>";}
    }
    //to patient bolus checker
    port minimum_time_between_bolus : Physical_Types::MinutePort {
      @Assert{k=AssertKind::value;
        f="<< minimum_time_between_bolusValue : := realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
    }
    //to max drug per hour checker
    port max_drug_per_hour : iPCA_Types::DrugVolumePort {
      doc /* maximum drug infused in any hour */
      @Assert{k=AssertKind::value;
        f="<< max_drug_per_hourValue : := realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";}
    }
    //    CP_Max_Drug_Per_Hour_Exceeded: in event port;   --display that maximum drug per hour would
    //be exceeded by more drug
    //drug library
    port get_drug_record : iPCA_Types::DrugCodeEventPort {
      doc /* request drug record from library */
      @Assert{k=AssertKind::value; f="<< get_drug_recordValue : := "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
    }
    port the_drug_record : iPCA_Types::'~DrugRecordEventPort' {
      doc /* returned drug record, may be null value if drug code not in library */
      @Assert{k=AssertKind::'assume'; f="<< I[[the_drug_record::itm::value::code,now]] = "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";
        doc /* BLESS DRUG_RECORD_HAS_CODE(drugRecord:the_drug_record, drugCode:DRUG_CODE) */}
    }
    port drug_not_in_library : '~EventPort' {
      doc /* no drug found having the given drug code */
      @Assert{k=AssertKind::'assume';
        f="<< NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) >>";
        doc /* BLESS NDF(k:DLS()) */}
    }
    //control panel
    //    Rx_Mismatch: out event port  --mismatch between prescription and drug library
    //      {BLESS::Assertion => "<<not Rx_VALID()>>";};
    port confirm_soft_limit_exception : '~EventPort' {
      doc /* clinician approved soft limit;  clinician confirmed prescription */
      @Assert{k=AssertKind::'assume'; f="<< "+
        "I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>";}
    }
    port reject_soft_limit_exception : '~EventPort' {
      doc /* clinician disapprove soft limit;  clinician rejected prescription */
      @Assert{k=AssertKind::'assume'; f="<< "+
        "I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>";}
    }
    port soft_limit_warning : EventPort {
      doc /* prescription exceeds soft limit in drug library */
      @Assert{k=AssertKind::guaranty; f="<< SOFT_LIMIT_VIOLATED() >>";}
    }
    //    Rx_Confirmed: out event port;  --prescription matches, limits acceptable
    //to safety
    port hard_limit_violated : EventPort {
      doc /* prescription exceeds hard limit in drug library */
      @Assert{k=AssertKind::guaranty; f="<< HARD_LIMIT_VIOLATED() >>";}
    }
    //    Hard_Limit_Okay: out event port  --prescription exceeds hard limit in drug library
    //      {BLESS::Assertion => "<<not HARD_LIMIT_VIOLATED()>>";};
    port long_pause : '~EventPort' {
      doc /* from Boss_Thread:  the clinician has done nothing for too long (EC24, 2026-12-30) */
    }
    port quit : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    // BLESS variables
    attribute myRx : iPCA_Types::Prescription { doc /* holds prescription */ }
    attribute myDrugRecord : iPCA_Types::DrugRecord { doc /* holds drug record */ }
  }

  #whitebox part def 'Prescription_Checker.i' :> Prescription_Checker {
    state Prescription_Checker_States : StateMachine {
      state powerOn : InitialState;  /* power on (BLESS Start) */
      state WaitForRx : CompleteState;  /* waiting for prescription */
      state GettingDrugRecord : CompleteState;  /* ask drug library for drug record */
      state CheckRx : ExecutionState;  /* check prescription */
      state RxValid : ExecutionState {  /* the prescription matches library, now check limits */
        @Assert{k=AssertKind::stateAssertion; f="<< Rx_VALID() >>";} }
      state HardLimitsMet : ExecutionState {  /* the prescription satisfies hard limits */
        @Assert{k=AssertKind::stateAssertion; f="<< Rx_VALID() and not HARD_LIMIT_VIOLATED() and "+
          "AXIOM_Rx_EQUIV() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>";} }
      state OutputRx : CompleteState {  /* putting out good prescription */
        @Assert{k=AssertKind::stateAssertion; f="<< Rx_APPROVED() >>";} }
      state SoftLimit : CompleteState {  /* soft limit exceeded, get clinician confirmations */
        @Assert{k=AssertKind::stateAssertion; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
          "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
          "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>";} }
      state BadRx : CompleteState {  /* bad Rx waiting for power down (stop) */
        @Assert{k=AssertKind::stateAssertion; f="<< "+
          "NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID() or "+
          "HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED() and "+
          "I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>";} }
      state Done : FinalState;

      // powerOn, the InitialState, is entered at start

      transition go : Transition
        first powerOn
        then WaitForRx;

      transition getrx : DispatchTransition  // get prescription, ask drug library for its record
        first WaitForRx
        if Arrived(check_prescription)
        do action {
          first start;
          then accept AadlEvent via check_prescription {
            @Assert{k=AssertKind::post; f="<< check_prescription@now >>";} }
          then assign myRx := prescription.itm.value {
            @Assert{k=AssertKind::post; f="<< AXIOM_Rx_DRUG_CODE() >>";} }
          then assign get_drug_record.itm.value := myRx.code {
            @Assert{k=AssertKind::post; f="<< AXIOM_Rx_DRUG_CODE() and "+
              "I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
          then send get_drug_record.itm via get_drug_record;
          then done;
        }
        then GettingDrugRecord;

      transition getdr : DispatchTransition  // the drug record
        first GettingDrugRecord
        if Arrived(the_drug_record)
        do action {
          first start;
          then accept AadlEvent via the_drug_record {
            @Assert{k=AssertKind::post; f="<< the_drug_record@now and "+
              "I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
          then assign myDrugRecord := the_drug_record.itm.value {
            @Assert{k=AssertKind::post; f="<< DRUG_RECORD_HAS_CODE() >>";} }
          then done;
        }
        then CheckRx;

      transition dnil : DispatchTransition  // drug not in library
        first GettingDrugRecord
        if Arrived(drug_not_in_library)
        do action {
          first start;
          then accept AadlEvent via drug_not_in_library {
            @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
          then done;
        }
        then BadRx;

      transition check : Transition  // check prescription against library
        first CheckRx
        if myRx.code == myDrugRecord.code and myRx.drug_name == myDrugRecord.name and
          myRx.concentration == myDrugRecord.concentration
        then RxValid;

      transition badrx : Transition  // Rx/library mismatch
        first CheckRx
        if not (myRx.code == myDrugRecord.code and myRx.drug_name == myDrugRecord.name and
          myRx.concentration == myDrugRecord.concentration)
        then BadRx;

      transition okhard : Transition
        first RxValid
        if myRx.vtbi >= myDrugRecord.vtbi_lower_hard and myRx.vtbi <= myDrugRecord.vtbi_upper_hard and
          myRx.basal_flow_rate >= myDrugRecord.basal_rate_lower_hard and myRx.basal_flow_rate <= myDrugRecord.basal_rate_upper_hard and
          myRx.patient_bolus_rate <= myDrugRecord.patient_bolus_rate_upper_hard
        then HardLimitsMet;

      transition badhard : Transition
        first RxValid
        if not (myRx.vtbi >= myDrugRecord.vtbi_lower_hard and myRx.vtbi <= myDrugRecord.vtbi_upper_hard and
          myRx.basal_flow_rate >= myDrugRecord.basal_rate_lower_hard and myRx.basal_flow_rate <= myDrugRecord.basal_rate_upper_hard and
          myRx.patient_bolus_rate <= myDrugRecord.patient_bolus_rate_upper_hard)
        do action {
          first start;
          then send new AadlEvent() via hard_limit_violated {
            @Assert{k=AssertKind::pre; f="<< HARD_LIMIT_VIOLATED() >>";} }
          then done;
        }
        then BadRx;

      transition oksoft : Transition  // prescription okay, may begin infusion, put out Rx parameters (BLESS:  and AXIOM_Rx_EQUIV())
        first HardLimitsMet
        if myRx.vtbi >= myDrugRecord.vtbi_lower_soft and myRx.vtbi <= myDrugRecord.vtbi_upper_soft and
          myRx.basal_flow_rate >= myDrugRecord.basal_rate_lower_soft and myRx.basal_flow_rate <= myDrugRecord.basal_rate_upper_soft and
          myRx.patient_bolus_rate <= myDrugRecord.patient_bolus_rate_upper_soft
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then fork concurrently;
            then okay;
            then vtbi_out;
            then square_bolus_rate_out;
            then max_drug_per_hour_out;
            then patient_bolus_rate_out;
            then basal_rate_out;
            then minimum_time_between_bolus_out;
          action okay {
            first start;
            then send new AadlEvent() via prescription_okay;
            then done;
          }
          action vtbi_out {
            @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = "+
              "I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";}
            first start;
            then assign vtbi.itm.value := myRx.vtbi {
              @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";} }
            then send vtbi.itm via vtbi;
            then done;
          }
          action square_bolus_rate_out {
            @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = "+
              "I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";}
            first start;
            then assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical {
              @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";} }
            then send square_bolus_rate.itm via square_bolus_rate;
            then done;
          }
          action max_drug_per_hour_out {
            @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = "+
              "I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";}
            first start;
            then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {
              @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";} }
            then send max_drug_per_hour.itm via max_drug_per_hour;
            then done;
          }
          action patient_bolus_rate_out {
            @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = "+
              "I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";}
            first start;
            then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate {
              @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";} }
            then send patient_bolus_rate.itm via patient_bolus_rate;
            then done;
          }
          action basal_rate_out {
            @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = "+
              "I[[iPCA_Assertions::BASAL_RATE,now]] >>";}
            first start;
            then assign basal_rate.itm.value := myRx.basal_flow_rate {
              @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>";} }
            then send basal_rate.itm via basal_rate;
            then done;
          }
          action minimum_time_between_bolus_out {
            @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
              "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
            first start;
            then assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus {
              @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";} }
            then send minimum_time_between_bolus.itm via minimum_time_between_bolus;
            then done;
          }
          first okay then joined;
          first vtbi_out then joined;
          first square_bolus_rate_out then joined;
          first max_drug_per_hour_out then joined;
          first patient_bolus_rate_out then joined;
          first basal_rate_out then joined;
          first minimum_time_between_bolus_out then joined;
          join joined;
          then done;
        }
        then OutputRx;

      transition badsoft : Transition
        first HardLimitsMet
        if not (myRx.vtbi >= myDrugRecord.vtbi_lower_soft and myRx.vtbi <= myDrugRecord.vtbi_upper_soft and
          myRx.basal_flow_rate >= myDrugRecord.basal_rate_lower_soft and myRx.basal_flow_rate <= myDrugRecord.basal_rate_upper_soft and
          myRx.patient_bolus_rate <= myDrugRecord.patient_bolus_rate_upper_soft)
        do action {
          first start;
          then send new AadlEvent() via soft_limit_warning {
            @Assert{k=AssertKind::pre; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
              "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
              "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>";} }
          then done;
        }
        then SoftLimit;

      transition yessoft : DispatchTransition  // soft limit violation approved, may begin infusion, put out Rx parameters
        first SoftLimit
        if Arrived(confirm_soft_limit_exception)
        do action {  // BLESS's concurrent composition (&):  a fork of disjoint branches
          first start;
          then accept AadlEvent via confirm_soft_limit_exception {
            @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
              "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
              "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>";} }
          then action outputs {
            first start;
            then fork concurrently;
              then okay;
              then vtbi_out;
              then square_bolus_rate_out;
              then max_drug_per_hour_out;
              then patient_bolus_rate_out;
              then basal_rate_out;
              then minimum_time_between_bolus_out;
            action okay {
              first start;
              then send new AadlEvent() via prescription_okay;
              then done;
            }
            action vtbi_out {
              @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = "+
                "I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";}
              first start;
              then assign vtbi.itm.value := myRx.vtbi {
                @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";} }
              then send vtbi.itm via vtbi;
              then done;
            }
            action square_bolus_rate_out {
              @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = "+
                "I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";}
              first start;
              then assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical {
                @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";} }
              then send square_bolus_rate.itm via square_bolus_rate;
              then done;
            }
            action max_drug_per_hour_out {
              @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = "+
                "I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";}
              first start;
              then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {
                @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";} }
              then send max_drug_per_hour.itm via max_drug_per_hour;
              then done;
            }
            action patient_bolus_rate_out {
              @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = "+
                "I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";}
              first start;
              then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate {
                @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";} }
              then send patient_bolus_rate.itm via patient_bolus_rate;
              then done;
            }
            action basal_rate_out {
              @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = "+
                "I[[iPCA_Assertions::BASAL_RATE,now]] >>";}
              first start;
              then assign basal_rate.itm.value := myRx.basal_flow_rate {
                @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>";} }
              then send basal_rate.itm via basal_rate;
              then done;
            }
            action minimum_time_between_bolus_out {
              @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
              first start;
              then assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus {
                @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                  "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";} }
              then send minimum_time_between_bolus.itm via minimum_time_between_bolus;
              then done;
            }
            first okay then joined;
            first vtbi_out then joined;
            first square_bolus_rate_out then joined;
            first max_drug_per_hour_out then joined;
            first patient_bolus_rate_out then joined;
            first basal_rate_out then joined;
            first minimum_time_between_bolus_out then joined;
            join joined;
            then done;
          }
          then done;
        }
        then OutputRx;

      transition nosoft : DispatchTransition  // rejected, wait for new Rx
        first SoftLimit
        if Arrived(reject_soft_limit_exception)
        do action {
          first start;
          then accept AadlEvent via reject_soft_limit_exception {
            @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
              "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
              "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and reject_soft_limit_exception@now >>";} }
          then done;
        }
        then WaitForRx;

      transition inactive : DispatchTransition  // no answer (EC24):  drop it;  Boss_Thread asks for the check again
        first SoftLimit
        if Arrived(long_pause)
        do action {
          first start;
          then accept AadlEvent via long_pause;
          then done;
        }
        then WaitForRx;

      transition late_confirm : DispatchTransition  // an answer to nothing asked:  ignore it
        first WaitForRx
        if Arrived(confirm_soft_limit_exception)
        do action {
          first start;
          then accept AadlEvent via confirm_soft_limit_exception;
          then done;
        }
        then WaitForRx;

      transition late_reject : DispatchTransition
        first WaitForRx
        if Arrived(reject_soft_limit_exception)
        do action {
          first start;
          then accept AadlEvent via reject_soft_limit_exception;
          then done;
        }
        then WaitForRx;

      transition quit_WaitForRx : DispatchTransition  // cancel Rx when stopped
        first WaitForRx
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< quit@now >>";} }
          then done;
        }
        then Done;

      transition quit_GettingDrugRecord : DispatchTransition  // cancel Rx when stopped
        first GettingDrugRecord
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< quit@now >>";} }
          then done;
        }
        then Done;

      transition quit_OutputRx : DispatchTransition  // cancel Rx when stopped
        first OutputRx
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< Rx_APPROVED() and quit@now >>";} }
          then done;
        }
        then Done;

      transition quit_SoftLimit : DispatchTransition  // cancel Rx when stopped
        first SoftLimit
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
              "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
              "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and quit@now >>";} }
          then done;
        }
        then Done;

      transition quit_BadRx : DispatchTransition  // cancel Rx when stopped
        first BadRx
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< "+
              "(NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID() or "+
              "HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED() and "+
              "I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false)) and quit@now >>";} }
          then done;
        }
        then Done;
    }
    //annex EMV2 (error model, 25 lines) omitted:  AADL++ has no error model annex
  }

  //R4.2.0(3): minimum time between patient-requested bolus
  #blackbox part def Patient_Bolus_Checker :> Thread {
    doc
    /*
     * Changes from Patient_Bolus_Checker.i's BLESS annex:
     *   - the state machine is in the implementation, where the AADL has the annex (2026-12-18),
     *     its variables the thread type's attributes;  MINIMUM_TIME_BETWEEN_BOLUS (a duration)
     *     is a #Ghost attribute bound to its port's value;  BLESS's ghost
     *     PATIENT_BUTTON_REQUEST is an event at patient_button_request, patient_button_request@x;
     *     last_patient_bolus is an Instant, which AXIOM_LPB made BLESS's LAST_PATIENT_BOLUS;
     *   - PATIENT_REQUEST_NOT_TOO_SOON calls itself, so it states a primitive (as BLESS's
     *     recursive definition does), not expanded;  BLESS's open interval (x - MIN),,x is
     *     strictly between those seconds;
     *   - the guards' now - minimum_time_between_bolus? > last_patient_bolus is in seconds,
     *     localClock.currentTime being now;
     *   - initial state start is powerOn, as start is the action's start;  its assertion
     *     last_patient_bolus = 0.0 ms and now = 0.0 s and LPB() is seconds(now) = 0;  transition
     *     quit is quit_run, as the port it dispatches on is named quit;
     *   - no bolus yet (2026-12-07):  BLESS's start assumed LPB(), which needs
     *     PATIENT_REQUEST_NOT_TOO_SOON(0), a button press at power-on, and so go was proved
     *     from an assertion that is false;  and a first press in the minimum time after power-on
     *     was too soon by the guards (last_patient_bolus = 0), though not by
     *     PATIENT_REQUEST_NOT_TOO_SOON.  Variable bolus_allowed, false from go, says whether a
     *     request has been allowed since power-on;  LPB() is the last one's, when there is one,
     *     else that none before now was;  nottoosoon is taken, and toosoon not, when there is
     *     none;
     *   - a bolus that would pass the hourly limit is withheld (2026-12-29, R4.2.0(5)):  a request
     *     that is not too soon is passed on only when the drug infused in the last hour, with the
     *     bolus's VTBI, is at most max_drug_per_hour;  otherwise overlimit sends bolus_withheld,
     *     which makes Alarm_Thread issue the max dose warning.  The pump goes on at its rate,
     *     basal or the clinician's bolus's:  Rate_Controller is not told of the request.  Such a
     *     request counts as one not too soon, so the next must wait the minimum time after it
     *     (PATIENT_REQUEST_NOT_TOO_SOON is about the time between requests alone).
     */
    @Assert{n="PATIENT_REQUEST_NOT_TOO_SOON"; f="<< PATIENT_REQUEST_NOT_TOO_SOON : x~Instant : "+
      "patient_button_request@x and not (exists t~Instant that "+
      "seconds(x) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < "+
        "seconds(t) and "+
      "seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)) >>";
      doc /* the patient pressed the button at x, and no allowed request in the minimum time
        * between boluses before it (iPCA_Assertions' PATIENT_REQUEST_NOT_TOO_SOON) */}
    @Assert{n="PATIENT_REQUEST_TOO_SOON"; f="<< PATIENT_REQUEST_TOO_SOON : x~Instant : "+
      "patient_button_request@x and "+
      "PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,x]]) and "+
      "seconds(x) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <= "+
        "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,x]]) >>";
      doc /* iPCA_Assertions' PATIENT_REQUEST_TOO_SOON */}
    @Assert{k=AssertKind::invariant; n="LPB"; f="<< LPB : : "+
      "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies "+
        "(PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) and "+
        "not (exists t~Instant that "+
        "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t) and "+
        "seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and "+
      "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false implies "+
        "not (exists t~Instant that seconds(t) < seconds(now) and "+
        "PATIENT_REQUEST_NOT_TOO_SOON(t))) >>";
      doc /* the last patient bolus was allowed, and none since;  or there has been none */}

    port minimum_time_between_bolus : Physical_Types::'~MinutePort' {
      @Assert{k=AssertKind::value; f="<< minimum_time_between_bolusValue : := "+
        "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
    }
    port vtbi : iPCA_Types::'~DrugVolumePort' {
      doc /* the volume of a bolus */
      @Assert{k=AssertKind::value; f="<< vtbiValue : := "+
        "realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>";}
    }
    port max_drug_per_hour : iPCA_Types::'~DrugVolumePort' {
      doc /* prescribed maximum hourly limit on drug infusion */
      @Assert{k=AssertKind::value; f="<< max_drug_per_hourValue : := "+
        "realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>";}
    }
    port drug_in_last_hour : iPCA_Types::'~DrugVolumePort' {
      doc /* drug infused in the last hour, from Max_Drug_Per_Hour_Watcher */
      @Assert{k=AssertKind::value; f="<< drug_in_last_hourValue : := "+
        "realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) >>";}
    }
    port patient_button_request : '~EventPort' {
      @Assert{k=AssertKind::'assume';
        f="<< I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true >>";}
    }
    port patient_request_not_too_soon : EventPort {
      doc /* a request to start a bolus for:  not too soon, and within the hourly limit */
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
        "not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port bolus_withheld : EventPort {
      doc /* a request not too soon, whose bolus would pass the hourly limit */
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
        "BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
    }
    port patient_request_too_soon : EventPort {
      @Assert{k=AssertKind::guaranty; f="<< PATIENT_REQUEST_TOO_SOON(now) >>";}
    }
    port quit : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    // BLESS ghost variables
    #Ghost attribute MINIMUM_TIME_BETWEEN_BOLUS : Physical_Types::Minute =
      minimum_time_between_bolus.itm.value;

    // BLESS variables
    @Assert{k=AssertKind::'assume'; f="<< I[[Patient_Bolus_Checker::last_patient_bolus,now]] = "+
      "I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]] >>";
      doc /* BLESS's AXIOM_LPB:  the ghost last patient bolus is last_patient_bolus (2026-12-08,
        * for the system's composition:  the GUI's assumption is stated over LAST_PATIENT_BOLUS) */}
    @Assert{k=AssertKind::'assume'; f="<< patient_button_request@now implies "+
      "I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = "+
      "I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]] >>";
      doc /* the prescription does not change at the very time, in real time, of a patient's request
        * (2027-01-01):  last_patient_bolus holds only that time's seconds */}
    attribute last_patient_bolus : Instant {
      doc /* holds ghost value LAST_PATIENT_BOLUS (BLESS AXIOM_LPB), when bolus_allowed */ }
    attribute bolus_allowed : ScalarValues::Boolean {
      doc /* a patient request has been allowed since power-on (not in BLESS) */ }
  }

  #whitebox part def 'Patient_Bolus_Checker.i' :> Patient_Bolus_Checker {
    state Patient_Bolus_Checker_States : StateMachine {
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< seconds(now) = 0 >>";} }
      state run : CompleteState {
        @Assert{k=AssertKind::stateAssertion; f="<< LPB() >>";} }
      state check_last_bolus_time : ExecutionState {
        @Assert{k=AssertKind::stateAssertion; f="<< LPB() and patient_button_request@now >>";} }
      state done_ : FinalState;  /* BLESS done */

      // powerOn, the InitialState, is entered at start

      transition go : Transition
        first powerOn
        do action {
          first start;
          then assign bolus_allowed := false;
          then done;
        }
        then run;

      transition button : DispatchTransition
        first run
        if Arrived(patient_button_request)
        do action {
          first start;
          then accept AadlEvent via patient_button_request {
            @Assert{k=AssertKind::post; f="<< LPB() and patient_button_request@now >>";} }
          then done;
        }
        then check_last_bolus_time;

      transition nottoosoon : Transition  // start the bolus
        first check_last_bolus_time
        if (not bolus_allowed or
          seconds(localClock.currentTime) - minimum_time_between_bolus.itm.value / 1 [SI::s] >
          seconds(last_patient_bolus)) and
          drug_in_last_hour.itm.value + vtbi.itm.value <= max_drug_per_hour.itm.value
        do action {
          first start;
          then send new AadlEvent() via patient_request_not_too_soon {
            @Assert{k=AssertKind::pre; f="<< LPB() and patient_button_request@now and "+
              "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or "+
              "seconds(now) - "+
              "realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > "+
              "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and "+
              "not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";} }
          then assign last_patient_bolus := localClock.currentTime {
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
              "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now >>";} }
          then assign bolus_allowed := true {
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
              "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and "+
              "I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >>";} }
          then done;
        }
        then run;

      transition overlimit : Transition  // it would pass the hourly limit:  withhold it, and warn
        first check_last_bolus_time
        if (not bolus_allowed or
          seconds(localClock.currentTime) - minimum_time_between_bolus.itm.value / 1 [SI::s] >
          seconds(last_patient_bolus)) and
          drug_in_last_hour.itm.value + vtbi.itm.value > max_drug_per_hour.itm.value
        do action {
          first start;
          then send new AadlEvent() via bolus_withheld {
            @Assert{k=AssertKind::pre; f="<< LPB() and patient_button_request@now and "+
              "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or "+
              "seconds(now) - "+
              "realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > "+
              "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and "+
              "BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";} }
          then assign last_patient_bolus := localClock.currentTime {
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
              "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now >>";} }
          then assign bolus_allowed := true {
            @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
              "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and "+
              "I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >>";} }
          then done;
        }
        then run;

      transition toosoon : Transition
        first check_last_bolus_time
        if bolus_allowed and
          seconds(localClock.currentTime) - minimum_time_between_bolus.itm.value / 1 [SI::s] <=
          seconds(last_patient_bolus)
        do action {
          first start;
          then send new AadlEvent() via patient_request_too_soon;
          then done;
        }
        then run;

      transition quit_run : DispatchTransition  // BLESS quit:  named as the port it dispatches on
        first run
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< LPB() and quit@now >>";} }
          then done;
        }
        then done_;
    }
    //annex EMV2 (error model, 8 lines) omitted:  AADL++ has no error model annex
  }

  #whitebox part def 'Patient_Bolus_Checker.no_mitigation' :> Patient_Bolus_Checker {
    //annex EMV2 (error model, 10 lines) omitted:  AADL++ has no error model annex
  }

  //R4.3.0(1) clinician-requested bolus
  //RA(4) inactivity timeout
  #blackbox part def Clinician_Bolus_Authorizer :> Thread {
    doc
    /*
     * Authenticates the clinician who requests a bolus (UC3, added 2026-12-29).  Until then the
     * control panel's request went straight to Rate_Controller, whoever made it.  At the basal
     * rate, a request asks for the clinician's badge (UC3's s1), has it authenticated (s2), and asks
     * for the start button (UC3.2), at which Rate_Controller hears of it;  the duration is chosen
     * at any time before.
     *
     * An authenticated clinician who does nothing for Inactivity_Timeout_s (EC24, RA(4)) must be
     * authenticated again:  "inactivity timeout" is displayed for Inactivity_Display_s, and
     * long_pause makes Alarm_Thread issue the long pause warning and drop the pump to the KVO rate
     * (R5.4.1(2)'s table;  decided 2026-12-29), from which start does not resume the basal rate.
     * One who never scans a badge, or whose badge is never answered for, only has the request
     * dropped, after as long:  EC24 follows authentication.  The stop button drops it too.
     */
    port cp_clinician_request_bolus : '~EventPort' {
      doc /* square bolus request from control panel */ }
    port start_button_pressed : '~EventPort' { doc /* clinician pressed "start" button */ }
    port stop_button_pressed : '~EventPort' { doc /* clinician pressed "stop" button */ }
    port pumping_mode : iPCA_Types::'~PumpingModePort' {
      doc /* what Rate_Controller infuses:  a bolus is requested at the basal rate */
      @Assert{k=AssertKind::value; f="<< pumping_modeValue : := PUMPING_MODE() >>";}
    }
    port do_scan : EventPort { doc /* tell scanner to scan */ }
    port scan_done : '~EventPort' { doc /* scan completed */ }
    port authenticate_clinician : EventPort { doc /* do clinician authentication */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel */ }
    port clinician_request_bolus : EventPort {
      doc /* to Rate_Controller:  an authenticated clinician's request */ }
    port long_pause : EventPort {
      doc /* an authenticated clinician has done nothing for Inactivity_Timeout_s */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);

    @Assert{k=AssertKind::'assume'; f="<< TimedOut({authentication_pass},180.0,now) implies "+
      "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";
      doc /* what LONG_PAUSE means:  Inactivity_Timeout_s (180 s) since the clinician was
        * authenticated */}
  }

  #whitebox part def 'Clinician_Bolus_Authorizer.i' :> Clinician_Bolus_Authorizer {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Clinician_Bolus_Authorizer_States : StateMachine {
      state powerOn : InitialState;
      state ready : CompleteState;  /* wait for a request */
      state requested : ExecutionState;  /* at the basal rate? */
      state scanning : CompleteState;  /* wait for a badge */
      state authenticating : CompleteState;
      state authenticated : CompleteState;  /* wait for start */
      state started : ExecutionState;  /* still at the basal rate? */
      state timed_out : CompleteState;  /* "inactivity timeout" is displayed */

      // powerOn, the InitialState, is entered at start

      transition begin : Transition
        first powerOn
        then ready;

      transition request : DispatchTransition
        first ready
        if Arrived(cp_clinician_request_bolus)
        do action {
          first start;
          then accept AadlEvent via cp_clinician_request_bolus;
          then done;
        }
        then requested;

      transition scan : Transition  // UC3's s1
        first requested
        if pumping_mode.itm.value == iPCA_Types::PumpingMode::Basal
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then scanning;

      transition not_basal : Transition  // no bolus at another rate
        first requested
        if pumping_mode.itm.value != iPCA_Types::PumpingMode::Basal
        then ready;

      transition scanned : DispatchTransition  // UC3's s2
        first scanning
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then send new AadlEvent() via authenticate_clinician;
          then done;
        }
        then authenticating;

      transition pass : DispatchTransition
        first authenticating
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass {
            @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Press_Start_To_Begin_Bolus {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Press_Start_To_Begin_Bolus >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then authenticated;

      transition fail : DispatchTransition
        first authenticating
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail {
            @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Clinician_Not_Authenticated >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then ready;

      transition start_ : DispatchTransition  // UC3.2
        first authenticated
        if Arrived(start_button_pressed)
        do action {
          first start;
          then accept AadlEvent via start_button_pressed {
            @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::No_Message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::No_Message >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then started;

      transition begin_bolus : Transition
        first started
        if pumping_mode.itm.value == iPCA_Types::PumpingMode::Basal
        do action {
          first start;
          then send new AadlEvent() via clinician_request_bolus;
          then done;
        }
        then ready;

      transition rate_changed : Transition  // no bolus at another rate
        first started
        if pumping_mode.itm.value != iPCA_Types::PumpingMode::Basal
        then ready;

      transition stall : DispatchTransition  // EC24
        first authenticated
        if Timeout(authentication_pass, props.Inactivity_Timeout_s)
        do action {
          first start;
          then send new AadlEvent() via long_pause {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Inactivity_Timeout >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then timed_out;

      transition displayed : DispatchTransition
        first timed_out
        if Timeout(long_pause, props.Inactivity_Display_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::No_Message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::No_Message >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then ready;

      transition no_badge : DispatchTransition  // no badge was scanned
        first scanning
        if Timeout(do_scan, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::No_Message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::No_Message >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then ready;

      transition no_answer : DispatchTransition  // no answer from the security subsystem
        first authenticating
        if Timeout(authenticate_clinician, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::No_Message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::No_Message >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then ready;

      transition stop_scanning : DispatchTransition
        first scanning
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed;
          then done;
        }
        then ready;

      transition stop_authenticating : DispatchTransition
        first authenticating
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed;
          then done;
        }
        then ready;

      transition stop_authenticated : DispatchTransition
        first authenticated
        if Arrived(stop_button_pressed)
        do action {
          first start;
          then accept AadlEvent via stop_button_pressed;
          then done;
        }
        then ready;
    }
  }

  //calculates the volume of drug left in the reservoir (added 2026-12-30)
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Reservoir_Volume_Tracker :> Thread {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    port vial_loaded : BLESS_Types::'~BooleanPort' {
      doc /* from Boss_Thread:  the drug's vial is in the reservoir */ }
    port prescription : iPCA_Types::'~PrescriptionPort' {
      doc /* what the drug's label says:  its initial_volume is the vial's.  From where
        * Prescription_Checker's comes, whose port asserts that it is PATIENT_PRESCRIPTION */
    }
    port upstream_flow_rate : iPCA_Types::'~FlowRatePort' {
      doc /* the flow the upstream monitor measures, out of the reservoir:  priming's too */
      @Assert{k=AssertKind::value; f="<< upstream_flow_rateValue : := "+
        "realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>";}
    }
    port low_reservoir : EventPort {
      doc /* little drug is left:  to Alarm_Thread, which warns, and to Boss_Thread */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>";}
    }
    port empty_reservoir : EventPort {
      doc /* (almost) no drug is left:  to Alarm_Thread, which stops the pump, and to Boss_Thread */
      @Assert{k=AssertKind::guaranty; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";}
    }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Periodic);
    attribute :>> Period = props.PCA_Period;
    attribute period_s : Domain::DurationInSeconds = props.PCA_Period_s {
      doc /* Period, in seconds */ }
  }

  #whitebox part def 'Reservoir_Volume_Tracker.i' :> Reservoir_Volume_Tracker {
    doc
    /*
     * The reservoir has nothing to measure its contents with (R5.8.0(2)), so this calculates them,
     * for EC20 and EC21 (2026-12-30).  When Boss_Thread says the vial is in, on the door's closing
     * (UC1.10b), it takes the volume the drug's label gives, and each PCA_Period, 5 ms (decided 2026-12-30),
     * takes from it the flow the upstream monitor measures then, for as long, whatever the pump is doing, priming too.  The
     * upstream one (decided 2026-12-30), as it measures what leaves the reservoir, and doesn't fail
     * with what finds air in the line, the downstream one.
     *   - It tells Alarm_Thread and Boss_Thread once when less than Low_Reservoir_Volume, 1 ml, is
     *     left, and once when less than Empty_Reservoir_Volume, 0.5 ml, is.
     *   - It tells them only while drug flows, more than Least_Measured_Flow_Rate, as R5.8.0(9) and (10)
     *     say, "an infusion is in progress".  A vial that begins with too little is told of as
     *     priming begins, which Rate_Controller stops for an alarm or a warning;  told
     *     earlier, before Rate_Controller listens for alarms, it would have no effect.
     *   - The door opened and closed again during an infusion does not start it over:  only a vial
     *     loaded at UC1.10 does.  Flushing liquid is not counted:  Boss_Thread says at UC8.2 that the
     *     vial is to be replaced.
     *   - It is dispatched each period, so it has no in event port, and vial_loaded is data.  Up to
     *     5 ms pass before it sees the vial;  priming can't begin for 20 s (UC1_11).
     *
     * How far off it may be is not proved.  The sensor's tolerance, 1 % of the flow, makes it up to 1 % of
     * the drug used off, 0.3 ml after 30 ml.  A sample may count up to a period of flow too little or too
     * much at each change of rate, under 0.001 ml at 600 ml/hr.  R5.8.0(3) allows 0.1 ml and that 1 %.  But
     * the label may be wrong, and the pump then run dry unwarned.
     *
     * d in its assertions is how many periods ago the latest sample was taken:  1 from the dispatch
     * until this period's is taken, 0 after.
     */
    @Assert{n="LEFT"; f="<< LEFT : n,d~Nat : realOf(I[[Reservoir_Volume_Tracker::volume,now]]) = "+
      "realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) - "+
      "(sumof s~Nat in 0 .. n that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + d))) * "+
      "realOf(I[[iPCA_Properties::PCA_Period,now]]) >>";
      doc /* the volume left is the label's less the flow measured at each period since the vial was
        * loaded, n of them after the first, for a period each */}
    @Assert{k=AssertKind::'assume'; n="LOW"; f="<< LOW : : "+
      "(I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff "+
      "(realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < "+
      "realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]])) >>";
      doc /* what the ghost LOW_RESERVOIR is */}
    @Assert{k=AssertKind::'assume'; n="EMPTY"; f="<< EMPTY : : "+
      "(I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff "+
      "(realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < "+
      "realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])) >>";
      doc /* what the ghost EMPTY_RESERVOIR is */}

    attribute myRx : iPCA_Types::Prescription {
      doc /* the prescription on the vial's label, its initial_volume what the vial holds */ }
    attribute volume : iPCA_Types::DrugVolume := 0.0 [SI::mL] { doc /* what is left */ }
    attribute num_samples : Natural := 0 { doc /* how many samples, after the first */ }

    state Reservoir_Volume_TrackerStates : StateMachine {
      state powerOn : InitialState;
      state no_vial : CompleteState;  /* wait for the drug */
      state look : ExecutionState;  /* is it in? */
      state enough : CompleteState {  /* wait for the next period */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
      state measure : ExecutionState {  /* this period's flow */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>";} }
      state compare : ExecutionState {  /* low?  empty? */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
      state low : CompleteState {  /* told;  wait for the next period */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
      state measure_low : ExecutionState {  /* this period's flow */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>";} }
      state compare_low : ExecutionState {  /* empty? */
        @Assert{k=AssertKind::stateAssertion; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
      state empty_ : CompleteState;  /* told;  wait for the vial to be removed */
      state look_empty : ExecutionState;  /* is it still in? */

      // powerOn, the InitialState, is entered at start

      transition begin : Transition
        first powerOn
        then no_vial;

      transition each_no_vial : DispatchTransition
        first no_vial
        if Elapsed(transitionLinkSource, period_s)
        then look;

      transition still_none : Transition
        first look
        if not vial_loaded.itm.value
        then no_vial;

      transition load : Transition  // UC1.10b:  the vial is in
        first look
        if vial_loaded.itm.value
        do action {
          first start;
          then assign myRx := prescription.itm.value {
            @Assert{k=AssertKind::post; f="<< I[[Reservoir_Volume_Tracker::myRx,now]] = "+
              "I[[prescription::itm::value,now]] >>";} }
          then assign num_samples := 0 {
            @Assert{k=AssertKind::post; f="<< I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >>";} }
          then assign volume := myRx.initial_volume - upstream_flow_rate.itm.value * props.PCA_Period;
          then done;
        }
        then compare;

      transition each_enough : DispatchTransition
        first enough
        if Elapsed(transitionLinkSource, period_s)
        then measure;

      transition take : Transition  // take this period's flow from what was left
        first measure
        if vial_loaded.itm.value
        do action {
          first start;
          then assign volume := volume - upstream_flow_rate.itm.value * props.PCA_Period {
            @Assert{k=AssertKind::post;
              f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>";} }
          then assign num_samples := num_samples + 1;
          then done;
        }
        then compare;

      transition unload : Transition  // the vial is to be replaced
        first measure
        if not vial_loaded.itm.value
        then no_vial;

      transition enough_left : Transition
        first compare
        if upstream_flow_rate.itm.value <= props.Least_Measured_Flow_Rate or
          volume >= props.Low_Reservoir_Volume
        then enough;

      transition is_low : Transition  // EC20
        first compare
        if upstream_flow_rate.itm.value > props.Least_Measured_Flow_Rate and
          volume < props.Low_Reservoir_Volume and
          volume >= props.Empty_Reservoir_Volume
        do action {
          first start;
          then send new AadlEvent() via low_reservoir {
            @Assert{k=AssertKind::post; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
          then done;
        }
        then low;

      transition is_empty : Transition  // EC21, from enough at once, by a bolus or priming
        first compare
        if upstream_flow_rate.itm.value > props.Least_Measured_Flow_Rate and
          volume < props.Low_Reservoir_Volume and
          volume < props.Empty_Reservoir_Volume
        do action {
          first start;
          then send new AadlEvent() via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";} }
          then done;
        }
        then empty_;

      transition each_low : DispatchTransition
        first low
        if Elapsed(transitionLinkSource, period_s)
        then measure_low;

      transition take_low : Transition
        first measure_low
        if vial_loaded.itm.value
        do action {
          first start;
          then assign volume := volume - upstream_flow_rate.itm.value * props.PCA_Period {
            @Assert{k=AssertKind::post;
              f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>";} }
          then assign num_samples := num_samples + 1;
          then done;
        }
        then compare_low;

      transition unload_low : Transition
        first measure_low
        if not vial_loaded.itm.value
        then no_vial;

      transition still_low : Transition
        first compare_low
        if upstream_flow_rate.itm.value <= props.Least_Measured_Flow_Rate or
          volume >= props.Empty_Reservoir_Volume
        then low;

      transition low_is_empty : Transition  // EC21
        first compare_low
        if upstream_flow_rate.itm.value > props.Least_Measured_Flow_Rate and
          volume < props.Empty_Reservoir_Volume
        do action {
          first start;
          then send new AadlEvent() via empty_reservoir {
            @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";} }
          then done;
        }
        then empty_;

      transition each_empty : DispatchTransition
        first empty_
        if Elapsed(transitionLinkSource, period_s)
        then look_empty;

      transition still_empty : Transition
        first look_empty
        if vial_loaded.itm.value
        then empty_;

      transition unload_empty : Transition
        first look_empty
        if not vial_loaded.itm.value
        then no_vial;
    }
  }

  //authenticates again a clinician who was inactive during start-up (added 2026-12-30)
  //contained by PCA_Operation::Operation_Thread_Group
  #blackbox part def Clinician_Reauthenticator :> Thread {
    doc
    /*
     * EC24, Inactivity Timeout, before infusion begins (RA(4)).  Boss_Thread, waiting for an
     * authenticated clinician to do the next step, sends long_pause after Inactivity_Timeout_s, and
     * waits.  This displays "inactivity timeout" for Inactivity_Display_s, asks for the clinician's
     * badge, and has it authenticated.  On authentication_pass, which Boss_Thread hears too, it is
     * done, and Boss_Thread asks for the step again.  If authentication fails, it says so for as long,
     * and asks again;  there is no other way out.
     *
     * With no badge scanned for Badge_Scan_Timeout_s, it asks to scan it or check the scanner
     * (RA(7)), and scans again.  With no answer from the security subsystem for Inactivity_Timeout_s,
     * it asks for the badge again.
     */
    port long_pause : '~EventPort' {
      doc /* from Boss_Thread:  the clinician has done nothing for Inactivity_Timeout_s */
      @Assert{k=AssertKind::'assume'; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";}
    }
    port do_scan : EventPort { doc /* tell scanner to scan */ }
    port scan_done : '~EventPort' { doc /* scan completed */ }
    port authenticate_clinician : EventPort { doc /* do clinician authentication */ }
    port authentication_pass : '~EventPort' { doc /* authentication passed */ }
    port authentication_fail : '~EventPort' { doc /* authentication failed */ }
    port display_message : iPCA_Types::MessageEventPort {
      doc /* message to be displayed on control panel */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);
  }

  #whitebox part def 'Clinician_Reauthenticator.i' :> Clinician_Reauthenticator {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Clinician_Reauthenticator_States : StateMachine {
      state powerOn : InitialState;
      state ready : CompleteState;  /* the clinician is not inactive */
      state timed_out : CompleteState;  /* "inactivity timeout" is displayed */
      state scanning : CompleteState;  /* wait for a badge */
      state authenticating : CompleteState;
      state refused : CompleteState;  /* "clinician not authenticated" is displayed */

      // powerOn, the InitialState, is entered at start

      transition begin : Transition
        first powerOn
        then ready;

      transition pause : DispatchTransition
        first ready
        if Arrived(long_pause)
        do action {
          first start;
          then accept AadlEvent via long_pause {
            @Assert{k=AssertKind::post; f="<< long_pause@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Inactivity_Timeout >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then timed_out;

      transition ask : DispatchTransition
        first timed_out
        if Timeout(long_pause, props.Inactivity_Display_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then scanning;

      transition scanned : DispatchTransition
        first scanning
        if Arrived(scan_done)
        do action {
          first start;
          then accept AadlEvent via scan_done {
            @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
          then send new AadlEvent() via authenticate_clinician;
          then done;
        }
        then authenticating;

      transition check_scanner : DispatchTransition  // RA(7)
        first scanning
        if Timeout(do_scan, props.Badge_Scan_Timeout_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge_Or_Check_Scanner >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge_Or_Check_Scanner >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then scanning;

      transition pass : DispatchTransition  // Boss_Thread asks for the step again
        first authenticating
        if Arrived(authentication_pass)
        do action {
          first start;
          then accept AadlEvent via authentication_pass;
          then done;
        }
        then ready;

      transition fail : DispatchTransition
        first authenticating
        if Arrived(authentication_fail)
        do action {
          first start;
          then accept AadlEvent via authentication_fail {
            @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
          then assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Clinician_Not_Authenticated >>";} }
          then send display_message.itm via display_message;
          then done;
        }
        then refused;

      transition ask_again : DispatchTransition
        first refused
        if Timeout(authentication_fail, props.Inactivity_Display_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then scanning;

      transition no_answer : DispatchTransition  // from the security subsystem
        first authenticating
        if Timeout(authenticate_clinician, props.Inactivity_Timeout_s)
        do action {
          first start;
          then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send display_message.itm via display_message {
            @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
              "Message::Scan_Badge >>";} }
          then send new AadlEvent() via do_scan;
          then done;
        }
        then scanning;
    }
  }
}
