import PO
import NotTooSoon
import WholeSystem
open SFS PO
set_option linter.unusedSectionVars false

/-!
# ModelExists:  the whole system's assumptions can all hold

`WholeSystem.OpenPCA_correct (M : Model) : Correct M` says nothing if no `Model` exists:  a `Model`
carries every part's assumptions (`Env.assume`), the wiring between them, and the pump's contract.
This file builds one, so those assumptions do not contradict each other.

**What it needs.**  A `Model`'s assumptions are about features' values, `I[[d::f,t]]`, which read
`SFS.featureAccess`:  one fixed function, opaque (`SFS.featureAccessModel`), of which SFS.lean says
only that its values change at ticks.  So whether a `Model` exists cannot be settled from SFS.lean alone:  were every feature
always without a value, `KVO_Rate = 1 / 3600000000` would be false, and there would be none (`no_model`).
`model_exists` takes as its hypothesis that feature access is *rich* -- whatever values are given to
the features, some occurrence has them (`Function.Surjective featureAccess`) -- and `rich_exists`
proves that some function is.  Together:  the assumptions are consistent.

**The witness** is one pump, not a different one for each part:  every part reads the same ghosts
(`iPCA_Assertions`) and properties (`iPCA_Properties`), with the same values (`model_shares`), also
where `Model` does not ask it.  It has a prescription within its drug's limits, infusing at its
basal rate.  Nor do its assumptions hold for want of events:  the ports `atStart` marks each have an
event at the start -- the patient's button, an overheated pump, Alarm_Thread's
`stop_pumping_completely`, which arrives at the pump's `halt` (`model_stops`) -- and what is assumed
of them holds.  The other ports (`never`) have none, and what is assumed on their events is
true for that reason only.

**What it does not show:**  that the parts' state machines have runs of any length in it (`Correct`
is about every run of each).  `PrimeTimeout.lean` and `Timeouts.lean` give Rate_Controller and
Power_Control some, in this model with other `Story`s.
-/

namespace ModelExists

/-! ## Feature access -/

/-- Some feature access is rich. -/
theorem rich_exists :
    ∃ fa : Occurrence → KerML.Root.Element → Occurrence, Function.Surjective fa := by
  classical
  obtain ⟨g, hg⟩ := (item_reals : ∃ f : ℝ → Item, Function.Injective f)
  have : Infinite Item := Infinite.of_injective g hg
  have : Countable String :=
    (show Function.Injective (fun s : String => enumCode s "") from
      fun _ _ h => (enumCode_injective h).1).countable
  have : Countable KerML.Root.Element :=
    (show Function.Injective (fun e : KerML.Root.Element =>
        (e.elementId, e.aliasIds, e.declaredName, e.declaredShortName)) by
      rintro ⟨⟩ ⟨⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl).countable
  obtain ⟨j⟩ : Cardinal.mk (KerML.Root.Element × Item) ≤ Cardinal.mk Item := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le (Cardinal.aleph0_le_mk Item)
      (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk Item)) le_rfl
  refine ⟨fun o e => ⟨fun t => {x | j (e, x) ∈ o t}, o.discrete.map fun s => {x | j (e, x) ∈ s}⟩,
    fun v => ⟨⟨fun t => {y | ∃ e x, j (e, x) = y ∧ x ∈ v e t}, fun t1 t2 hle hno => ?_⟩, ?_⟩⟩
  · simp only [(v _).discrete t1 t2 hle hno]
  funext e
  ext t x
  constructor
  · rintro ⟨e', x', hj, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (j.injective hj)
    exact hx
  · exact fun hx => ⟨e, x, rfl, hx⟩

variable (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

/-- The feature named `s`. -/
def el (s : String) : KerML.Root.Element := { elementId := s }

/-- The first occurrence listed under `s`, or `d`. -/
def look (d : Occurrence) : List (String × Occurrence) → String → Occurrence
  | [], _ => d
  | (n, v) :: l, s => if s = n then v else look d l s

/-- The value `s` at every instant. -/
def const (s : Set Item) : Occurrence := Occurrence.const s

theorem const_apply (s : Set Item) (t : Time) : (Occurrence.const s) t = s := rfl

noncomputable def yes : Occurrence := const trueItem
noncomputable def no : Occurrence := const falseItem
noncomputable def real (r : ℝ) : Occurrence := const (ofReal r)
noncomputable def int (z : ℤ) : Occurrence := const (ofInt z)

/-- An occurrence whose features have the values listed, `false` where none is. -/
noncomputable def obj (l : List (String × Occurrence)) : Occurrence :=
  Function.surjInv h fun e => look no l e.elementId

theorem access_obj (l : List (String × Occurrence)) (s : String) :
    featureAccess (obj h l) (el s) = look no l s :=
  congrFun (Function.surjInv_eq h _) (el s)

/-- A set of seconds, as a value. -/
noncomputable def times (E : Set ℝ) : Occurrence := const {x | ∃ r ∈ E, ofReal r = {x}}

/-- An event at the start only. -/
def atStart : Set ℝ := {0}
/-- No events. -/
def never : Set ℝ := ∅

/-- A port:  the seconds at which it has an event, and its value `itm.value`. -/
noncomputable def port (E : Set ℝ) (value : Occurrence) : Occurrence :=
  obj h [("event", times E), ("itm", obj h [("value", value)])]

/-- A port whose events are dispatched on:  `queue` is what is in its buffer. -/
noncomputable def dispatchPort (E : Set ℝ) (queue : Occurrence) : Occurrence :=
  obj h [("event", times E), ("itm", obj h [("value", no)]),
    ("incomingBuffer", obj h [("elements", queue)])]

/-! ## The values -/

/-- `x` ml per hour, in m³/s, as formulas read a `FlowRate`. -/
noncomputable def mlph (x : ℝ) : ℝ := x / 3600000000
/-- `x` ml, in m³, as formulas read a `DrugVolume`. -/
noncomputable def ml (x : ℝ) : ℝ := x / 1000000

open Classical in
/-- Why the pump pumps as it does, for a last action. -/
noncomputable def modeFor (a : Set Item) : Set Item :=
  if a = enumItem "LastAction" "SafetyStopPump" ∨ a = enumItem "LastAction" "StopButton" ∨
    a = enumItem "LastAction" "EndPriming" then enumItem "PumpingMode" "Off"
  else if a = enumItem "LastAction" "KVOcommand" ∨ a = enumItem "LastAction" "KVOalarm" ∨
    a = enumItem "LastAction" "TooMuchJuice" then enumItem "PumpingMode" "KVO"
  else if a = enumItem "LastAction" "PatientButton" then enumItem "PumpingMode" "Patient_Bolus"
  else if a = enumItem "LastAction" "StartSquareBolus" ∨
    a = enumItem "LastAction" "ResumeSquareBolus" then enumItem "PumpingMode" "Clinician_Bolus"
  else if a = enumItem "LastAction" "StartPriming" then enumItem "PumpingMode" "Priming"
  else enumItem "PumpingMode" "Basal"

open Classical in
/-- The infusion rate for a last action, with this pump's prescription:  a patient's bolus at 60 ml
per hour and a clinician's of 1 ml over 900 s, 4 ml per hour, are each with the basal 2. -/
noncomputable def rateFor (a : Set Item) : ℝ :=
  if a = enumItem "LastAction" "SafetyStopPump" ∨ a = enumItem "LastAction" "StopButton" ∨
    a = enumItem "LastAction" "EndPriming" then 0
  else if a = enumItem "LastAction" "KVOcommand" ∨ a = enumItem "LastAction" "KVOalarm" ∨
    a = enumItem "LastAction" "TooMuchJuice" then mlph 1
  else if a = enumItem "LastAction" "PatientButton" then mlph 62
  else if a = enumItem "LastAction" "StartSquareBolus" ∨
    a = enumItem "LastAction" "ResumeSquareBolus" then mlph 6
  else if a = enumItem "LastAction" "StartPriming" then mlph 600
  else mlph 2

/-- Two last actions are the same if their names are. -/
theorem action_iff (a b : String) :
    enumItem "LastAction" a = enumItem "LastAction" b ↔ a = b :=
  ⟨fun e => (enumItem_injective _ _ _ _ e).2, fun e => e ▸ rfl⟩

/-- What may differ from one use of the pump to another, or change in one:  when the ports
Rate_Controller dispatches on have events (`...At`, in seconds), and what waits in their buffers;
when the pump overheats, so that Alarm_Thread stops it;  the patient's button;  and what
Rate_Controller computes:  its last action, the infusion rate it commands, the duration of a
patient's bolus, what remains of a clinician's, and when that last began or resumed.  The assumptions constrain the button and the overheating, and, at each whole second, when
Max_Drug_Per_Hour_Watcher samples it, the rate:  it is the one for the last action.  There is a
`Model` for each `Story` (`model h S`);  the other values are constant. -/
structure Story where
  infusingAt : Set ℝ
  primingAt : Set ℝ
  requestAt : Set ℝ
  bolusAt : Set ℝ
  alarmAt : Set ℝ
  /-- in the buffers of `begin_infusion`, `begin_priming`, `patient_request_not_too_soon` and
  `cp_clinician_request_bolus` -/
  infusing : Occurrence
  priming : Occurrence
  request : Occurrence
  bolus : Occurrence
  button : Occurrence
  overheated : Occurrence
  lastAction : Occurrence
  rate : Occurrence
  pbDuration : Occurrence
  squareRemaining : Occurrence
  tla : Occurrence
  /-- a request is the patient's button pressed, and not within 15 minutes after another -/
  request_ok : ∀ t : Time, seconds t ∈ requestAt → button t = trueItem ∧
    ∀ u : Time, seconds t - 900 < seconds u → seconds u < seconds t → button u ≠ trueItem
  alarm_ok : ∀ t : Time, seconds t ∈ alarmAt → overheated t = trueItem
  /-- the rate at the last whole second, frozen at the watcher's port, changes only at ticks -/
  rate_sampled : Discrete fun t => rate (ago 1 t 0)
  /-- so does the last action when the last 5 ms period started, for Flow_Rate_Checker's ports -/
  action_sampled : Discrete fun t => lastAction (ago 0.005 t 0)
  rate_ok : ∀ t : Time, microstep t = 0 → realOf (rate t) = rateFor (lastAction t)

noncomputable def basal : Occurrence := real (mlph 2)
noncomputable def pbr : Occurrence := real (mlph 60)
noncomputable def sbr : Occurrence := real (mlph 4)
noncomputable def vtb : Occurrence := real (ml 1)
/-- A clinician's bolus lasts 900 s:  1 ml at the typical rate, and the least it may last.  No
clinician chooses another. -/
noncomputable def sdur : Occurrence := real 900
noncomputable def mdh : Occurrence := real (ml 10)
noncomputable def mtbb : Occurrence := real 900
noncomputable def drugCode : Occurrence := int 42

/-- The story in which nothing changes:  infusing at the basal rate, everything that happens
happening at the start. -/
noncomputable def steady : Story where
  infusingAt := atStart
  primingAt := atStart
  requestAt := atStart
  bolusAt := never
  alarmAt := atStart
  infusing := const ∅
  priming := const ∅
  request := const ∅
  bolus := const ∅
  button := yes
  overheated := yes
  lastAction := const (enumItem "LastAction" "ResumeBasal")
  rate := basal
  pbDuration := real 60
  squareRemaining := real 900
  tla := real 0
  request_ok := fun t ht => ⟨rfl, fun u _ hu => by
    have ht : seconds t = 0 := ht
    linarith [seconds_nonneg u]⟩
  alarm_ok := fun _ _ => rfl
  rate_sampled := discrete_const _
  action_sampled := discrete_const _
  rate_ok := fun t _ => (realOf_ofReal (mlph 2)).trans (by
    show mlph 2 = rateFor (enumItem "LastAction" "ResumeBasal")
    simp [rateFor, action_iff])

variable (S : Story)

/-- The prescription. -/
noncomputable def rx : Occurrence :=
  obj h [("code", drugCode), ("vtbi_feature", vtb), ("basal_flow_rate", basal),
    ("patient_bolus_rate_feature", pbr), ("max_drug_per_hour_feature", mdh),
    ("minimum_time_between_bolus_feature", mtbb)]

/-- The drug's record, within whose limits the prescription is. -/
noncomputable def record : Occurrence :=
  obj h [("code", drugCode), ("square_bolus_rate_typical", sbr),
    ("vtbi_lower_hard", real 0), ("vtbi_lower_soft", real (ml 0.5)),
    ("vtbi_upper_soft", real (ml 2)), ("vtbi_upper_hard", real (ml 5)),
    ("basal_rate_lower_hard", real 0), ("basal_rate_lower_soft", real (mlph 1)),
    ("basal_rate_upper_soft", real (mlph 5)), ("basal_rate_upper_hard", real (mlph 10)),
    ("patient_bolus_rate_upper_soft", real (mlph 90)),
    ("patient_bolus_rate_upper_hard", real (mlph 120))]

noncomputable def library : Occurrence := obj h [("records", obj h [("code", drugCode)])]
noncomputable def eventLog : Occurrence := obj h [("records", int 7)]
/-- The event log's first record. -/
noncomputable def newEvent : Occurrence :=
  ⟨fun t => seqIndex (seqAt (int 7) t) 1, (seqAt_discrete _).map (seqIndex · 1)⟩

/-- `iPCA_Assertions`' ghosts.  `MAX_DOSE_INFUSED`, `PRIME_FAIL` and `DRUG_NOT_IN_LIBRARY` are true
throughout:  what is assumed of each is only that it is true when the hour's drug is at its limit, when priming
is not stopped in time, or when no record has the drug's code, and here no part is told of any. -/
noncomputable def ghosts : Occurrence :=
  obj h [("RxOKAY", yes), ("MAX_DOSE_INFUSED", yes), ("PRIME_FAIL", yes),
    ("DRUG_NOT_IN_LIBRARY", yes),
    ("PATIENT_BUTTON_REQUEST", S.button), ("PUMP_OVERHEATED", S.overheated),
    ("MINIMUM_TIME_BETWEEN_BOLUS", mtbb), ("LAST_ACTION_A", S.lastAction),
    ("MAX_DRUG_PER_HOUR", mdh), ("PATIENT_BOLUS_RATE", pbr), ("SQUARE_BOLUS_RATE", sbr),
    ("SQUARE_BOLUS_DURATION", sdur),
    ("BASAL_RATE", basal), ("PRESCRIBED_VTBI", vtb), ("INFUSION_RATE", S.rate),
    ("DRUG_LIBRARY", library h), ("DRUG_CODE", drugCode), ("PATIENT_PRESCRIPTION", rx h),
    ("EVENT_LOG", eventLog h), ("NEW_EVENT_RECORD", newEvent),
    ("DRUG_IN_LAST_HOUR", real 0), ("MEASURED_FLOW_RATE", S.rate),
    ("UPSTREAM_FLOW_RATE", S.rate),
    ("BATTERY_VOLTAGE", real 3.7), ("BATTERY_CURRENT", real 0), ("POWER_VOLTAGE", real 5),
    ("FIRST_OF_THREE", real (-1200))]

/-- `iPCA_Properties`. -/
noncomputable def properties : Occurrence :=
  obj h [("Prime_Rate", real (mlph 600)), ("Max_Rate", real (mlph 600)),
    ("Maximum_Bolus_Duration", real 21600), ("KVO_Rate", real (mlph 1)), ("Samples_Per_Hour", int 3600),
    ("Near_Max_Drug_Per_Hour_Factor", real 0.95),
    ("Drug_Library_Size", int 500), ("Event_Log_Size", int 1500), ("Defective_Battery_Voltage", real 0.5),
    ("Low_Battery_Voltage", real 1.5), ("Minimum_Power_Voltage", real 4),
    ("Maximum_Power_Voltage", real 6),
    ("Commanded_Drug_Flow_Rate_Tolerance", real (mlph 0.5)),
    ("Measured_Drug_Flow_Rate_Tolerance", real 0.01),
    ("PCA_Period", real 0.005), ("Least_Measured_Flow_Rate", real (mlph 0.1)), ("Basal_Flow_Periods", int 60000),
    ("Patient_Bolus_Flow_Periods", int 2000), ("Clinician_Bolus_Flow_Periods", int 12000),
    ("Free_Flow_Factor", int 2), ("Flow_Settling_Periods", int 200),
    ("Power_Failure_Voltage", real 1), ("Alert_Sequence_Period_s", real 600),
    ("Low_Reservoir_Volume", real (ml 1)), ("Empty_Reservoir_Volume", real (ml 0.5))]

noncomputable def rateController : Occurrence :=
  obj h [("la", S.lastAction), ("pb_duration", S.pbDuration),
    ("square_duration", sdur), ("square_remaining", S.squareRemaining), ("tla", S.tla),
    ("PATIENT_BOLUS_RATE", pbr), ("SQUARE_BOLUS_RATE", sbr),
    ("BASAL_RATE", basal), ("PRESCRIBED_VTBI", vtb)]
noncomputable def bolusChecker : Occurrence :=
  obj h [("MINIMUM_TIME_BETWEEN_BOLUS", mtbb), ("bolus_allowed", yes)]
noncomputable def prescriptionChecker : Occurrence :=
  obj h [("myRx", rx h), ("myDrugRecord", record h)]
noncomputable def libraryThread : Occurrence :=
  obj h [("dl", library h), ("dc", int 0), ("k", int 0)]
noncomputable def loggerThread : Occurrence :=
  obj h [("log", int 7), ("event_count", int 1), ("overwritten", int 0), ("pending", no)]
noncomputable def powerControl : Occurrence := obj h [("period_s", real 60)]
/-- No alert-stop-start sequence yet. -/
noncomputable def sequenceWatcher : Occurrence :=
  obj h [("latest", real (-600)), ("one_before", real (-1200))]
noncomputable def alarmSignals : Occurrence :=
  obj h [("choice", const (enumItem "AlarmInactivation" "On")), ("by_network", no)]
noncomputable def watcher : Occurrence :=
  obj h [("num_samples", int 0), ("total", real 0), ("period_s", real 1)]

/-- 5 ml left, whatever flows:  more than the story takes. -/
noncomputable def reservoirTracker : Occurrence :=
  obj h [("volume", real (ml 5)), ("num_samples", int 0), ("period_s", real 1)]

/-- The rate as Max_Drug_Per_Hour_Watcher's `infusion_flow_rate` has it:  frozen at its dispatch,
each whole second. -/
noncomputable def sampled : Occurrence := ⟨fun t => S.rate (ago 1 t 0), S.rate_sampled⟩

/-- The rate and mode as Flow_Rate_Checker's ports have them:  frozen at its dispatch, each 5 ms. -/
noncomputable def checked : Occurrence :=
  ⟨fun t => ofReal (rateFor (S.lastAction (ago 0.005 t 0))),
    S.action_sampled.map fun a => ofReal (rateFor a)⟩
noncomputable def checkedMode : Occurrence :=
  ⟨fun t => modeFor (S.lastAction (ago 0.005 t 0)), S.action_sampled.map modeFor⟩
/-- What Rate_Controller sends:  the mode for its last action. -/
noncomputable def mode : Occurrence :=
  ⟨fun t => modeFor (S.lastAction t), S.lastAction.discrete.map modeFor⟩
/-- The flow is always the rate commanded, so there is never a fault. -/
noncomputable def flowChecker : Occurrence :=
  obj h [("last_mode", checkedMode S), ("last_setting", checked S), ("MODE", checkedMode S),
    ("SETTING", checked S), ("MEASURED", checked S), ("num_settled", int 1), ("num_over", int 0),
    ("num_under", int 0)]

/-! ## Events and arrivals -/

/-- The seconds at which port `p` has events. -/
def eventTimes (p : Occurrence) : Set ℝ :=
  {r | ofReal r ⊆ featureAccess p (el "event") start}

/-- Each port has events at its seconds, those at which something can happen (`isTick`):  each
occurs at the first instant at those seconds, and no port has another. -/
@[reducible] def events : PortEventFn where
  PortEvent p t := seconds t ∈ eventTimes p ∧ isTick (instant (seconds t))
  portEvent_seconds hs := by rw [hs]
  Occurs p t := seconds t ∈ eventTimes p ∧ isTick t ∧ microstep t = 0
  occurs_portEvent := fun ⟨hp, ht, hm⟩ => ⟨hp, by rw [instant_seconds _ hm]; exact ht⟩
  portEvent_occurs := fun {_ t} ⟨hp, ht⟩ =>
    have hs : seconds (instant (seconds t)) = seconds t :=
      seconds_instant (seconds_nonneg t) (seconds_le_now t)
    ⟨instant (seconds t), hs, by rw [hs]; exact hp, ht, microstep_instant _⟩
  occurs_isTick := fun ⟨_, ht, _⟩ => ht

/-- Each of those events is an arrival. -/
@[reducible] def arrivals : @ArrivalFn events :=
  letI := events
  { Arrives := Occurs
    arrives_occurs := id }

attribute [local instance] events arrivals

theorem mem_times (E : Set ℝ) (r : ℝ) (t : Time) : ofReal r ⊆ times E t ↔ r ∈ E := by
  show {realItem r} ⊆ {x | ∃ r ∈ E, ofReal r = {x}} ↔ r ∈ E
  rw [Set.singleton_subset_iff]
  exact ⟨fun ⟨_, hr, e⟩ => ofReal_injective (e.trans rfl) ▸ hr, fun hr => ⟨r, hr, rfl⟩⟩

theorem not_never (r : ℝ) : r ∈ never ↔ False := Iff.rfl

theorem eventTimes_port (E : Set ℝ) (v : Occurrence) : eventTimes (port h E v) = E := by
  ext r
  simp [eventTimes, port, access_obj, look, mem_times]
theorem eventTimes_dispatchPort (E : Set ℝ) (q : Occurrence) :
    eventTimes (dispatchPort h E q) = E := by
  ext r
  simp [eventTimes, dispatchPort, access_obj, look, mem_times]

theorem isTick_start : isTick start := ⟨0, ticks_zero⟩
theorem instant_zero : instant 0 = start := by
  rw [← seconds_start, instant_seconds _ microstep_start]

/-- A port has an event at the start, if at 0 seconds. -/
theorem occurs_start {p : Occurrence} (hp : 0 ∈ eventTimes p) : Occurs p start :=
  ⟨hp, isTick_start, microstep_start⟩

/-! ## The assumptions, read -/

/-- `«now»@p`:  a port has an event at the instants at its seconds. -/
theorem event_at (E : Set ℝ) (v : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (port h E v)) t ↔
      seconds t ∈ E ∧ isTick (instant (seconds t)) := by
  show seconds t ∈ eventTimes _ ∧ _ ↔ _
  rw [eventTimes_port]
theorem event_dispatch (E : Set ℝ) (q : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (dispatchPort h E q)) t ↔
      seconds t ∈ E ∧ isTick (instant (seconds t)) := by
  show seconds t ∈ eventTimes _ ∧ _ ↔ _
  rw [eventTimes_dispatchPort]
theorem event_yes (v : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (port h atStart v)) t ↔ seconds t = 0 := by
  rw [event_at]
  exact ⟨fun e => e.1, fun e => ⟨e, by rw [e, instant_zero]; exact isTick_start⟩⟩
theorem event_no (v : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (port h never v)) t ↔ False := by
  rw [event_at]
  exact ⟨fun e => e.1, False.elim⟩

theorem conj_iff (a b : Prop) : Assert.DSLAnd.conj a b = (a ∧ b) := rfl
theorem disj_iff (a b : Prop) : Assert.DSLOr.disj a b = (a ∨ b) := rfl
theorem neg_iff (a : Prop) : Assert.DSLNot.neg a = ¬ a := rfl
theorem eq_iff {α : Type} (a b : α) : Assert.DSLEq.eq a b = (a = b) := rfl
theorem le_iff (a b : ℝ) : Assert.DSLLe.le a b = (a ≤ b) := rfl
theorem lt_iff (a b : ℝ) : Assert.DSLLt.lt a b = (a < b) := rfl
theorem le_int (a b : Set Item) : Assert.DSLLe.le a b = IntLe a b := rfl

theorem get_eq (l : List (String × Occurrence)) (s : String) (t : Time) :
    Get (obj h l) (el s) t = look no l s t := by
  rw [Get, access_obj]; rfl
theorem getIn_eq (l : List (String × Occurrence)) (f g : String) (t : Time) :
    GetIn (obj h l) (el f) (el g) t = featureAccess (look no l f) (el g) t := by
  rw [GetIn, access_obj]; rfl

/-! ## `PATIENT_REQUEST_NOT_TOO_SOON` -/

/-- The solution of its defining equation, for the ghosts' request and minimum time. -/
def NotTooSoonP : Time → Prop :=
  (NotTooSoon.unique_of_features (ghosts h S) (ghosts h S) (el "PATIENT_BUTTON_REQUEST")
    (el "MINIMUM_TIME_BETWEEN_BOLUS")).choose

theorem equation : NotTooSoon.Equation
    (fun x => Assert.DSLEq.eq (Get (ghosts h S) (el "PATIENT_BUTTON_REQUEST") x) trueItem)
    (fun x => realOf (Get (ghosts h S) (el "MINIMUM_TIME_BETWEEN_BOLUS") x)) (NotTooSoonP h S) :=
  (NotTooSoon.unique_of_features _ _ _ _).choose_spec.1

/-- A request at one of the story's seconds is not too soon. -/
theorem notTooSoon_of_request {t : Time} (ht : seconds t ∈ S.requestAt) : NotTooSoonP h S t := by
  have hb : ∀ u, Get (ghosts h S) (el "PATIENT_BUTTON_REQUEST") u = S.button u := fun u => by
    rw [ghosts, get_eq]; rfl
  have hm : realOf (Get (ghosts h S) (el "MINIMUM_TIME_BETWEEN_BOLUS") t) = 900 := by
    rw [ghosts, get_eq]
    exact (realOf_ofReal _).trans (by norm_num)
  obtain ⟨h1, h2⟩ := S.request_ok t ht
  refine (equation h S t).2 ⟨(hb t).trans h1, ?_⟩
  rintro ⟨u, hu, hut, hR⟩
  have hu : seconds t - realOf (Get (ghosts h S) (el "MINIMUM_TIME_BETWEEN_BOLUS") t)
    < seconds u := hu
  rw [hm] at hu
  exact h2 u (by linarith) hut ((hb u).symm.trans ((equation h S u).1 hR).1)

/-- Patient_Bolus_Checker's, over its port's events and its own minimum time. -/
def NotTooSoonQ : Time → Prop :=
  (NotTooSoon.unique_of_events (port h S.requestAt no) (bolusChecker h)
    (el "MINIMUM_TIME_BETWEEN_BOLUS")).choose

theorem bolusChecker_equation : NotTooSoon.Equation
    (fun x => interpAt (Assert.DSLCond.toCond (port h S.requestAt no)) x)
    (fun x => realOf (Get (bolusChecker h) (el "MINIMUM_TIME_BETWEEN_BOLUS") x))
    (NotTooSoonQ h S) :=
  (NotTooSoon.unique_of_events _ _ _).choose_spec.1

/-- Each assumption is computed:  the connectives, the events, then the features' values. -/
macro "assumption_holds" : tactic => `(tactic|
  (simp only [conj_iff, disj_iff, eq_iff, neg_iff, lt_iff, le_iff, le_int, event_yes, event_no,
     event_dispatch, event_at, not_never, false_and, not_false_iff, false_implies, true_and, and_true]
   simp [Get, GetIn, GetSeqIn, interpValAt, access_obj, look, port, dispatchPort, ghosts, properties,
     rateController, bolusChecker, prescriptionChecker, libraryThread, loggerThread, powerControl,
     sequenceWatcher, alarmSignals,
     rx, record, library, eventLog, newEvent, yes, no, real, int, const, const_apply, basal, pbr, sbr, vtb, sdur, mdh,
     mtbb, drugCode, realOf_ofReal, valNat_ofInt, intLe_ofInt,
     trueItem_ne_falseItem.symm]))

/-! ## Each part -/

/-- `Rate_Controller`'s features and assumptions. -/
noncomputable def rateControllerEnv : PCA.Env :=
  { PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, begin_infusion := dispatchPort h S.infusingAt S.infusing,
    patient_request_not_too_soon := dispatchPort h S.requestAt S.request, at_max_drug_per_hour := port h never no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST", iPCA_Assertions := ghosts h S,
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS", la := el "la",
    Rate_Controller := rateController h S, LAST_ACTION_A := el "LAST_ACTION_A",
    RxOKAY := el "RxOKAY", Samples_Per_Hour := el "Samples_Per_Hour",
    iPCA_Properties := properties h, Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    itm := el "itm", value := el "value", patient_bolus_rate := port h never pbr,
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE", square_bolus_rate := port h never sbr,
    BASAL_RATE := el "BASAL_RATE", basal_rate := port h never basal,
    PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h never vtb, Prime_Rate := el "Prime_Rate",
    KVO_Rate := el "KVO_Rate", pb_duration := el "pb_duration",
    square_duration := el "square_duration", square_remaining := el "square_remaining",
    SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION", Max_Rate := el "Max_Rate",
    Maximum_Bolus_Duration := el "Maximum_Bolus_Duration",
    minimum_time_between_bolus := port h never mtbb, cp_bolus_duration := port h never sdur,
    bolus_refused := port h never no, incomingBuffer := el "incomingBuffer",
    elements := el "elements", begin_priming := dispatchPort h S.primingAt S.priming, end_priming := port h never no,
    begin_flushing := port h never no, end_flushing := port h never no,
    halt_infusion := port h never no, network_KVO_rate := port h never no,
    hw_detected_failure := port h never no, stop_pumping_completely := port h S.alarmAt no,
    pump_at_KVO_rate := port h never no, cp_clinician_request_bolus := dispatchPort h S.bolusAt S.bolus,
    infusion_flow_rate := port h never S.rate, Pumping_Mode := port h never (mode S),
    assume := fun t => by
      refine ⟨equation h S, ?_⟩
      assumption_holds
      exact ⟨fun ht _ => notTooSoon_of_request h S ht, by norm_num [mlph], by norm_num [mlph]⟩ }

/-- `Patient_Bolus_Checker`'s features and assumptions. -/
noncomputable def bolusCheckerEnv : PBC.Env :=
  { PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonQ h S, patient_button_request := port h S.requestAt no,
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    Patient_Bolus_Checker := bolusChecker h, last_patient_bolus := el "last_patient_bolus",
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", iPCA_Assertions := ghosts h S,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST", itm := el "itm", value := el "value",
    minimum_time_between_bolus := port h never mtbb, bolus_allowed := el "bolus_allowed",
    vtbi := port h never vtb, PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    max_drug_per_hour := port h never mdh, MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    drug_in_last_hour := port h never (real 0), DRUG_IN_LAST_HOUR := el "DRUG_IN_LAST_HOUR",
    bolus_withheld := port h never no, quit := port h never no, incomingBuffer := el "incomingBuffer", elements := el "elements",
    patient_request_not_too_soon := dispatchPort h S.requestAt S.request, patient_request_too_soon := port h never no,
    assume := fun t => by
      refine ⟨bolusChecker_equation h S, ?_⟩
      assumption_holds
      exact fun ht _ => (S.request_ok t ht).1 }

/-- `Prescription_Checker`'s features and assumptions. -/
noncomputable def prescriptionCheckerEnv : PC.Env :=
  { long_pause := port h never no,
    the_drug_record := port h never (record h), drug_not_in_library := port h never no,
    confirm_soft_limit_exception := port h never no, reject_soft_limit_exception := port h never no,
    HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED", RxOKAY := el "RxOKAY", iPCA_Assertions := ghosts h S, myRx := el "myRx", code := el "code",
    Prescription_Checker := prescriptionChecker h, myDrugRecord := el "myDrugRecord",
    drug_name := el "drug_name", name := el "name", concentration := el "concentration",
    vtbi_feature := el "vtbi_feature", vtbi_lower_hard := el "vtbi_lower_hard",
    vtbi_upper_hard := el "vtbi_upper_hard", basal_flow_rate := el "basal_flow_rate",
    basal_rate_lower_hard := el "basal_rate_lower_hard",
    basal_rate_upper_hard := el "basal_rate_upper_hard",
    CLINICIAN_APPROVED_SOFT_LIMIT := el "CLINICIAN_APPROVED_SOFT_LIMIT",
    vtbi_lower_soft := el "vtbi_lower_soft", vtbi_upper_soft := el "vtbi_upper_soft",
    basal_rate_lower_soft := el "basal_rate_lower_soft",
    basal_rate_upper_soft := el "basal_rate_upper_soft",
    patient_bolus_rate_upper_hard := el "patient_bolus_rate_upper_hard",
    patient_bolus_rate_upper_soft := el "patient_bolus_rate_upper_soft",
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    patient_bolus_rate_feature := el "patient_bolus_rate_feature",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    max_drug_per_hour_feature := el "max_drug_per_hour_feature", BASAL_RATE := el "BASAL_RATE",
    PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    minimum_time_between_bolus_feature := el "minimum_time_between_bolus_feature",
    itm := el "itm", value := el "value", prescription := port h never (rx h),
    DRUG_CODE := el "DRUG_CODE", Drug_Library_Size := el "Drug_Library_Size",
    iPCA_Properties := properties h, DRUG_LIBRARY := el "DRUG_LIBRARY", records := el "records",
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", check_prescription := port h atStart no,
    quit := port h never no, incomingBuffer := el "incomingBuffer", elements := el "elements",
    get_drug_record := port h atStart drugCode, vtbi := port h never vtb,
    square_bolus_rate := port h never sbr, max_drug_per_hour := port h never mdh,
    patient_bolus_rate := port h never pbr, basal_rate := port h never basal,
    minimum_time_between_bolus := port h never mtbb, hard_limit_violated := port h never no,
    prescription_okay := port h never no, soft_limit_warning := port h never no,
    assume := fun t => by
      assumption_holds
      norm_num [mlph, ml] }

/-- `Alarm_Thread`'s features and assumptions. -/
noncomputable def alarmEnv : AT.Env :=
  { max_dose_warning := port h never no, hard_limit_violation := port h never no,
    empty_res := port h never no, low_res := port h never no, pump_hpt := port h S.alarmAt no,
    upstream_occlusion := port h never no, downstream_occlusion := port h never no,
    bubble := port h never no, priming_failure := port h never no, cp_reset_alarm := port h never no,
    drug_not_in_library := port h never no, defective_btty := port h never no,
    low_battery_warning := port h never no, voltage_oor := port h never no,
    basal_overinfusion := port h never no, bolus_overinfusion := port h never no,
    square_bolus_overinfusion := port h never no, basal_underinfusion := port h never no,
    bolus_underinfusion := port h never no, square_bolus_underinfusion := port h never no,
    bolus_withheld := port h never no, DRUG_IN_LAST_HOUR := el "DRUG_IN_LAST_HOUR",
    PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    MAX_DOSE_INFUSED := el "MAX_DOSE_INFUSED", iPCA_Assertions := ghosts h S,
    HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED", EMPTY_RESERVOIR := el "EMPTY_RESERVOIR",
    LOW_RESERVOIR := el "LOW_RESERVOIR", PUMP_OVERHEATED := el "PUMP_OVERHEATED",
    UPSTREAM_OCCLUSION := el "UPSTREAM_OCCLUSION",
    DOWNSTREAM_OCCLUSION := el "DOWNSTREAM_OCCLUSION", PRIME_FAIL := el "PRIME_FAIL",
    NO_ALARM := el "NO_ALARM", NO_WARNING := el "NO_WARNING",
    DRUG_NOT_IN_LIBRARY := el "DRUG_NOT_IN_LIBRARY", BATTERY_VOLTAGE := el "BATTERY_VOLTAGE",
    Defective_Battery_Voltage := el "Defective_Battery_Voltage", iPCA_Properties := properties h,
    Low_Battery_Voltage := el "Low_Battery_Voltage", POWER_VOLTAGE := el "POWER_VOLTAGE",
    Minimum_Power_Voltage := el "Minimum_Power_Voltage",
    Maximum_Power_Voltage := el "Maximum_Power_Voltage",
    BASAL_OVER_INFUSION := el "BASAL_OVER_INFUSION",
    BOLUS_OVER_INFUSION := el "BOLUS_OVER_INFUSION",
    SQUARE_OVER_INFUSION := el "SQUARE_OVER_INFUSION",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION", itm := el "itm", value := el "value",
    DOOR_OPEN := el "DOOR_OPEN", currentAlarm := el "currentAlarm",
    Alarm_Thread := port h never no, currentWarning := el "currentWarning", quit := port h never no,
    incomingBuffer := el "incomingBuffer", elements := el "elements", alarm := port h never no,
    warning := port h never no, pump_at_KVO_rate := port h never no, TM_FAIL := el "TM_FAIL",
    RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL", CPU_FAIL := el "CPU_FAIL",
    AIR_IN_LINE := el "AIR_IN_LINE", stop_pumping_completely := port h S.alarmAt no,
    door_opened := port h never no, supply_failure := port h never no,
    battery_backup := port h never no, no_power := port h never no,
    security_fault := port h never no, long_pause := port h never no,
    alert_stop_start := port h never no, Power_Failure_Voltage := el "Power_Failure_Voltage",
    BATTERY_CURRENT := el "BATTERY_CURRENT", SECURITY_FAULT := el "SECURITY_FAULT",
    LONG_PAUSE := el "LONG_PAUSE", FIRST_OF_THREE := el "FIRST_OF_THREE",
    Alert_Sequence_Period_s := el "Alert_Sequence_Period_s",
    issued_max_dose := el "issued_max_dose",
    issued_defective_battery := el "issued_defective_battery",
    issued_low_battery := el "issued_low_battery", issued_voltage_oor := el "issued_voltage_oor",
    issued_supply_failure := el "issued_supply_failure",
    issued_battery_backup := el "issued_battery_backup",
    issued_basal_over := el "issued_basal_over", issued_bolus_over := el "issued_bolus_over",
    issued_square_bolus_over := el "issued_square_bolus_over",
    issued_basal_under := el "issued_basal_under", issued_bolus_under := el "issued_bolus_under",
    issued_square_bolus_under := el "issued_square_bolus_under",
    pumping_mode := port h never (mode S), LAST_ACTION_A := el "LAST_ACTION_A",
    stop_button_pressed := port h never no, warning_feature := el "warning_feature",
    log_fault := port h never no, alarm_feature := el "alarm_feature",
    assume := fun t => by
      assumption_holds
      refine ⟨fun ht _ => S.alarm_ok t ht, ?_⟩
      show modeFor (S.lastAction t) = _
      unfold modeFor
      split_ifs <;> rfl }

/-- `Drug_Library_Thread`'s features and assumptions. -/
noncomputable def libraryEnv : DL.Env :=
  { load_drug_library := port h atStart (library h), get_drug_record := port h atStart drugCode,
    dl := el "dl", DRUG_NOT_IN_LIBRARY := el "DRUG_NOT_IN_LIBRARY", Drug_Library_Thread := libraryThread h, DRUG_LIBRARY := el "DRUG_LIBRARY",
    iPCA_Assertions := ghosts h S, records := el "records", code := el "code", dc := el "dc",
    k := el "k", itm := el "itm", value := el "value", DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", iPCA_Properties := properties h,
    incomingBuffer := el "incomingBuffer", elements := el "elements", quit := port h never no,
    dr := el "dr", the_drug_record := port h never (record h), no_drug_found := port h never no,
    assume := fun t => by
      assumption_holds
      exact ⟨intLe_ofInt.mpr le_rfl, rfl⟩ }

/-- `Event_Logger_Thread`'s features and assumptions. -/
noncomputable def loggerEnv : EL.Env :=
  { log_event := port h atStart newEvent, log := el "log", Event_Logger_Thread := loggerThread h,
    EVENT_LOG := el "EVENT_LOG", records := el "records", iPCA_Assertions := ghosts h S,
    event_count := el "event_count", NEW_EVENT_RECORD := el "NEW_EVENT_RECORD", itm := el "itm",
    value := el "value", get_event_log := port h never no, incomingBuffer := el "incomingBuffer",
    elements := el "elements", an_event := el "an_event", the_event_log := port h never no,
    pending := el "pending", overwritten := el "overwritten",
    Event_Log_Size := el "Event_Log_Size", iPCA_Properties := properties h,
    assume := fun t => by
      assumption_holds
      exact ⟨intLe_ofInt.mpr zero_le_one, intLe_ofInt.mpr le_rfl, rfl⟩ }

/-- `Failure_LED`'s features and assumptions. -/
noncomputable def ledEnv : FL.Env :=
  { illuminate := port h never no, stop := port h never no, itm := el "itm", value := el "value",
    POST_FAIL := el "POST_FAIL", iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL",
    ROM_FAIL := el "ROM_FAIL", CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL",
    incomingBuffer := el "incomingBuffer", elements := el "elements", light := port h never no,
    assume := fun t ht => ((event_no h no t).mp ht).elim }

/-- `Power_Control`'s features and assumptions. -/
noncomputable def powerEnv : PWC.Env :=
  { remaining_btty_time := el "remaining_btty_time", Power_Control := powerControl h,
    REMAINING_BATTERY_TIME := el "REMAINING_BATTERY_TIME", iPCA_Assertions := ghosts h S,
    itm := el "itm", value := el "value", Battery_Voltage := port h never (real 3.7),
    BATTERY_VOLTAGE := el "BATTERY_VOLTAGE", Battery_Current := port h never (real 0),
    BATTERY_CURRENT := el "BATTERY_CURRENT", Power_Voltage := port h never (real 5),
    POWER_VOLTAGE := el "POWER_VOLTAGE",
    Defective_Battery_Voltage := el "Defective_Battery_Voltage", iPCA_Properties := properties h,
    Low_Battery_Voltage := el "Low_Battery_Voltage",
    Minimum_Power_Voltage := el "Minimum_Power_Voltage",
    Maximum_Power_Voltage := el "Maximum_Power_Voltage", period_s := el "period_s",
    Using_Battery_Power := port h never no, Remaining_Battery_Time := port h never no,
    Defective_Battery := port h never no, low_battery_warning := port h never no,
    voltage_oor := port h never no,
    Power_Failure_Voltage := el "Power_Failure_Voltage", supply_failure := port h never no,
    no_power := port h never no, battery_backup := port h never no,
    assume := fun t => by
      assumption_holds
      norm_num }

/-- `Max_Drug_Per_Hour_Watcher`'s features and assumptions. -/
noncomputable def watcherEnv : MDW.Env :=
  { MAX_DOSE_INFUSED := el "MAX_DOSE_INFUSED", itm := el "itm", value := el "value", infusion_flow_rate := port h never (sampled S),
    Period := 1, INFUSION_RATE := el "INFUSION_RATE", iPCA_Assertions := ghosts h S,
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", num_samples := el "num_samples",
    Max_Drug_Per_Hour_Watcher := watcher h, LAST_ACTION_A := el "LAST_ACTION_A",
    KVO_Rate := el "KVO_Rate", iPCA_Properties := properties h,
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    Max_Rate := el "Max_Rate", PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION",
    Prime_Rate := el "Prime_Rate", BASAL_RATE := el "BASAL_RATE",
    max_drug_per_hour := port h never mdh, DRUG_IN_LAST_HOUR := el "DRUG_IN_LAST_HOUR",
    drug_in_last_hour := port h never (real 0),
    Near_Max_Drug_Per_Hour_Factor := el "Near_Max_Drug_Per_Hour_Factor",
    Samples_Per_Hour := el "Samples_Per_Hour", samples := el "samples", total := el "total",
    period_s := el "period_s", at_max_drug_per_hour := port h never no,
    near_max_drug_per_hour := port h never no,
    assume := fun t => by
      have hr := S.rate_ok (ago 1 t 0) (microstep_ago 1 t 0)
      have hs : ∀ u, (sampled S) u = S.rate (ago 1 u 0) := fun _ => rfl
      assumption_holds
      simp only [hs]
      refine ⟨trivial, ?_, ?_, hr.trans ?_, rfl⟩
      · simp [watcher, access_obj, look]
        exact (realOf_ofReal 0).symm
      · simp [watcher, access_obj, look, int, const, const_apply]
        exact intLe_ofInt.mpr le_rfl
      unfold rateFor
      split_ifs <;> first
        | rfl
        | (norm_num [mlph, ml]; done)
        | (rename_i h'; exact absurd (by norm_num [mlph, ml]) h') }

/-- `Reservoir_Volume_Tracker`'s features and assumptions. -/
noncomputable def trackerEnv : RVT.Env :=
  { LOW_RESERVOIR := el "LOW_RESERVOIR", iPCA_Assertions := ghosts h S, volume := el "volume",
    Reservoir_Volume_Tracker := reservoirTracker h,
    Low_Reservoir_Volume := el "Low_Reservoir_Volume", iPCA_Properties := properties h,
    EMPTY_RESERVOIR := el "EMPTY_RESERVOIR", Empty_Reservoir_Volume := el "Empty_Reservoir_Volume",
    num_samples := el "num_samples", itm := el "itm", value := el "value",
    prescription := port h never (rx h), Period := 0.005,
    PCA_Period := el "PCA_Period",
    upstream_flow_rate := port h never (checked S), UPSTREAM_FLOW_RATE := el "UPSTREAM_FLOW_RATE",
    myRx := el "myRx", initial_volume := el "initial_volume", vial_loaded := port h never no,
    period_s := el "period_s", low_reservoir := port h never no, empty_reservoir := port h never no,
    assume := fun t => by
      have hs : ∀ u, (checked S) u = ofReal (rateFor (S.lastAction (ago 0.005 u 0))) := fun _ => rfl
      have hm := (S.rate_ok (ago 0.005 t 0) (microstep_ago 0.005 t 0)).symm
      assumption_holds
      simp [reservoirTracker, access_obj, look, hs, real, int, const, const_apply, realOf_ofReal, ml]
      norm_num
      exact ⟨intLe_ofInt.mpr le_rfl, by norm_num at hm ⊢; exact hm⟩ }

/-- A period's start is that of the period at its start. -/
theorem ago_ago {P : ℝ} (hP : 0 < P) (t : Time) : ago P (ago P t 0) 0 = ago P t 0 := by
  have hs : seconds (ago P t 0) = ⌊seconds t / P⌋ * P := by
    have e : (((⌊seconds t / P⌋ - (0 : ℕ) : ℤ) : ℝ) * P) = (⌊seconds t / P⌋ : ℝ) * P := by simp
    rw [ago, e]
    exact seconds_instant (mul_nonneg (by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (seconds_nonneg t) hP.le)) hP.le)
      (((le_div_iff₀ hP).mp (Int.floor_le _)).trans (seconds_le_now t))
  conv_lhs => rw [ago, hs, mul_div_assoc, div_self hP.ne', mul_one, Int.floor_intCast]
  rfl

/-- `Flow_Rate_Checker`'s features and assumptions. -/
noncomputable def checkerEnv : FRC.Env :=
  { iPCA_Assertions := ghosts h S, Flow_Rate_Checker := flowChecker h S,
    iPCA_Properties := properties h, Period := 0.005,
    BASAL_OVER_INFUSION := el "BASAL_OVER_INFUSION",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_OVER_INFUSION := el "BOLUS_OVER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_OVER_INFUSION := el "SQUARE_OVER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION", LAST_ACTION_A := el "LAST_ACTION_A",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    BASAL_RATE := el "BASAL_RATE", MEASURED_FLOW_RATE := el "MEASURED_FLOW_RATE",
    Max_Rate := el "Max_Rate", PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION",
    KVO_Rate := el "KVO_Rate", Prime_Rate := el "Prime_Rate", itm := el "itm",
    value := el "value", last_mode := el "last_mode", last_setting := el "last_setting",
    MODE := el "MODE", SETTING := el "SETTING", MEASURED := el "MEASURED",
    num_settled := el "num_settled", num_over := el "num_over", num_under := el "num_under",
    Basal_Flow_Periods := el "Basal_Flow_Periods",
    Commanded_Drug_Flow_Rate_Tolerance := el "Commanded_Drug_Flow_Rate_Tolerance",
    Flow_Settling_Periods := el "Flow_Settling_Periods",
    Free_Flow_Factor := el "Free_Flow_Factor",
    Measured_Drug_Flow_Rate_Tolerance := el "Measured_Drug_Flow_Rate_Tolerance",
    Least_Measured_Flow_Rate := el "Least_Measured_Flow_Rate",
    Patient_Bolus_Flow_Periods := el "Patient_Bolus_Flow_Periods",
    Clinician_Bolus_Flow_Periods := el "Clinician_Bolus_Flow_Periods",
    period_s := el "period_s", basal_overinfusion := port h never no,
    basal_underinfusion := port h never no, bolus_overinfusion := port h never no,
    bolus_underinfusion := port h never no, square_bolus_overinfusion := port h never no,
    square_bolus_underinfusion := port h never no,
    infusion_flow_rate := port h never (checked S), pumping_mode := port h never (checkedMode S),
    downstream_flow_rate := port h never (checked S),
    assume := fun t => by
      have hm := (S.rate_ok (ago 0.005 t 0) (microstep_ago 0.005 t 0)).symm
      have hc : ∀ u, (checked S) u = ofReal (rateFor (S.lastAction (ago 0.005 u 0))) := fun _ => rfl
      have hd : ∀ u, (checkedMode S) u = modeFor (S.lastAction (ago 0.005 u 0)) := fun _ => rfl
      have ha : ago 0.005 (ago 0.005 t 0) 0 = ago 0.005 t 0 := ago_ago (by norm_num) t
      have h5 : (0 : ℝ) < mlph 0.5 := by norm_num [mlph]
      have h1 : (0 : ℝ) < mlph 0.1 := by norm_num [mlph]
      have h0 : (0 : ℝ) ≤ rateFor (S.lastAction.valueAt (ago 0.005 t 0)) := by
        unfold rateFor; split_ifs <;> norm_num [mlph, ml]
      have f1 : ∀ s ∈ ["MEASURED", "SETTING", "last_setting"], ∀ u,
          (featureAccess (flowChecker h S) (el s)).valueAt u =
            ofReal (rateFor (S.lastAction (ago 0.005 u 0))) := by
        simp [flowChecker, access_obj, look, hc]
      have f2 : ∀ s ∈ ["MODE", "last_mode"], ∀ u,
          (featureAccess (flowChecker h S) (el s)).valueAt u =
            modeFor (S.lastAction (ago 0.005 u 0)) := by
        simp [flowChecker, access_obj, look, hd]
      have f3 : ∀ s ∈ ["num_settled", "num_over", "num_under"],
          IntLe 0 ((featureAccess (flowChecker h S) (el s)).valueAt t) := by
        simp [flowChecker, access_obj, look, int, const, const_apply]
        exact ⟨intLe_ofInt.mpr zero_le_one, intLe_ofInt.mpr le_rfl⟩
      assumption_holds
      simp only [f1 "MEASURED" (by simp), f1 "SETTING" (by simp), f1 "last_setting" (by simp),
        f2 "MODE" (by simp), f2 "last_mode" (by simp), hc, hd, ha, realOf_ofReal, true_and]
      generalize hr : rateFor (S.lastAction.valueAt (ago 0.005 t 0)) = r at *
      have hO : ∀ n : ℕ, 0 < n → ∃ x : ℕ, Assert.DSLLt.lt x n ∧
          rateFor (S.lastAction.valueAt (ago 0.005 (ago 0.005 t x) 0)) ≤ r + (mlph 0.5 + r * 0.01) :=
        fun n hn => ⟨0, hn, by rw [ha, hr]; linarith⟩
      have hU : ∀ n : ℕ, 0 < n → ∃ x : ℕ, Assert.DSLLt.lt x n ∧
          r ≤ rateFor (S.lastAction.valueAt (ago 0.005 (ago 0.005 t x) 0)) + (mlph 0.5 + r * 0.01) :=
        fun n hn => ⟨0, hn, by rw [ha, hr]; linarith⟩
      refine ⟨fun _ => ⟨fun _ => hO _ (by norm_num), fun _ _ => by linarith⟩,
        fun _ => ⟨fun _ => hU _ (by norm_num), fun _ _ => by linarith⟩,
        fun _ => ⟨fun _ => hO _ (by norm_num), fun _ _ => by linarith⟩,
        fun _ => ⟨fun _ => hU _ (by norm_num), fun _ _ => by linarith⟩,
        fun _ => ⟨fun _ => hO _ (by norm_num), fun _ _ => by linarith⟩,
        fun _ => ⟨fun _ => hU _ (by norm_num), fun _ _ => by linarith⟩,
        le_of_eq_of_le Nat.cast_zero h0, f3 _ (by simp), f3 _ (by simp), f3 _ (by simp), ?_, hm, ?_, by norm_num [mlph], rfl, rfl,
        rfl, by norm_num [mlph], rfl, rfl⟩
      · rw [← hr]
        unfold rateFor
        split_ifs <;> first
          | rfl
          | (norm_num [mlph, ml]; done)
          | (rename_i h'; exact absurd (by norm_num [mlph, ml]) h')
      · unfold modeFor
        split_ifs <;> rfl }

/-- A port with no events never times out:  there is none to time from. -/
theorem no_timeout (v : Occurrence) (d : ℝ) (t : Time) : ¬ TimedOut {port h never v} d t := by
  rintro ⟨⟨q, rfl, u, -, hu⟩, -⟩
  have h1 := hu.1
  rw [eventTimes_port] at h1
  exact h1

/-- `Alarm_Signal_Thread`'s features and assumptions. -/
noncomputable def signalsEnv : ASG.Env :=
  { by_network := el "by_network", Alarm_Signal_Thread := alarmSignals h, choice := el "choice",
    cp_inactivation := port h never no, network_inactivation := port h never no,
    incomingBuffer := el "incomingBuffer", elements := el "elements",
    network_lost := port h never no, stop_button_pressed := port h never no,
    alarm_signals := port h never no, itm := el "itm", value := el "value",
    assume := fun t => by
      assumption_holds }

/-- `Alert_Sequence_Watcher`'s features and assumptions. -/
noncomputable def sequencesEnv : ASW.Env :=
  { alarm := port h never no, warning := port h never no, one_before := el "one_before",
    Alert_Sequence_Watcher := sequenceWatcher h, FIRST_OF_THREE := el "FIRST_OF_THREE",
    iPCA_Assertions := ghosts h S, Alert_Sequence_Period_s := el "Alert_Sequence_Period_s",
    iPCA_Properties := properties h, incomingBuffer := el "incomingBuffer",
    elements := el "elements", stop_button_pressed := port h never no,
    start_button_pressed := port h never no, itm := el "itm", value := el "value",
    latest := el "latest", alert_stop_start := port h never no,
    assume := fun t => by
      assumption_holds
      norm_num }

/-- `Clinician_Bolus_Authorizer`'s features and assumptions. -/
noncomputable def authorizerEnv : CBA.Env :=
  { cp_clinician_request_bolus := port h never no, authentication_pass := port h never no,
    LONG_PAUSE := el "LONG_PAUSE", iPCA_Assertions := ghosts h S, itm := el "itm",
    value := el "value", pumping_mode := port h never (mode S),
    LAST_ACTION_A := el "LAST_ACTION_A", incomingBuffer := el "incomingBuffer",
    elements := el "elements", stop_button_pressed := port h never no, do_scan := port h never no,
    scan_done := port h never no, authenticate_clinician := port h never no,
    authentication_fail := port h never no, start_button_pressed := port h never no,
    long_pause := port h never no, display_message := port h never no,
    clinician_request_bolus := port h never no,
    assume := fun t => by
      refine ⟨fun ht => (no_timeout h no _ t ht).elim, ?_⟩
      assumption_holds
      show modeFor (S.lastAction t) = _
      unfold modeFor
      split_ifs <;> rfl }

/-- `Boss_Thread`'s features and assumptions:  it says when Rate_Controller is to infuse and prime. -/
noncomputable def bossEnv : BT.Env :=
  { iPCA_Assertions := ghosts h S, log_event := port h atStart newEvent,
    begin_infusion := port h S.infusingAt no, begin_priming := port h S.primingAt no,
    post_done := port h never no, post_fail := port h never no,
    stop_button_pressed := port h never no, scan_done := port h never no,
    authentication_fail := port h never no, authentication_pass := port h never no,
    authenticate_clinician := port h never no, authenticate_patient := port h never no,
    authenticate_prescription := port h never no, drug_not_in_library := port h never no,
    hard_limit_violated := port h never no, reject_soft_limit_exception := port h never no,
    check_prescription := port h never no, door_closed := port h never no,
    start_button_pressed := port h never no, flush_button_pressed := port h never no,
    at_max_drug_per_hour := port h never no, pump_at_KVO_rate := port h never no,
    stop_pumping_completely := port h S.alarmAt no,
    turn_off := port h never no, display_message := port h never no, sound_type := port h never no,
    do_scan := port h never no, end_priming := port h never no, priming_failure := port h never no,
    halt_infusion := port h never no, begin_flushing := port h never no,
    end_flushing := port h never no, prescription_okay := port h never no,
    long_pause := port h never no, LONG_PAUSE := el "LONG_PAUSE", vial_loaded := port h never no, low_reservoir := port h never no,
    empty_reservoir := port h never no, LOW_RESERVOIR := el "LOW_RESERVOIR",
    EMPTY_RESERVOIR := el "EMPTY_RESERVOIR",
    NEW_EVENT_RECORD := el "NEW_EVENT_RECORD", itm := el "itm", value := el "value",
    RxOKAY := el "RxOKAY", PRIME_FAIL := el "PRIME_FAIL", incomingBuffer := el "incomingBuffer", elements := el "elements",
    what := el "what",
    assume := fun t => by
      refine ⟨fun _ => by simp [Get, interpValAt, access_obj, look, ghosts, eq_iff, yes, const, const_apply], ?_,
        fun ht => (ht.elim (no_timeout h no _ t) (no_timeout h no _ t)).elim, ?_⟩
      · simp [Get, GetIn, interpValAt, access_obj, look, port, ghosts, eq_iff]
      · simp only [event_no, false_implies, conj_iff, and_self] }

/-- `Clinician_Reauthenticator`'s features and assumptions. -/
noncomputable def reauthenticatorEnv : CRA.Env :=
  { long_pause := port h never no, LONG_PAUSE := el "LONG_PAUSE", iPCA_Assertions := ghosts h S,
    itm := el "itm", value := el "value", incomingBuffer := el "incomingBuffer",
    elements := el "elements", do_scan := port h never no, scan_done := port h never no,
    authenticate_clinician := port h never no, authentication_pass := port h never no,
    authentication_fail := port h never no, display_message := port h never no,
    assume := fun t => fun ht => ((event_no h no t).mp ht).elim }

/-- `PCA_Function.i`'s features and assumptions. -/
noncomputable def pcaFunctionEnv : SYS.PCA_Function_i.Env :=
  { authentication_pass := port h never no, Rate_Controller := rateController h S,
    check_prescription := port h never no, display_message := port h never no,
    empty_reservoir := port h never no, low_reservoir := port h never no,
    prescription_okay := port h never no, NEW_EVENT_RECORD := el "NEW_EVENT_RECORD",
    log_event := port h atStart newEvent,
    itm := el "itm", value := el "value", code := el "code", cryp_o_sec := port h never no,
    DRUG_CODE := el "DRUG_CODE", iPCA_Assertions := ghosts h S,
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", DRUG_LIBRARY := el "DRUG_LIBRARY",
    PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, patient_button_request := port h S.requestAt no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    last_patient_bolus := el "last_patient_bolus", patient_bolus_checker := bolusChecker h,
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", minimum_time_between_bolus := port h never mtbb,
    bolus_allowed := el "bolus_allowed", patient_request_not_too_soon := dispatchPort h S.requestAt S.request,
    patient_request_too_soon := port h never no, prescription := port h never (rx h),
    CLINICIAN_APPROVED_SOFT_LIMIT := el "CLINICIAN_APPROVED_SOFT_LIMIT",
    at_max_drug_per_hour := port h never no, begin_infusion := dispatchPort h S.infusingAt S.infusing, la := el "la",
    rate_controller := rateController h S, LAST_ACTION_A := el "LAST_ACTION_A",
    RxOKAY := el "RxOKAY", Samples_Per_Hour := el "Samples_Per_Hour",
    iPCA_Properties := properties h, Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    patient_bolus_rate := port h never pbr, SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate := port h never sbr, BASAL_RATE := el "BASAL_RATE",
    basal_rate := port h never basal, PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h never vtb,
    max_drug_per_hour := port h never mdh, drug_in_last_hour := port h never (real 0),
    DRUG_IN_LAST_HOUR := el "DRUG_IN_LAST_HOUR",
    Max_Rate := el "Max_Rate", Maximum_Bolus_Duration := el "Maximum_Bolus_Duration",
    square_duration := el "square_duration", SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION",
    bolus_refused := port h never no,
    Prime_Rate := el "Prime_Rate", KVO_Rate := el "KVO_Rate", DOOR_OPEN := el "DOOR_OPEN",
    PUMP_OVERHEATED := el "PUMP_OVERHEATED", BATTERY_VOLTAGE := el "BATTERY_VOLTAGE",
    Defective_Battery_Voltage := el "Defective_Battery_Voltage",
    Low_Battery_Voltage := el "Low_Battery_Voltage", POST_FAIL := el "POST_FAIL",
    RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL", CPU_FAIL := el "CPU_FAIL",
    TM_FAIL := el "TM_FAIL", AIR_IN_LINE := el "AIR_IN_LINE",
    UPSTREAM_OCCLUSION := el "UPSTREAM_OCCLUSION",
    DOWNSTREAM_OCCLUSION := el "DOWNSTREAM_OCCLUSION", EMPTY_RESERVOIR := el "EMPTY_RESERVOIR",
    BASAL_OVER_INFUSION := el "BASAL_OVER_INFUSION",
    BOLUS_OVER_INFUSION := el "BOLUS_OVER_INFUSION",
    SQUARE_OVER_INFUSION := el "SQUARE_OVER_INFUSION", MAX_DOSE_INFUSED := el "MAX_DOSE_INFUSED",
    BOLUS_WITHHELD := el "BOLUS_WITHHELD", MEASURED_FLOW_RATE := el "MEASURED_FLOW_RATE",
    SOFT_LIMIT := el "SOFT_LIMIT", LOW_RESERVOIR := el "LOW_RESERVOIR",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION", INPUT_NEEDED := el "INPUT_NEEDED",
    LONG_PAUSE := el "LONG_PAUSE", DRUG_NOT_IN_LIBRARY := el "DRUG_NOT_IN_LIBRARY",
    HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED", POWER_VOLTAGE := el "POWER_VOLTAGE",
    Minimum_Power_Voltage := el "Minimum_Power_Voltage",
    Maximum_Power_Voltage := el "Maximum_Power_Voltage", PRIME_FAIL := el "PRIME_FAIL",
    basal_overinfusion := port h never no, basal_underinfusion := port h never no,
    bolus_overinfusion := port h never no, bolus_underinfusion := port h never no,
    bubble := port h never no, bolus_withheld := port h never no,
    defective_btty := port h never no,
    downstream_occlusion := port h never no, drug_not_in_library := port h never no,
    empty_res := port h never no, hard_limit_violation := port h never no,
    low_battery_warning := port h never no, low_res := port h never no,
    max_dose_warning := port h never no, priming_failure := port h never no, pump_hpt := port h S.alarmAt no,
    square_bolus_overinfusion := port h never no, square_bolus_underinfusion := port h never no,
    upstream_occlusion := port h never no, voltage_oor := port h never no,
    Power_Failure_Voltage := el "Power_Failure_Voltage", FIRST_OF_THREE := el "FIRST_OF_THREE",
    Alert_Sequence_Period_s := el "Alert_Sequence_Period_s",
    BATTERY_CURRENT := el "BATTERY_CURRENT", SECURITY_FAULT := el "SECURITY_FAULT",
    alert_stop_start := port h never no, battery_backup := port h never no,
    door_opened := port h never no, long_pause := port h never no, no_power := port h never no,
    security_fault := port h never no, supply_failure := port h never no,
    issued_max_dose := el "issued_max_dose", alarm_thr := port h never no,
    issued_defective_battery := el "issued_defective_battery",
    issued_low_battery := el "issued_low_battery", issued_voltage_oor := el "issued_voltage_oor",
    issued_supply_failure := el "issued_supply_failure",
    issued_battery_backup := el "issued_battery_backup",
    issued_basal_over := el "issued_basal_over", issued_bolus_over := el "issued_bolus_over",
    issued_square_bolus_over := el "issued_square_bolus_over",
    issued_basal_under := el "issued_basal_under", issued_bolus_under := el "issued_bolus_under",
    issued_square_bolus_under := el "issued_square_bolus_under",
    pumping_mode := port h never (mode S),
    volume := el "volume", reservoir_tracker := reservoirTracker h,
    Low_Reservoir_Volume := el "Low_Reservoir_Volume",
    Empty_Reservoir_Volume := el "Empty_Reservoir_Volume", num_samples := el "num_samples",
    upstream_flow_rate := port h never (sampled S),
    PCA_Period := el "PCA_Period",
    UPSTREAM_FLOW_RATE := el "UPSTREAM_FLOW_RATE",
    begin_priming := port h S.primingAt no, get_drug_record := port h atStart drugCode,
    load_drug_library := port h atStart (library h), drug_library := libraryThread h,
    confirm_soft_limit_exception := port h never no, reject_soft_limit_exception := port h never no,
    the_drug_record := port h never (record h), prescription_checker := prescriptionChecker h,
    infusion_flow_rate := port h never (sampled S), max_drug_watcher := watcher h, pwr := powerControl h,
    Battery_Voltage := port h never (real 3.7), Battery_Current := port h never (real 0),
    Power_Voltage := port h never (real 5), halt := port h S.alarmAt no, rate := port h never S.rate,
    dl := el "dl", records := el "records", Drug_Library_Size := el "Drug_Library_Size", dc := el "dc",
    k := el "k", myRx := el "myRx", vtbi_feature := el "vtbi_feature", myDrugRecord := el "myDrugRecord",
    vtbi_lower_hard := el "vtbi_lower_hard", vtbi_upper_hard := el "vtbi_upper_hard",
    basal_flow_rate := el "basal_flow_rate", basal_rate_lower_hard := el "basal_rate_lower_hard",
    basal_rate_upper_hard := el "basal_rate_upper_hard",
    patient_bolus_rate_feature := el "patient_bolus_rate_feature",
    patient_bolus_rate_upper_hard := el "patient_bolus_rate_upper_hard", drug_name := el "drug_name",
    name := el "name", concentration := el "concentration", vtbi_lower_soft := el "vtbi_lower_soft",
    vtbi_upper_soft := el "vtbi_upper_soft", basal_rate_lower_soft := el "basal_rate_lower_soft",
    basal_rate_upper_soft := el "basal_rate_upper_soft",
    patient_bolus_rate_upper_soft := el "patient_bolus_rate_upper_soft",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    max_drug_per_hour_feature := el "max_drug_per_hour_feature",
    minimum_time_between_bolus_feature := el "minimum_time_between_bolus_feature", total := el "total",
    Near_Max_Drug_Per_Hour_Factor := el "Near_Max_Drug_Per_Hour_Factor",
    remaining_btty_time := el "remaining_btty_time", REMAINING_BATTERY_TIME := el "REMAINING_BATTERY_TIME",
    assume := fun _ => equation h S }

/-- `Operation_Thread_Group.i`'s features and assumptions. -/
noncomputable def threadGroupEnv : SYS.Operation_Thread_Group_i.Env :=
  { check_prescription := port h never no, display_message := port h never no,
    LONG_PAUSE := el "LONG_PAUSE",
    begin_priming := port h S.primingAt no, PRIME_FAIL := el "PRIME_FAIL",
    MAX_DOSE_INFUSED := el "MAX_DOSE_INFUSED", HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED",
    log_event := port h atStart newEvent, NEW_EVENT_RECORD := el "NEW_EVENT_RECORD",
    prescription_okay := port h never no, RxOKAY := el "RxOKAY", iPCA_Assertions := ghosts h S,
    PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, patient_button_request := port h S.requestAt no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    last_patient_bolus := el "last_patient_bolus", patient_bolus_checker := bolusChecker h,
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", itm := el "itm", value := el "value",
    minimum_time_between_bolus := port h never mtbb, bolus_allowed := el "bolus_allowed",
    infusion_flow_rate := port h never (sampled S), la := el "la", rate_controller := rateController h S,
    num_samples := el "num_samples", max_drug_watcher := watcher h,
    Near_Max_Drug_Per_Hour_Factor := el "Near_Max_Drug_Per_Hour_Factor",
    KVO_Rate := el "KVO_Rate", iPCA_Properties := properties h,
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE", SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    Max_Rate := el "Max_Rate", Maximum_Bolus_Duration := el "Maximum_Bolus_Duration",
    square_duration := el "square_duration", SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION",
    Prime_Rate := el "Prime_Rate", BASAL_RATE := el "BASAL_RATE",
    max_drug_per_hour := port h never mdh, MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    Samples_Per_Hour := el "Samples_Per_Hour", Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    at_max_drug_per_hour := port h never no, begin_infusion := dispatchPort h S.infusingAt S.infusing,
    patient_request_not_too_soon := dispatchPort h S.requestAt S.request, LAST_ACTION_A := el "LAST_ACTION_A",
    patient_bolus_rate := port h never pbr, square_bolus_rate := port h never sbr,
    basal_rate := port h never basal, PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h never vtb,
    drug_in_last_hour := port h never (real 0), DRUG_IN_LAST_HOUR := el "DRUG_IN_LAST_HOUR",
    total := el "total",
    confirm_soft_limit_exception := port h never no, drug_not_in_library := port h never no,
    reject_soft_limit_exception := port h never no, the_drug_record := port h never (record h),
    myRx := el "myRx", code := el "code", prescription_checker := prescriptionChecker h,
    myDrugRecord := el "myDrugRecord", drug_name := el "drug_name", name := el "name",
    concentration := el "concentration", vtbi_feature := el "vtbi_feature",
    vtbi_lower_hard := el "vtbi_lower_hard", vtbi_upper_hard := el "vtbi_upper_hard",
    basal_flow_rate := el "basal_flow_rate", basal_rate_lower_hard := el "basal_rate_lower_hard",
    basal_rate_upper_hard := el "basal_rate_upper_hard",
    CLINICIAN_APPROVED_SOFT_LIMIT := el "CLINICIAN_APPROVED_SOFT_LIMIT",
    vtbi_lower_soft := el "vtbi_lower_soft", vtbi_upper_soft := el "vtbi_upper_soft",
    basal_rate_lower_soft := el "basal_rate_lower_soft",
    basal_rate_upper_soft := el "basal_rate_upper_soft",
    patient_bolus_rate_upper_hard := el "patient_bolus_rate_upper_hard",
    patient_bolus_rate_upper_soft := el "patient_bolus_rate_upper_soft",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    patient_bolus_rate_feature := el "patient_bolus_rate_feature",
    max_drug_per_hour_feature := el "max_drug_per_hour_feature",
    minimum_time_between_bolus_feature := el "minimum_time_between_bolus_feature",
    prescription := port h never (rx h), DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", DRUG_LIBRARY := el "DRUG_LIBRARY",
    records := el "records", PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION",
    empty_reservoir := port h never no, low_reservoir := port h never no,
    LOW_RESERVOIR := el "LOW_RESERVOIR", EMPTY_RESERVOIR := el "EMPTY_RESERVOIR",
    volume := el "volume", reservoir_tracker := reservoirTracker h,
    Low_Reservoir_Volume := el "Low_Reservoir_Volume",
    Empty_Reservoir_Volume := el "Empty_Reservoir_Volume",
    upstream_flow_rate := port h never (sampled S),
    PCA_Period := el "PCA_Period",
    UPSTREAM_FLOW_RATE := el "UPSTREAM_FLOW_RATE",
    assume := fun _ => equation h S }

/-- `Generic_Medical_Function.i`'s features and assumptions. -/
noncomputable def gmfEnv : SYS.Generic_Medical_Function_i.Env :=
  { DRUG_LIBRARY := el "DRUG_LIBRARY", iPCA_Assertions := ghosts h S }

/-- `Safety.i`'s features and assumptions. -/
noncomputable def safetyEnv : SYS.Safety_i.Env :=
  { POST_FAIL := el "POST_FAIL",
    iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL",
    CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL" }

/-- `Open_PCA_Context.i`'s features and assumptions. -/
noncomputable def contextEnv : SYS.Open_PCA_Context_i.Env :=
  { INFUSION_RATE := el "INFUSION_RATE", iPCA_Assertions := ghosts h S }

/-- `Operation_Process.i`'s features and assumptions. -/
noncomputable def operationProcessEnv : SYS.Operation_Process_i.Env :=
  { check_prescription := port h never no, display_message := port h never no,
    LONG_PAUSE := el "LONG_PAUSE",
    begin_priming := port h S.primingAt no, PRIME_FAIL := el "PRIME_FAIL",
    DRUG_NOT_IN_LIBRARY := el "DRUG_NOT_IN_LIBRARY", HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED",
    confirm_soft_limit_exception := port h never no, drug_not_in_library := port h never no,
    reject_soft_limit_exception := port h never no, the_drug_record := port h never (record h),
    RxOKAY := el "RxOKAY", iPCA_Assertions := ghosts h S, myRx := el "myRx", code := el "code",
    prescription_checker := prescriptionChecker h, myDrugRecord := el "myDrugRecord",
    drug_name := el "drug_name", name := el "name", concentration := el "concentration",
    vtbi := el "vtbi", vtbi_lower_hard := el "vtbi_lower_hard",
    vtbi_upper_hard := el "vtbi_upper_hard", basal_flow_rate := el "basal_flow_rate",
    basal_rate_lower_hard := el "basal_rate_lower_hard",
    basal_rate_upper_hard := el "basal_rate_upper_hard",
    CLINICIAN_APPROVED_SOFT_LIMIT := el "CLINICIAN_APPROVED_SOFT_LIMIT",
    vtbi_lower_soft := el "vtbi_lower_soft", vtbi_upper_soft := el "vtbi_upper_soft",
    basal_rate_lower_soft := el "basal_rate_lower_soft",
    basal_rate_upper_soft := el "basal_rate_upper_soft",
    patient_bolus_rate_upper_hard := el "patient_bolus_rate_upper_hard",
    patient_bolus_rate_upper_soft := el "patient_bolus_rate_upper_soft",
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE", patient_bolus_rate := el "patient_bolus_rate",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", max_drug_per_hour := el "max_drug_per_hour",
    BASAL_RATE := el "BASAL_RATE", PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    minimum_time_between_bolus := el "minimum_time_between_bolus", itm := el "itm",
    value := el "value", prescription := port h never (rx h), DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", iPCA_Properties := properties h,
    DRUG_LIBRARY := el "DRUG_LIBRARY", records := el "records",
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", get_drug_record := port h atStart drugCode,
    load_drug_library := port h atStart (library h), dl := el "dl",
    drug_library := port h never (library h), dc := el "dc", k := el "k",
    tdr := port h never (record h), prescription_okay := port h never no,
    empty_reservoir := port h never no, low_reservoir := port h never no,
    LOW_RESERVOIR := el "LOW_RESERVOIR", EMPTY_RESERVOIR := el "EMPTY_RESERVOIR",
    NEW_EVENT_RECORD := el "NEW_EVENT_RECORD", log_event := port h atStart newEvent }

/-- `Power.i`'s features and assumptions. -/
noncomputable def powerSubsystemEnv : SYS.Power_i.Env :=
  { BATTERY_VOLTAGE := el "BATTERY_VOLTAGE", iPCA_Assertions := ghosts h S,
    BATTERY_CURRENT := el "BATTERY_CURRENT", POWER_VOLTAGE := el "POWER_VOLTAGE" }

/-- `iPCA_Safety.i`'s features and assumptions. -/
noncomputable def ipcaSafetyEnv : SYS.iPCA_Safety_i.Env :=
  { POST_FAIL := el "POST_FAIL",
    iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL",
    CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL" }

/-- `PCA_Alarm_Process.i`'s features and assumptions. -/
noncomputable def alarmProcessEnv : SYS.PCA_Alarm_Process_i.Env :=
  { iPCA_Assertions := ghosts h S, flow_rate := flowChecker h S, iPCA_Properties := properties h,
    Period := 0.005,
    BASAL_OVER_INFUSION := el "BASAL_OVER_INFUSION",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_OVER_INFUSION := el "BOLUS_OVER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_OVER_INFUSION := el "SQUARE_OVER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION", LAST_ACTION_A := el "LAST_ACTION_A",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    BASAL_RATE := el "BASAL_RATE", MEASURED_FLOW_RATE := el "MEASURED_FLOW_RATE",
    Max_Rate := el "Max_Rate", PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    SQUARE_BOLUS_DURATION := el "SQUARE_BOLUS_DURATION",
    KVO_Rate := el "KVO_Rate", Prime_Rate := el "Prime_Rate", itm := el "itm",
    value := el "value", last_mode := el "last_mode", last_setting := el "last_setting",
    MODE := el "MODE", SETTING := el "SETTING", MEASURED := el "MEASURED",
    num_settled := el "num_settled", num_over := el "num_over", num_under := el "num_under",
    Basal_Flow_Periods := el "Basal_Flow_Periods",
    Commanded_Drug_Flow_Rate_Tolerance := el "Commanded_Drug_Flow_Rate_Tolerance",
    Flow_Settling_Periods := el "Flow_Settling_Periods",
    Free_Flow_Factor := el "Free_Flow_Factor",
    Measured_Drug_Flow_Rate_Tolerance := el "Measured_Drug_Flow_Rate_Tolerance",
    Least_Measured_Flow_Rate := el "Least_Measured_Flow_Rate",
    Patient_Bolus_Flow_Periods := el "Patient_Bolus_Flow_Periods",
    Clinician_Bolus_Flow_Periods := el "Clinician_Bolus_Flow_Periods",
    infusion_flow_rate := port h never (checked S), pumping_mode := port h never (checkedMode S),
    downstream_flow_rate := port h never (checked S),
    one_before := el "one_before", sequences := sequenceWatcher h,
    FIRST_OF_THREE := el "FIRST_OF_THREE", Alert_Sequence_Period_s := el "Alert_Sequence_Period_s" }

/-! ## The whole system -/

/-- Two ports with events at the same seconds, connected by each kind of event connection. -/
theorem connected (E : Set ℝ) (v w : Occurrence) :
    EventConnectionSemantics (port h E v) (port h E w) ∧
      EventConnectionOutSemantics (port h E v) (port h E w) ∧
        EventConnectionInSemantics (port h E v) (port h E w) := by
  have he : ∀ {t}, Occurs (port h E v) t → Occurs (port h E w) t := fun {_} ⟨h1, h2⟩ =>
    ⟨by rwa [eventTimes_port] at h1 ⊢, h2⟩
  exact ⟨fun t ht => ⟨t, le_rfl, he ht⟩, fun t ht => ⟨t, le_rfl, rfl, he ht⟩, fun t ht => ⟨t, le_rfl, rfl, he ht⟩⟩

/-- A port connected to one whose events are dispatched on, with events at the same seconds. -/
theorem dispatches (E : Set ℝ) (v q : Occurrence) :
    EventConnectionSemantics (port h E v) (dispatchPort h E q) := fun t ⟨h1, h2⟩ =>
  ⟨t, le_rfl, by rw [eventTimes_port] at h1; rwa [eventTimes_dispatchPort], h2⟩

/-- The reservoir's way to Alarm_Thread, with no events. -/
noncomputable def noEvents : ReservoirVolume.Path (port h never no) (port h never no) where
  group := port h never no
  process := port h never no
  operation := port h never no
  safety := port h never no
  alarmProcess := port h never no
  out₁ := (connected h never no no).2.1
  out₂ := (connected h never no no).2.1
  out₃ := (connected h never no no).2.1
  o_s := (connected h never no no).1
  in₁ := (connected h never no no).2.2
  in₂ := (connected h never no no).2.2

/-- **The Open PCA Pump, as the proofs see it.** -/
noncomputable def model : WholeSystem.Model where
  pca := rateControllerEnv h S
  pbc := bolusCheckerEnv h S
  pc := prescriptionCheckerEnv h S
  alarm := alarmEnv h S
  dl := libraryEnv h S
  el := loggerEnv h S
  fl := ledEnv h S
  pwc := powerEnv h S
  mdw := watcherEnv h S
  frc := checkerEnv h S
  asg := signalsEnv h
  asw := sequencesEnv h S
  cba := authorizerEnv h S
  boss := bossEnv h S
  tracker := trackerEnv h S
  reauth := reauthenticatorEnv h S
  genericMedicalFunction := gmfEnv h S
  safety := safetyEnv h S
  context := contextEnv h S
  pcaFunction := pcaFunctionEnv h S
  operationProcess := operationProcessEnv h S
  operationThreadGroup := threadGroupEnv h S
  power := powerSubsystemEnv h S
  ipcaSafety := ipcaSafetyEnv h S
  alarmProcess := alarmProcessEnv h S
  stopWiring := by constructor <;> rfl
  stopPath :=
    { ap := port h S.alarmAt no
      ss := port h S.alarmAt no
      spc := (connected h S.alarmAt no no).2.1
      ap_halt := (connected h S.alarmAt no no).2.1
      toPump :=
        { sa := port h S.alarmAt no
          pump := port h S.alarmAt no
          ha := (connected h S.alarmAt no no).1
          h := (connected h S.alarmAt no no).2.2 } }
  stopToOperation :=
    { ap := port h S.alarmAt no
      ss := port h S.alarmAt no
      op := port h S.alarmAt no
      process := port h S.alarmAt no
      group := port h S.alarmAt no
      spo := (connected h S.alarmAt no no).2.1
      fo := (connected h S.alarmAt no no).2.1
      o_s := (connected h S.alarmAt no no).1
      stp := (connected h S.alarmAt no no).2.2
      stp' := (connected h S.alarmAt no no).2.2
      spc := (connected h S.alarmAt no no).2.2
      bspc := (connected h S.alarmAt no no).2.2 }
  errorDetect := port h never no
  errorStop := fun _ ht => by
    have h1 := ht.1
    rw [eventTimes_port] at h1
    exact h1.elim
  rateWiring := by constructor <;> rfl
  contextWiring := by constructor <;> rfl
  pump :=
    { rate := fun t => realOf (S.rate t)
      delivered := fun t => by
        simp [rateControllerEnv, GetIn, interpValAt, port, access_obj, look]
      contract := fun t => by
        simp [pcaFunctionEnv, ghosts, Get, interpValAt, access_obj, look] }
  pcWiring := by constructor <;> rfl
  rcWiring := by constructor <;> rfl
  mdwWiring := by constructor <;> rfl
  maxPath := (connected h never no no).1
  frcWiring := by constructor <;> rfl
  basoPath := (connected h never no no).1
  basuPath := (connected h never no no).1
  boloPath := (connected h never no no).1
  boluPath := (connected h never no no).1
  sboPath := (connected h never no no).1
  sbuPath := (connected h never no no).1
  aswWiring := by constructor <;> rfl
  sqsPath := (connected h never no no).1
  bossPaths :=
    { bi := dispatches h S.infusingAt no S.infusing
      hi := (connected h never no no).1
      bpr := dispatches h S.primingAt no S.priming
      epr := (connected h never no no).1
      bfl := (connected h never no no).1
      efl := (connected h never no no).1 }
  bossWiring := by constructor <;> rfl
  trackerWiring := by constructor <;> rfl
  lowPath := noEvents h
  emptyPath := noEvents h
  lowToBoss := (connected h never no no).1
  emptyToBoss := (connected h never no no).1
  pauseWiring := by constructor <;> rfl
  pausePath := noEvents h
  pauseToReauth := (connected h never no no).1

include h in
/-- **A `Model` exists**, for some port events and arrivals, whenever feature access is rich:
`WholeSystem.OpenPCA_correct` is not vacuous. -/
theorem model_exists : ∃ (_ : PortEventFn) (_ : ArrivalFn), Nonempty WholeSystem.Model :=
  ⟨events, arrivals, ⟨model h steady⟩⟩

/-- Its parts read the same ghosts. -/
theorem model_shares :
    let M := model h S
    ∀ o ∈ [M.pbc.iPCA_Assertions, M.pc.iPCA_Assertions, M.alarm.iPCA_Assertions,
      M.dl.iPCA_Assertions, M.el.iPCA_Assertions, M.fl.iPCA_Assertions, M.pwc.iPCA_Assertions,
      M.mdw.iPCA_Assertions, M.frc.iPCA_Assertions, M.asw.iPCA_Assertions, M.cba.iPCA_Assertions,
      M.boss.iPCA_Assertions, M.tracker.iPCA_Assertions, M.reauth.iPCA_Assertions,
      M.genericMedicalFunction.iPCA_Assertions, M.safety.iPCA_Assertions,
      M.context.iPCA_Assertions, M.pcaFunction.iPCA_Assertions,
      M.operationProcess.iPCA_Assertions, M.operationThreadGroup.iPCA_Assertions,
      M.power.iPCA_Assertions, M.ipcaSafety.iPCA_Assertions, M.alarmProcess.iPCA_Assertions],
      o = M.pca.iPCA_Assertions := by
  intro M o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
    exact e

/-- In the `steady` one Alarm_Thread sends `stop_pumping_completely`, and it arrives at the pump's
`halt`. -/
theorem model_stops :
    Occurs (model h steady).alarm.stop_pumping_completely start ∧
      Arrives (model h steady).stopPath.toPump.pump start :=
  have he : Occurs (port h atStart no) start :=
    occurs_start (by rw [eventTimes_port]; exact rfl)
  ⟨he, he⟩

/-- Were every feature always without a value, there would be no `Model`:  some hypothesis on
feature access is needed. -/
theorem no_model [PortEventFn] [ArrivalFn]
    (h0 : ∀ (d : Occurrence) (f : KerML.Root.Element) (t : Time), featureAccess d f t = ∅) :
    IsEmpty WholeSystem.Model := by
  refine ⟨fun M => ?_⟩
  have hA := M.pca.assume start
  simp only [conj_iff, eq_iff] at hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK⟩ := hA
  have he : ¬ ∃ r : ℝ, (∅ : Set Item) = ofReal r := fun ⟨_, hr⟩ =>
    (Set.singleton_ne_empty _) hr.symm
  rw [Get, interpValAt, h0, realOf, dite_eq_right he] at hK
  norm_num at hK

end ModelExists

