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
always without a value, `KVO_Rate = 1.0` would be false, and there would be none (`no_model`).
`model_exists` takes as its hypothesis that feature access is *rich* -- whatever values are given to
the features, some occurrence has them (`Function.Surjective featureAccess`) -- and `rich_exists`
proves that some function is.  Together:  the assumptions are consistent.

**The witness** is one pump, not a different one for each part:  every part reads the same ghosts
(`iPCA_Assertions`) and properties (`iPCA_Properties`), with the same values (`model_shares`), also
where `Model` does not ask it.  It has a prescription within its drug's limits, infusing at its
basal rate.  Nor do its assumptions hold for want of events:  the ports `yes` marks each have an
event at the start -- the patient's button, an overheated pump, Alarm_Thread's
`stop_pumping_completely`, which arrives at the pump's `halt` (`model_stops`) -- and what is assumed
of them holds.  The other ports (`no`) have none, and what is assumed on their events is
true for that reason only.

**What it does not show:**  that the parts' state machines have runs of any length in it (`Correct`
is about every run of each).  `PrimeTimeout.lean` gives `Rate_Controller` one, in this model with
another `Story`:  no assumption constrains what a `Story` has, so there is a `Model` for each.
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

/-- A port:  whether it has an event at the start (`yes`, `no`), and its value `itm.value`. -/
noncomputable def port (event value : Occurrence) : Occurrence :=
  obj h [("event", event), ("itm", obj h [("value", value)])]

/-- A port whose event at the start is dispatched on:  `queue` is what is in its buffer. -/
noncomputable def dispatchPort (queue : Occurrence) : Occurrence :=
  obj h [("event", yes), ("itm", obj h [("value", no)]),
    ("incomingBuffer", obj h [("elements", queue)])]

/-! ## The values -/

/-- What may change as the pump runs:  Rate_Controller's last action, the infusion rate it
commands, the durations it computes, and what waits in the buffers of `begin_infusion` and
`begin_priming`.  No assumption constrains them, so there is a `Model` for each `Story`
(`model h S`);  the other values are constant. -/
structure Story where
  lastAction : Occurrence
  rate : Occurrence
  pbDuration : Occurrence
  squareDuration : Occurrence
  infusing : Occurrence
  priming : Occurrence

noncomputable def basal : Occurrence := real 2
noncomputable def pbr : Occurrence := real 60
noncomputable def sbr : Occurrence := real 30
noncomputable def vtb : Occurrence := real 1
noncomputable def mdh : Occurrence := real 10
noncomputable def mtbb : Occurrence := int 15
noncomputable def drugCode : Occurrence := int 42

/-- The story in which nothing changes:  infusing at the basal rate. -/
noncomputable def steady : Story where
  lastAction := const (enumItem "LastAction" "ResumeBasal")
  rate := basal
  pbDuration := real 60
  squareDuration := real 120
  infusing := Occurrence.const ∅
  priming := Occurrence.const ∅

variable (S : Story)

/-- The prescription. -/
noncomputable def rx : Occurrence :=
  obj h [("code", drugCode), ("vtbi_feature", vtb), ("basal_flow_rate", basal),
    ("patient_bolus_rate_feature", pbr), ("max_drug_per_hour_feature", mdh),
    ("minimum_time_between_bolus_feature", mtbb)]

/-- The drug's record, within whose limits the prescription is. -/
noncomputable def record : Occurrence :=
  obj h [("code", drugCode), ("square_bolus_rate_typical", sbr),
    ("vtbi_lower_hard", real 0), ("vtbi_lower_soft", real 0.5),
    ("vtbi_upper_soft", real 2), ("vtbi_upper_hard", real 5),
    ("basal_rate_lower_hard", real 0), ("basal_rate_lower_soft", real 1),
    ("basal_rate_upper_soft", real 5), ("basal_rate_upper_hard", real 10)]

noncomputable def library : Occurrence := obj h [("records", obj h [("code", drugCode)])]
noncomputable def eventLog : Occurrence := obj h [("records", int 7)]
/-- The event log's first record. -/
noncomputable def newEvent : Occurrence :=
  ⟨fun t => seqIndex (seqAt (int 7) t) 1, (seqAt_discrete _).map (seqIndex · 1)⟩

/-- `iPCA_Assertions`' ghosts. -/
noncomputable def ghosts : Occurrence :=
  obj h [("RxOKAY", yes), ("PATIENT_BUTTON_REQUEST", yes), ("PUMP_OVERHEATED", yes),
    ("MINIMUM_TIME_BETWEEN_BOLUS", mtbb), ("LAST_ACTION_A", S.lastAction),
    ("MAX_DRUG_PER_HOUR", mdh), ("PATIENT_BOLUS_RATE", pbr), ("SQUARE_BOLUS_RATE", sbr),
    ("BASAL_RATE", basal), ("PRESCRIBED_VTBI", vtb), ("INFUSION_RATE", S.rate),
    ("DRUG_LIBRARY", library h), ("DRUG_CODE", drugCode), ("PATIENT_PRESCRIPTION", rx h),
    ("EVENT_LOG", eventLog h), ("NEW_EVENT_RECORD", newEvent),
    ("BATTERY_VOLTAGE", real 3.7), ("BATTERY_CURRENT", real 0.2), ("POWER_VOLTAGE", real 5)]

/-- `iPCA_Properties`. -/
noncomputable def properties : Occurrence :=
  obj h [("Prime_Rate", real 600), ("KVO_Rate", real 1), ("Samples_Per_Hour", int 3600),
    ("Drug_Library_Size", int 500), ("Defective_Battery_Voltage", real 0.5),
    ("Low_Battery_Voltage", real 1.5), ("Minimum_Power_Voltage", real 4),
    ("Maximum_Power_Voltage", real 6)]

noncomputable def rateController : Occurrence :=
  obj h [("la", S.lastAction), ("pb_duration", S.pbDuration),
    ("square_duration", S.squareDuration), ("PATIENT_BOLUS_RATE", pbr), ("SQUARE_BOLUS_RATE", sbr),
    ("BASAL_RATE", basal), ("PRESCRIBED_VTBI", vtb)]
noncomputable def bolusChecker : Occurrence :=
  obj h [("MINIMUM_TIME_BETWEEN_BOLUS", mtbb), ("bolus_allowed", yes)]
noncomputable def prescriptionChecker : Occurrence :=
  obj h [("myRx", rx h), ("myDrugRecord", record h)]
noncomputable def libraryThread : Occurrence :=
  obj h [("dl", library h), ("dc", int 0), ("k", int 0)]
noncomputable def loggerThread : Occurrence :=
  obj h [("log", int 7), ("event_count", int 1)]
noncomputable def powerControl : Occurrence := obj h []

/-! ## Events and arrivals -/

/-- `p` is one of the ports with an event at the start. -/
def Fires (p : Occurrence) : Prop := featureAccess p (el "event") = yes

/-- The ports that fire have an event at the start, and no port has another. -/
@[reducible] def events : PortEventFn where
  PortEvent p t := Fires p ∧ seconds t = 0
  portEvent_seconds hs := by rw [hs]
  Occurs p t := Fires p ∧ t = start
  occurs_portEvent := fun ⟨hp, ht⟩ => ⟨hp, ht ▸ seconds_start⟩
  portEvent_occurs := fun ⟨hp, ht⟩ => ⟨start, seconds_start.trans ht.symm, hp, rfl⟩
  occurs_isTick := fun ⟨_, ht⟩ => ht ▸ ⟨0, ticks_zero⟩

/-- Each of those events is an arrival. -/
@[reducible] def arrivals : @ArrivalFn events :=
  letI := events
  { Arrives := fun p t => Fires p ∧ t = start
    arrives_microstep := fun ⟨_, ht⟩ => ht ▸ microstep_start
    arrives_occurs := id }

attribute [local instance] events arrivals

theorem no_ne_yes : no ≠ yes := fun e =>
  trueItem_ne_falseItem (congrArg (· start) e).symm

theorem fires_yes (v : Occurrence) : Fires (port h yes v) := by
  simp [Fires, port, access_obj, look]
theorem not_fires_no (v : Occurrence) : ¬ Fires (port h no v) := by
  simp [Fires, port, access_obj, look, no_ne_yes]

/-! ## The assumptions, read -/

/-- `«now»@p`:  a port that fires has an event at the instants at 0 seconds. -/
theorem event_yes (v : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (port h yes v)) t ↔ seconds t = 0 :=
  ⟨fun e => e.2, fun e => ⟨fires_yes h v, e⟩⟩
theorem event_no (v : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (port h no v)) t ↔ False :=
  ⟨fun e => not_fires_no h v e.1, False.elim⟩

theorem event_dispatch (q : Occurrence) (t : Time) :
    interpAt (Assert.DSLCond.toCond (dispatchPort h q)) t ↔ seconds t = 0 :=
  ⟨fun e => e.2, fun e => ⟨by simp [Fires, dispatchPort, access_obj, look], e⟩⟩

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

/-- The request at the start is not too soon. -/
theorem notTooSoon_start {t : Time} (ht : seconds t = 0) : NotTooSoonP h S t := by
  refine (equation h S t).2 ⟨?_, ?_⟩
  · show Get (ghosts h S) (el "PATIENT_BUTTON_REQUEST") t = trueItem
    rw [ghosts, get_eq]
    rfl
  · rintro ⟨u, -, hu, -⟩
    have hu : seconds u < seconds t := hu
    linarith [seconds_nonneg u]

/-- Patient_Bolus_Checker's, over its port's events and its own minimum time. -/
def NotTooSoonQ : Time → Prop :=
  (NotTooSoon.unique_of_events (port h yes no) (bolusChecker h)
    (el "MINIMUM_TIME_BETWEEN_BOLUS")).choose

theorem bolusChecker_equation : NotTooSoon.Equation
    (fun x => interpAt (Assert.DSLCond.toCond (port h yes no)) x)
    (fun x => realOf (Get (bolusChecker h) (el "MINIMUM_TIME_BETWEEN_BOLUS") x))
    (NotTooSoonQ h) :=
  (NotTooSoon.unique_of_events _ _ _).choose_spec.1

/-- Each assumption is computed:  the connectives, the events, then the features' values. -/
macro "assumption_holds" : tactic => `(tactic|
  (simp only [conj_iff, disj_iff, eq_iff, neg_iff, lt_iff, le_iff, le_int, event_yes, event_no,
     event_dispatch,      false_implies, true_and, and_true]
   simp [Get, GetIn, GetSeqIn, interpValAt, access_obj, look, port, dispatchPort, ghosts, properties,
     rateController, bolusChecker, prescriptionChecker, libraryThread, loggerThread, powerControl,
     rx, record, library, eventLog, newEvent, yes, no, real, int, const, const_apply, basal, pbr, sbr, vtb, mdh,
     mtbb, drugCode, realOf_ofReal, valNat_ofInt, intLe_ofInt,
     trueItem_ne_falseItem.symm]))

/-! ## Each part -/

/-- `Rate_Controller`'s features and assumptions. -/
noncomputable def rateControllerEnv : PCA.Env :=
  { PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, begin_infusion := dispatchPort h S.infusing,
    patient_request_not_too_soon := port h yes no, at_max_drug_per_hour := port h no no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST", iPCA_Assertions := ghosts h S,
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS", la := el "la",
    Rate_Controller := rateController h S, LAST_ACTION_A := el "LAST_ACTION_A",
    RxOKAY := el "RxOKAY", Samples_Per_Hour := el "Samples_Per_Hour",
    iPCA_Properties := properties h, Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    itm := el "itm", value := el "value", patient_bolus_rate := port h no pbr,
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE", square_bolus_rate := port h no sbr,
    BASAL_RATE := el "BASAL_RATE", basal_rate := port h no basal,
    PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h no vtb, Prime_Rate := el "Prime_Rate",
    KVO_Rate := el "KVO_Rate", pb_duration := el "pb_duration",
    square_duration := el "square_duration", incomingBuffer := el "incomingBuffer",
    elements := el "elements", begin_priming := dispatchPort h S.priming, end_priming := port h no no,
    hw_detected_failure := port h no no, stop_pumping_completely := port h yes no,
    pump_at_KVO_rate := port h no no, cp_clinician_request_bolus := port h no no,
    infusion_flow_rate := port h no S.rate,
    assume := fun t => by
      refine ⟨equation h S, ?_⟩
      assumption_holds
      exact ⟨notTooSoon_start h S, by norm_num, by norm_num⟩ }

/-- `Patient_Bolus_Checker`'s features and assumptions. -/
noncomputable def bolusCheckerEnv : PBC.Env :=
  { PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonQ h, patient_button_request := port h yes no,
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    Patient_Bolus_Checker := bolusChecker h, last_patient_bolus := el "last_patient_bolus",
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", iPCA_Assertions := ghosts h S,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST", itm := el "itm", value := el "value",
    minimum_time_between_bolus := port h no mtbb, bolus_allowed := el "bolus_allowed",
    quit := port h no no, incomingBuffer := el "incomingBuffer", elements := el "elements",
    patient_request_not_too_soon := port h yes no, patient_request_too_soon := port h no no,
    assume := fun t => by
      refine ⟨bolusChecker_equation h, ?_⟩
      assumption_holds }

/-- `Prescription_Checker`'s features and assumptions. -/
noncomputable def prescriptionCheckerEnv : PC.Env :=
  { the_drug_record := port h no (record h), drug_not_in_library := port h no no,
    confirm_soft_limit_exception := port h no no, reject_soft_limit_exception := port h no no,
    RxOKAY := el "RxOKAY", iPCA_Assertions := ghosts h S, myRx := el "myRx", code := el "code",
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
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    patient_bolus_rate_feature := el "patient_bolus_rate_feature",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    max_drug_per_hour_feature := el "max_drug_per_hour_feature", BASAL_RATE := el "BASAL_RATE",
    PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    minimum_time_between_bolus_feature := el "minimum_time_between_bolus_feature",
    itm := el "itm", value := el "value", prescription := port h no (rx h),
    DRUG_CODE := el "DRUG_CODE", Drug_Library_Size := el "Drug_Library_Size",
    iPCA_Properties := properties h, DRUG_LIBRARY := el "DRUG_LIBRARY", records := el "records",
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", check_prescription := port h yes no,
    quit := port h no no, incomingBuffer := el "incomingBuffer", elements := el "elements",
    get_drug_record := port h yes drugCode, vtbi := port h no vtb,
    square_bolus_rate := port h no sbr, max_drug_per_hour := port h no mdh,
    patient_bolus_rate := port h no pbr, basal_rate := port h no basal,
    minimum_time_between_bolus := port h no mtbb, hard_limit_violated := port h no no,
    prescription_okay := port h no no, soft_limit_warning := port h no no,
    assume := fun t => by
      assumption_holds
      norm_num }

/-- `Alarm_Thread`'s features and assumptions. -/
noncomputable def alarmEnv : AT.Env :=
  { max_dose_warning := port h no no, hard_limit_violation := port h no no,
    empty_res := port h no no, low_res := port h no no, pump_hpt := port h yes no,
    upstream_occlusion := port h no no, downstream_occlusion := port h no no,
    priming_failure := port h no no, cp_reset_alarm := port h no no,
    drug_not_in_library := port h no no, defective_btty := port h no no,
    low_battery_warning := port h no no, voltage_oor := port h no no,
    basal_overinfusion := port h no no, bolus_overinfusion := port h no no,
    square_bolus_overinfusion := port h no no, basal_underinfusion := port h no no,
    bolus_underinfusion := port h no no, square_bolus_underinfusion := port h no no,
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
    door_open := port h no no, DOOR_OPEN := el "DOOR_OPEN", currentAlarm := el "currentAlarm",
    Alarm_Thread := port h no no, currentWarning := el "currentWarning", quit := port h no no,
    incomingBuffer := el "incomingBuffer", elements := el "elements", alarm := port h no no,
    warning := port h no no, pump_at_KVO_rate := port h no no, TM_FAIL := el "TM_FAIL",
    RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL", CPU_FAIL := el "CPU_FAIL",
    AIR_IN_LINE := el "AIR_IN_LINE", stop_pumping_completely := port h yes no,
    assume := fun t => by
      assumption_holds }

/-- `Drug_Library_Thread`'s features and assumptions. -/
noncomputable def libraryEnv : DL.Env :=
  { load_drug_library := port h yes (library h), get_drug_record := port h yes drugCode,
    dl := el "dl", Drug_Library_Thread := libraryThread h, DRUG_LIBRARY := el "DRUG_LIBRARY",
    iPCA_Assertions := ghosts h S, records := el "records", code := el "code", dc := el "dc",
    k := el "k", itm := el "itm", value := el "value", DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", iPCA_Properties := properties h,
    incomingBuffer := el "incomingBuffer", elements := el "elements", quit := port h no no,
    dr := el "dr", the_drug_record := port h no (record h), no_drug_found := port h no no,
    assume := fun t => by
      assumption_holds
      exact ⟨intLe_ofInt.mpr le_rfl, rfl⟩ }

/-- `Event_Logger_Thread`'s features and assumptions. -/
noncomputable def loggerEnv : EL.Env :=
  { log_event := port h yes newEvent, log := el "log", Event_Logger_Thread := loggerThread h,
    EVENT_LOG := el "EVENT_LOG", records := el "records", iPCA_Assertions := ghosts h S,
    event_count := el "event_count", NEW_EVENT_RECORD := el "NEW_EVENT_RECORD", itm := el "itm",
    value := el "value", get_event_log := port h no no, incomingBuffer := el "incomingBuffer",
    elements := el "elements", an_event := el "an_event", the_event_log := port h no no,
    assume := fun t => by
      assumption_holds
      exact intLe_ofInt.mpr zero_le_one }

/-- `Failure_LED`'s features and assumptions. -/
noncomputable def ledEnv : FL.Env :=
  { illuminate := port h yes no, stop := port h no no, itm := el "itm", value := el "value",
    POST_FAIL := el "POST_FAIL", iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL",
    ROM_FAIL := el "ROM_FAIL", CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL",
    incomingBuffer := el "incomingBuffer", elements := el "elements", light := port h no no,
    assume := fun t => by
      assumption_holds }

/-- `Power_Control`'s features and assumptions. -/
noncomputable def powerEnv : PWC.Env :=
  { remaining_btty_time := el "remaining_btty_time", Power_Control := powerControl h,
    REMAINING_BATTERY_TIME := el "REMAINING_BATTERY_TIME", iPCA_Assertions := ghosts h S,
    itm := el "itm", value := el "value", Battery_Voltage := port h no (real 3.7),
    BATTERY_VOLTAGE := el "BATTERY_VOLTAGE", Battery_Current := port h no (real 0.2),
    BATTERY_CURRENT := el "BATTERY_CURRENT", Power_Voltage := port h no (real 5),
    POWER_VOLTAGE := el "POWER_VOLTAGE",
    Defective_Battery_Voltage := el "Defective_Battery_Voltage", iPCA_Properties := properties h,
    Low_Battery_Voltage := el "Low_Battery_Voltage",
    Minimum_Power_Voltage := el "Minimum_Power_Voltage",
    Maximum_Power_Voltage := el "Maximum_Power_Voltage", period_s := el "period_s",
    Using_Battery_Power := port h no no, Remaining_Battery_Time := port h no no,
    Defective_Battery := port h no no, low_battery_warning := port h no no,
    voltage_oor := port h no no,
    assume := fun t => by
      assumption_holds
      norm_num }

/-- `PCA_Function.i`'s features and assumptions. -/
noncomputable def pcaFunctionEnv : SYS.PCA_Function_i.Env :=
  { itm := el "itm", value := el "value", code := el "code", cryp_o_sec := port h no no,
    DRUG_CODE := el "DRUG_CODE", iPCA_Assertions := ghosts h S,
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", DRUG_LIBRARY := el "DRUG_LIBRARY",
    PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, patient_button_request := port h yes no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    last_patient_bolus := el "last_patient_bolus", patient_bolus_checker := bolusChecker h,
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", minimum_time_between_bolus := port h no mtbb,
    bolus_allowed := el "bolus_allowed", patient_request_not_too_soon := port h yes no,
    patient_request_too_soon := port h no no, prescription := port h no (rx h),
    CLINICIAN_APPROVED_SOFT_LIMIT := el "CLINICIAN_APPROVED_SOFT_LIMIT",
    at_max_drug_per_hour := port h no no, begin_infusion := dispatchPort h S.infusing, la := el "la",
    rate_controller := rateController h S, LAST_ACTION_A := el "LAST_ACTION_A",
    RxOKAY := el "RxOKAY", Samples_Per_Hour := el "Samples_Per_Hour",
    iPCA_Properties := properties h, Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE",
    patient_bolus_rate := port h no pbr, SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate := port h no sbr, BASAL_RATE := el "BASAL_RATE",
    basal_rate := port h no basal, PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h no vtb,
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
    SOFT_LIMIT := el "SOFT_LIMIT", LOW_RESERVOIR := el "LOW_RESERVOIR",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION", INPUT_NEEDED := el "INPUT_NEEDED",
    LONG_PAUSE := el "LONG_PAUSE", DRUG_NOT_IN_LIBRARY := el "DRUG_NOT_IN_LIBRARY",
    HARD_LIMIT_VIOLATED := el "HARD_LIMIT_VIOLATED", POWER_VOLTAGE := el "POWER_VOLTAGE",
    Minimum_Power_Voltage := el "Minimum_Power_Voltage",
    Maximum_Power_Voltage := el "Maximum_Power_Voltage", PRIME_FAIL := el "PRIME_FAIL",
    basal_overinfusion := port h no no, basal_underinfusion := port h no no,
    bolus_overinfusion := port h no no, bolus_underinfusion := port h no no,
    cp_reset_alarm := port h no no, defective_btty := port h no no,
    downstream_occlusion := port h no no, drug_not_in_library := port h no no,
    empty_res := port h no no, hard_limit_violation := port h no no,
    low_battery_warning := port h no no, low_res := port h no no,
    max_dose_warning := port h no no, priming_failure := port h no no, pump_hpt := port h yes no,
    square_bolus_overinfusion := port h no no, square_bolus_underinfusion := port h no no,
    upstream_occlusion := port h no no, voltage_oor := port h no no, NO_ALARM := el "NO_ALARM",
    NO_WARNING := el "NO_WARNING", door_open := port h no no,
    assume := fun _ => equation h S }

/-- `Operation_Thread_Group.i`'s features and assumptions. -/
noncomputable def threadGroupEnv : SYS.Operation_Thread_Group_i.Env :=
  { prescription_okay := port h no no, RxOKAY := el "RxOKAY", iPCA_Assertions := ghosts h S,
    PATIENT_REQUEST_NOT_TOO_SOON := NotTooSoonP h S, patient_button_request := port h yes no,
    PATIENT_BUTTON_REQUEST := el "PATIENT_BUTTON_REQUEST",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    last_patient_bolus := el "last_patient_bolus", patient_bolus_checker := bolusChecker h,
    LAST_PATIENT_BOLUS := el "LAST_PATIENT_BOLUS", itm := el "itm", value := el "value",
    minimum_time_between_bolus := port h no mtbb, bolus_allowed := el "bolus_allowed",
    infusion_flow_rate := port h no S.rate, la := el "la", rate_controller := rateController h S,
    KVO_Rate := el "KVO_Rate", iPCA_Properties := properties h,
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE", SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    Prime_Rate := el "Prime_Rate", BASAL_RATE := el "BASAL_RATE",
    max_drug_per_hour := port h no mdh, MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR",
    Samples_Per_Hour := el "Samples_Per_Hour", Period := 1, INFUSION_RATE := el "INFUSION_RATE",
    at_max_drug_per_hour := port h no no, begin_infusion := dispatchPort h S.infusing,
    patient_request_not_too_soon := port h yes no, LAST_ACTION_A := el "LAST_ACTION_A",
    patient_bolus_rate := port h no pbr, square_bolus_rate := port h no sbr,
    basal_rate := port h no basal, PRESCRIBED_VTBI := el "PRESCRIBED_VTBI", vtbi := port h no vtb,
    confirm_soft_limit_exception := port h no no, drug_not_in_library := port h no no,
    reject_soft_limit_exception := port h no no, the_drug_record := port h no (record h),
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
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    patient_bolus_rate_feature := el "patient_bolus_rate_feature",
    max_drug_per_hour_feature := el "max_drug_per_hour_feature",
    minimum_time_between_bolus_feature := el "minimum_time_between_bolus_feature",
    prescription := port h no (rx h), DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", DRUG_LIBRARY := el "DRUG_LIBRARY",
    records := el "records", PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION",
    assume := fun _ => equation h S }

/-- `Generic_Medical_Function.i`'s features and assumptions. -/
noncomputable def gmfEnv : SYS.Generic_Medical_Function_i.Env :=
  { DRUG_LIBRARY := el "DRUG_LIBRARY", iPCA_Assertions := ghosts h S }

/-- `Safety.i`'s features and assumptions. -/
noncomputable def safetyEnv : SYS.Safety_i.Env :=
  { itm := el "itm", value := el "value", i := port h no no, POST_FAIL := el "POST_FAIL",
    iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL",
    CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL" }

/-- `Open_PCA_Context.i`'s features and assumptions. -/
noncomputable def contextEnv : SYS.Open_PCA_Context_i.Env :=
  { INFUSION_RATE := el "INFUSION_RATE", iPCA_Assertions := ghosts h S }

/-- `Operation_Process.i`'s features and assumptions. -/
noncomputable def operationProcessEnv : SYS.Operation_Process_i.Env :=
  { confirm_soft_limit_exception := port h no no, drug_not_in_library := port h no no,
    reject_soft_limit_exception := port h no no, the_drug_record := port h no (record h),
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
    SQUARE_BOLUS_RATE := el "SQUARE_BOLUS_RATE",
    square_bolus_rate_typical := el "square_bolus_rate_typical",
    PATIENT_BOLUS_RATE := el "PATIENT_BOLUS_RATE", patient_bolus_rate := el "patient_bolus_rate",
    MAX_DRUG_PER_HOUR := el "MAX_DRUG_PER_HOUR", max_drug_per_hour := el "max_drug_per_hour",
    BASAL_RATE := el "BASAL_RATE", PRESCRIBED_VTBI := el "PRESCRIBED_VTBI",
    MINIMUM_TIME_BETWEEN_BOLUS := el "MINIMUM_TIME_BETWEEN_BOLUS",
    minimum_time_between_bolus := el "minimum_time_between_bolus", itm := el "itm",
    value := el "value", prescription := port h no (rx h), DRUG_CODE := el "DRUG_CODE",
    Drug_Library_Size := el "Drug_Library_Size", iPCA_Properties := properties h,
    DRUG_LIBRARY := el "DRUG_LIBRARY", records := el "records",
    PATIENT_PRESCRIPTION := el "PATIENT_PRESCRIPTION", get_drug_record := port h yes drugCode,
    load_drug_library := port h yes (library h), dl := el "dl",
    drug_library := port h no (library h), dc := el "dc", k := el "k",
    tdr := port h no (record h), prescription_okay := port h no no,
    NEW_EVENT_RECORD := el "NEW_EVENT_RECORD" }

/-- `Power.i`'s features and assumptions. -/
noncomputable def powerSubsystemEnv : SYS.Power_i.Env :=
  { BATTERY_VOLTAGE := el "BATTERY_VOLTAGE", iPCA_Assertions := ghosts h S,
    BATTERY_CURRENT := el "BATTERY_CURRENT", POWER_VOLTAGE := el "POWER_VOLTAGE" }

/-- `iPCA_Safety.i`'s features and assumptions. -/
noncomputable def ipcaSafetyEnv : SYS.iPCA_Safety_i.Env :=
  { itm := el "itm", value := el "value", i := port h no no, POST_FAIL := el "POST_FAIL",
    iPCA_Assertions := ghosts h S, RAM_FAIL := el "RAM_FAIL", ROM_FAIL := el "ROM_FAIL",
    CPU_FAIL := el "CPU_FAIL", TM_FAIL := el "TM_FAIL" }

/-- `PCA_Alarm_Process.i`'s features and assumptions. -/
noncomputable def alarmProcessEnv : SYS.PCA_Alarm_Process_i.Env :=
  { BASAL_OVER_INFUSION := el "BASAL_OVER_INFUSION", iPCA_Assertions := ghosts h S,
    BOLUS_OVER_INFUSION := el "BOLUS_OVER_INFUSION",
    SQUARE_OVER_INFUSION := el "SQUARE_OVER_INFUSION",
    BASAL_UNDER_INFUSION := el "BASAL_UNDER_INFUSION",
    BOLUS_UNDER_INFUSION := el "BOLUS_UNDER_INFUSION",
    SQUARE_UNDER_INFUSION := el "SQUARE_UNDER_INFUSION" }

/-! ## The whole system -/

/-- A port that fires, connected to one that fires, by each kind of event connection. -/
theorem connected (v w : Occurrence) :
    EventConnectionSemantics (port h yes v) (port h yes w) ∧
      EventConnectionOutSemantics (port h yes v) (port h yes w) ∧
        EventConnectionInSemantics (port h yes v) (port h yes w) :=
  ⟨fun t ht => ⟨t, le_rfl, fires_yes h w, ht.2⟩, fun _ ht => ⟨fires_yes h w, ht.2⟩,
    fun _ ht => ⟨fires_yes h w, ht.2⟩⟩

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
    { ap := port h yes no
      ss := port h yes no
      spc := (connected h no no).2.1
      ap_halt := (connected h no no).2.1
      toPump :=
        { sa := port h yes no
          pump := port h yes no
          ha := (connected h no no).1
          h := (connected h no no).2.2 } }
  errorDetect := port h no no
  errorStop := fun _ ht => absurd ht.1 (not_fires_no h no)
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
      M.genericMedicalFunction.iPCA_Assertions, M.safety.iPCA_Assertions,
      M.context.iPCA_Assertions, M.pcaFunction.iPCA_Assertions,
      M.operationProcess.iPCA_Assertions, M.operationThreadGroup.iPCA_Assertions,
      M.power.iPCA_Assertions, M.ipcaSafety.iPCA_Assertions, M.alarmProcess.iPCA_Assertions],
      o = M.pca.iPCA_Assertions := by
  intro M o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> exact e

/-- In it Alarm_Thread sends `stop_pumping_completely`, and it arrives at the pump's `halt`. -/
theorem model_stops :
    Occurs (model h S).alarm.stop_pumping_completely start ∧
      Arrives (model h S).stopPath.toPump.pump start :=
  ⟨⟨fires_yes h no, rfl⟩, ⟨fires_yes h no, rfl⟩⟩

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

