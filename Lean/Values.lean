import PO
import PC
import PCA
import MDW
import SYS
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# Values:  the values the operation threads send reach their receivers

Prescription_Checker (`PC.lean`) puts the prescription's rates and limits out at its data ports
when it approves a prescription (`oksoft`, `yessoft`), and Rate_Controller (`PCA.lean`) the
infusion flow rate whenever it sets it:  each send is checked at the thread (ReduceAtomic's
SendDataPort), its port's value true when it starts (`PC.«sends:...»`, `PCA.«sends:...»`).  This
file chains each on, across `Operation_Thread_Group.i`'s connection, to its receiver's assumption
of it (`SYS.Operation_Thread_Group_i`, from SYS_0.lean's obligations), as `InfusionRate.lean`
does the rate to the pump:

| connection | from | to |
|---|---|---|
| `pbr_value` | Prescription_Checker's `patient_bolus_rate` | Rate_Controller's `patient_bolus_rate` |
| `sbr_value` | Prescription_Checker's `square_bolus_rate` | Rate_Controller's `square_bolus_rate` |
| `bar_value` | Prescription_Checker's `basal_rate` | Rate_Controller's `basal_rate` |
| `vtb_value` | Prescription_Checker's `vtbi` | Rate_Controller's `vtbi` |
| `mdh_value` | Prescription_Checker's `max_drug_per_hour` | Max_Drug_Per_Hour_Watcher's `max_drug_per_hour` |
| `mtbb_value` | Prescription_Checker's `minimum_time_between_bolus` | Patient_Bolus_Checker's `minimum_time_between_bolus` |
| `pvt_value` | Prescription_Checker's `vtbi` | Patient_Bolus_Checker's `vtbi` |
| `pmd_value` | Prescription_Checker's `max_drug_per_hour` | Patient_Bolus_Checker's `max_drug_per_hour` |
| `dlh_value` | Max_Drug_Per_Hour_Watcher's `drug_in_last_hour` | Patient_Bolus_Checker's `drug_in_last_hour` |
| `ifl_value` | Rate_Controller's `infusion_flow_rate` | Max_Drug_Per_Hour_Watcher's `infusion_flow_rate` |

Each:  whenever the sender takes a transition sending the value, what the receiver assumes of it
holds when the send starts.  The components' VCs are proved apart, each over its
own `Env`:  `PCWiring` and `RCWiring` state that the features the connections' ends read are the
sender's (its usage in the thread group its own occurrence) and the package's ghosts.

Max_Drug_Per_Hour_Watcher (`MDW.lean`, 2026-12-28) sends an event, `at_max_drug_per_hour`, not a
value, across `pom` to Rate_Controller's `at_max_drug_per_hour` (`pom_reaches`):  whenever it takes
`at_max`, what Rate_Controller's port assumes, that the drug infused in the last hour has reached
`MAX_DRUG_PER_HOUR`, holds when the send starts, and the event arrives there, no earlier.

`pvt_value`, `pmd_value` and `dlh_value` (2026-12-29) bring Patient_Bolus_Checker what it needs to
withhold a bolus that would pass the hourly limit:  the prescription's `vtbi` and
`max_drug_per_hour`, and the drug infused in the last hour, as the watcher last totaled it.
-/

namespace Values

variable {ep : PC.Env} {er : PCA.Env} {em : MDW.Env} {eg : SYS.Operation_Thread_Group_i.Env}

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- The features `Operation_Thread_Group.i`'s connections from Prescription_Checker read are its own (its usage
`prescription_checker` its occurrence) and the package's ghosts and properties. -/
structure PCWiring (ep : PC.Env) (eg : SYS.Operation_Thread_Group_i.Env) : Prop where
  iPCA_Assertions : eg.iPCA_Assertions = ep.iPCA_Assertions
  HARD_LIMIT_VIOLATED : eg.HARD_LIMIT_VIOLATED = ep.HARD_LIMIT_VIOLATED
  RxOKAY : eg.RxOKAY = ep.RxOKAY
  prescription_checker : eg.prescription_checker = ep.Prescription_Checker
  myRx : eg.myRx = ep.myRx
  code : eg.code = ep.code
  myDrugRecord : eg.myDrugRecord = ep.myDrugRecord
  drug_name : eg.drug_name = ep.drug_name
  name : eg.name = ep.name
  concentration : eg.concentration = ep.concentration
  vtbi_lower_hard : eg.vtbi_lower_hard = ep.vtbi_lower_hard
  vtbi_feature : eg.vtbi_feature = ep.vtbi_feature
  vtbi_upper_hard : eg.vtbi_upper_hard = ep.vtbi_upper_hard
  basal_rate_lower_hard : eg.basal_rate_lower_hard = ep.basal_rate_lower_hard
  basal_flow_rate : eg.basal_flow_rate = ep.basal_flow_rate
  basal_rate_upper_hard : eg.basal_rate_upper_hard = ep.basal_rate_upper_hard
  patient_bolus_rate_upper_hard : eg.patient_bolus_rate_upper_hard = ep.patient_bolus_rate_upper_hard
  CLINICIAN_APPROVED_SOFT_LIMIT : eg.CLINICIAN_APPROVED_SOFT_LIMIT = ep.CLINICIAN_APPROVED_SOFT_LIMIT
  vtbi_lower_soft : eg.vtbi_lower_soft = ep.vtbi_lower_soft
  vtbi_upper_soft : eg.vtbi_upper_soft = ep.vtbi_upper_soft
  basal_rate_lower_soft : eg.basal_rate_lower_soft = ep.basal_rate_lower_soft
  basal_rate_upper_soft : eg.basal_rate_upper_soft = ep.basal_rate_upper_soft
  patient_bolus_rate_upper_soft : eg.patient_bolus_rate_upper_soft = ep.patient_bolus_rate_upper_soft
  SQUARE_BOLUS_RATE : eg.SQUARE_BOLUS_RATE = ep.SQUARE_BOLUS_RATE
  square_bolus_rate_typical : eg.square_bolus_rate_typical = ep.square_bolus_rate_typical
  PATIENT_BOLUS_RATE : eg.PATIENT_BOLUS_RATE = ep.PATIENT_BOLUS_RATE
  patient_bolus_rate_feature : eg.patient_bolus_rate_feature = ep.patient_bolus_rate_feature
  MAX_DRUG_PER_HOUR : eg.MAX_DRUG_PER_HOUR = ep.MAX_DRUG_PER_HOUR
  max_drug_per_hour_feature : eg.max_drug_per_hour_feature = ep.max_drug_per_hour_feature
  BASAL_RATE : eg.BASAL_RATE = ep.BASAL_RATE
  PRESCRIBED_VTBI : eg.PRESCRIBED_VTBI = ep.PRESCRIBED_VTBI
  MINIMUM_TIME_BETWEEN_BOLUS : eg.MINIMUM_TIME_BETWEEN_BOLUS = ep.MINIMUM_TIME_BETWEEN_BOLUS
  minimum_time_between_bolus_feature : eg.minimum_time_between_bolus_feature = ep.minimum_time_between_bolus_feature
  prescription : eg.prescription = ep.prescription
  itm : eg.itm = ep.itm
  value : eg.value = ep.value
  DRUG_CODE : eg.DRUG_CODE = ep.DRUG_CODE
  the_drug_record : eg.the_drug_record = ep.the_drug_record
  drug_not_in_library : eg.drug_not_in_library = ep.drug_not_in_library
  iPCA_Properties : eg.iPCA_Properties = ep.iPCA_Properties
  Drug_Library_Size : eg.Drug_Library_Size = ep.Drug_Library_Size
  DRUG_LIBRARY : eg.DRUG_LIBRARY = ep.DRUG_LIBRARY
  records : eg.records = ep.records
  confirm_soft_limit_exception : eg.confirm_soft_limit_exception = ep.confirm_soft_limit_exception
  reject_soft_limit_exception : eg.reject_soft_limit_exception = ep.reject_soft_limit_exception
  PATIENT_PRESCRIPTION : eg.PATIENT_PRESCRIPTION = ep.PATIENT_PRESCRIPTION

/-- The features `Operation_Thread_Group.i`'s connections from Rate_Controller read are its own (its usage
`rate_controller` its occurrence) and the package's ghosts and properties. -/
structure RCWiring (er : PCA.Env) (eg : SYS.Operation_Thread_Group_i.Env) : Prop where
  rate_controller : eg.rate_controller = er.Rate_Controller
  la : eg.la = er.la
  iPCA_Assertions : eg.iPCA_Assertions = er.iPCA_Assertions
  LAST_ACTION_A : eg.LAST_ACTION_A = er.LAST_ACTION_A
  square_duration : eg.square_duration = er.square_duration
  SQUARE_BOLUS_DURATION : eg.SQUARE_BOLUS_DURATION = er.SQUARE_BOLUS_DURATION
  begin_infusion : eg.begin_infusion = er.begin_infusion
  RxOKAY : eg.RxOKAY = er.RxOKAY
  patient_request_not_too_soon : eg.patient_request_not_too_soon = er.patient_request_not_too_soon
  PATIENT_REQUEST_NOT_TOO_SOON : eg.PATIENT_REQUEST_NOT_TOO_SOON = er.PATIENT_REQUEST_NOT_TOO_SOON
  at_max_drug_per_hour : eg.at_max_drug_per_hour = er.at_max_drug_per_hour
  MAX_DRUG_PER_HOUR : eg.MAX_DRUG_PER_HOUR = er.MAX_DRUG_PER_HOUR
  iPCA_Properties : eg.iPCA_Properties = er.iPCA_Properties
  Samples_Per_Hour : eg.Samples_Per_Hour = er.Samples_Per_Hour
  INFUSION_RATE : eg.INFUSION_RATE = er.INFUSION_RATE
  Period : eg.Period = er.Period
  PATIENT_BOLUS_RATE : eg.PATIENT_BOLUS_RATE = er.PATIENT_BOLUS_RATE
  patient_bolus_rate : eg.patient_bolus_rate = er.patient_bolus_rate
  itm : eg.itm = er.itm
  value : eg.value = er.value
  SQUARE_BOLUS_RATE : eg.SQUARE_BOLUS_RATE = er.SQUARE_BOLUS_RATE
  square_bolus_rate : eg.square_bolus_rate = er.square_bolus_rate
  BASAL_RATE : eg.BASAL_RATE = er.BASAL_RATE
  basal_rate : eg.basal_rate = er.basal_rate
  PRESCRIBED_VTBI : eg.PRESCRIBED_VTBI = er.PRESCRIBED_VTBI
  vtbi : eg.vtbi = er.vtbi
  minimum_time_between_bolus : eg.minimum_time_between_bolus = er.minimum_time_between_bolus
  MINIMUM_TIME_BETWEEN_BOLUS : eg.MINIMUM_TIME_BETWEEN_BOLUS = er.MINIMUM_TIME_BETWEEN_BOLUS
  Prime_Rate : eg.Prime_Rate = er.Prime_Rate
  Max_Rate : eg.Max_Rate = er.Max_Rate
  Maximum_Bolus_Duration : eg.Maximum_Bolus_Duration = er.Maximum_Bolus_Duration
  KVO_Rate : eg.KVO_Rate = er.KVO_Rate

/-- What Prescription_Checker's `patient_bolus_rate` says of the value it puts out, with its assumptions (which hold at
every instant), is `pbr_value`'s source end's assertion of it. -/
theorem pbr_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«patient_bolus_rate/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .pbr_value (realOf (GetIn ep.patient_bolus_rate ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `patient_bolus_rate` reaches Rate_Controller's patient_bolus_rate.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `patient_bolus_rate`, and when the
send starts what Rate_Controller's patient_bolus_rate assumes of the value holds (`pbr_value`'s target end). -/
theorem pbr_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .pbr_value (realOf (GetIn ep.patient_bolus_rate ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«patient_bolus_rate/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.5.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.5.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .pbr_value _ _ (pbr_value_source w hV)⟩

/-- What Prescription_Checker's `square_bolus_rate` says of the value it puts out, with its assumptions (which hold at
every instant), is `sbr_value`'s source end's assertion of it. -/
theorem sbr_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«square_bolus_rate/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .sbr_value (realOf (GetIn ep.square_bolus_rate ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `square_bolus_rate` reaches Rate_Controller's square_bolus_rate.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `square_bolus_rate`, and when the
send starts what Rate_Controller's square_bolus_rate assumes of the value holds (`sbr_value`'s target end). -/
theorem sbr_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .sbr_value (realOf (GetIn ep.square_bolus_rate ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«square_bolus_rate/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.3.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.3.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .sbr_value _ _ (sbr_value_source w hV)⟩

/-- What Prescription_Checker's `basal_rate` says of the value it puts out, with its assumptions (which hold at
every instant), is `bar_value`'s source end's assertion of it. -/
theorem bar_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«basal_rate/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .bar_value (realOf (GetIn ep.basal_rate ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `basal_rate` reaches Rate_Controller's basal_rate.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `basal_rate`, and when the
send starts what Rate_Controller's basal_rate assumes of the value holds (`bar_value`'s target end). -/
theorem bar_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .bar_value (realOf (GetIn ep.basal_rate ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«basal_rate/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.6.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.6.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .bar_value _ _ (bar_value_source w hV)⟩

/-- What Prescription_Checker's `vtbi` says of the value it puts out, with its assumptions (which hold at
every instant), is `vtb_value`'s source end's assertion of it. -/
theorem vtb_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«vtbi/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .vtb_value (realOf (GetIn ep.vtbi ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `vtbi` reaches Rate_Controller's vtbi.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `vtbi`, and when the
send starts what Rate_Controller's vtbi assumes of the value holds (`vtb_value`'s target end). -/
theorem vtb_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .vtb_value (realOf (GetIn ep.vtbi ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«vtbi/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.2.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.2.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .vtb_value _ _ (vtb_value_source w hV)⟩

/-- What Prescription_Checker's `max_drug_per_hour` says of the value it puts out, with its assumptions (which hold at
every instant), is `mdh_value`'s source end's assertion of it. -/
theorem mdh_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«max_drug_per_hour/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .mdh_value (realOf (GetIn ep.max_drug_per_hour ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `max_drug_per_hour` reaches Max_Drug_Per_Hour_Watcher's max_drug_per_hour.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `max_drug_per_hour`, and when the
send starts what Max_Drug_Per_Hour_Watcher's max_drug_per_hour assumes of the value holds (`mdh_value`'s target end). -/
theorem mdh_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .mdh_value (realOf (GetIn ep.max_drug_per_hour ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«max_drug_per_hour/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.4.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.4.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .mdh_value _ _ (mdh_value_source w hV)⟩

/-- What Prescription_Checker's `vtbi` says of the value it puts out, with its assumptions (which hold at
every instant), is `pvt_value`'s source end's assertion of it. -/
theorem pvt_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«vtbi/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .pvt_value (realOf (GetIn ep.vtbi ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `vtbi` reaches Patient_Bolus_Checker's vtbi.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `vtbi`, and when the
send starts what Patient_Bolus_Checker's vtbi assumes of the value holds (`pvt_value`'s target end). -/
theorem pvt_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .pvt_value (realOf (GetIn ep.vtbi ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«vtbi/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.2.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.2.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .pvt_value _ _ (pvt_value_source w hV)⟩

/-- What Prescription_Checker's `max_drug_per_hour` says of the value it puts out, with its assumptions (which hold at
every instant), is `pmd_value`'s source end's assertion of it. -/
theorem pmd_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«max_drug_per_hour/V» ep t) :
    SYS.Operation_Thread_Group_i.source eg .pmd_value (realOf (GetIn ep.max_drug_per_hour ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `max_drug_per_hour` reaches Patient_Bolus_Checker's max_drug_per_hour.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `max_drug_per_hour`, and when the
send starts what Patient_Bolus_Checker's max_drug_per_hour assumes of the value holds (`pmd_value`'s target end). -/
theorem pmd_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .pmd_value (realOf (GetIn ep.max_drug_per_hour ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«max_drug_per_hour/V» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.4.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.4.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .pmd_value _ _ (pmd_value_source w hV)⟩

/-- What Prescription_Checker's `minimum_time_between_bolus` says of the value it puts out, with its assumptions (which hold at
every instant), is `mtbb_value`'s source end's assertion of it. -/
theorem mtbb_value_source (w : PCWiring ep eg) {t : Time} (hV : PC.«oksoft.7/Q» ep t) :
    SYS.Operation_Thread_Group_i.source eg .mtbb_value (realOf (GetIn ep.minimum_time_between_bolus ep.itm ep.value t)) t := by
  have hA := ep.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.iPCA_Assertions, w.HARD_LIMIT_VIOLATED, w.RxOKAY, w.prescription_checker, w.myRx, w.code, w.myDrugRecord,
      w.drug_name, w.name, w.concentration, w.vtbi_lower_hard, w.vtbi_feature,
      w.vtbi_upper_hard, w.basal_rate_lower_hard, w.basal_flow_rate, w.basal_rate_upper_hard,
      w.CLINICIAN_APPROVED_SOFT_LIMIT, w.vtbi_lower_soft, w.vtbi_upper_soft,
      w.basal_rate_lower_soft, w.basal_rate_upper_soft,
      w.patient_bolus_rate_upper_hard, w.patient_bolus_rate_upper_soft, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate_typical, w.PATIENT_BOLUS_RATE, w.patient_bolus_rate_feature,
      w.MAX_DRUG_PER_HOUR, w.max_drug_per_hour_feature, w.BASAL_RATE, w.PRESCRIBED_VTBI,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.minimum_time_between_bolus_feature, w.prescription, w.itm,
      w.value, w.DRUG_CODE, w.the_drug_record, w.drug_not_in_library, w.iPCA_Properties,
      w.Drug_Library_Size, w.DRUG_LIBRARY, w.records, w.confirm_soft_limit_exception,
      w.reject_soft_limit_exception, w.PATIENT_PRESCRIPTION]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Prescription_Checker's `minimum_time_between_bolus` reaches Patient_Bolus_Checker's minimum_time_between_bolus.**  In every run of Prescription_Checker that starts in
`powerOn` with its assertion true, whenever it takes `oksoft`, `yessoft`, it sends at `minimum_time_between_bolus`, and when the
send starts what Patient_Bolus_Checker's minimum_time_between_bolus assumes of the value holds (`mtbb_value`'s target end). -/
theorem mtbb_value_reaches (w : PCWiring ep eg) {n : ℕ} (r : Run (PC.machine ep) n)
    (hinit : 0 < n → r.state 0 = PC.State.powerOn ∧ PC.assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PC.Trans.oksoft ∨
      r.step i = PC.Trans.yessoft) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .mtbb_value (realOf (GetIn ep.minimum_time_between_bolus ep.itm ep.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PC.«oksoft.7/Q» ep (birth snd) := by
    rcases hτ with h | h
    · exact PC.«sends:oksoft.7.2» ep r hinit hi h
    · exact PC.«sends:yessoft.2.7.2» ep r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .mtbb_value _ _ (mtbb_value_source w hV)⟩

/-- What Rate_Controller's `infusion_flow_rate` says of the value it puts out, with its assumptions (which hold at
every instant), is `ifl_value`'s source end's assertion of it. -/
theorem ifl_value_source (w : RCWiring er eg) {t : Time} (hV : PCA.«infusion_flow_rate/V» er t) :
    SYS.Operation_Thread_Group_i.source eg .ifl_value (realOf (GetIn er.infusion_flow_rate er.itm er.value t)) t := by
  have hA := er.assume t
  simp only [SYS.Operation_Thread_Group_i.source, w.rate_controller, w.la, w.iPCA_Assertions, w.LAST_ACTION_A, w.begin_infusion, w.RxOKAY,
      w.patient_request_not_too_soon, w.PATIENT_REQUEST_NOT_TOO_SOON, w.at_max_drug_per_hour,
      w.MAX_DRUG_PER_HOUR, w.iPCA_Properties, w.Samples_Per_Hour, w.INFUSION_RATE, w.Period,
      w.PATIENT_BOLUS_RATE, w.patient_bolus_rate, w.itm, w.value, w.SQUARE_BOLUS_RATE,
      w.square_bolus_rate, w.BASAL_RATE, w.basal_rate, w.PRESCRIBED_VTBI, w.vtbi,
      w.square_duration, w.SQUARE_BOLUS_DURATION, w.minimum_time_between_bolus,
      w.MINIMUM_TIME_BETWEEN_BOLUS, w.Prime_Rate, w.Max_Rate, w.Maximum_Bolus_Duration, w.KVO_Rate]
  simp only [PO.dsl_and] at hA ⊢
  casesm* _ ∧ _
  and_intros <;> first | assumption | exact hV

/-- **Rate_Controller's `infusion_flow_rate` reaches Max_Drug_Per_Hour_Watcher's infusion_flow_rate.**  In every run of Rate_Controller that starts in
`powerOn` with its assertion true, whenever it takes `rxpri`, `prd_end_priming`, `prd_timeout`, `pri`, `sap`, `patient_button`, `vtbi_delivered`, `square_bolus`, `square_delivered`, `pb_square`, `pb_square_delivered`, `alarm_halt_ButtonDuringSquare_hw_detected_failure`, `alarm_halt_ButtonDuringSquare_stop_pumping_completely`, `alarm_halt_PumpCCBRate_hw_detected_failure`, `alarm_halt_PumpCCBRate_stop_pumping_completely`, `alarm_halt_PumpBasalRate_hw_detected_failure`, `alarm_halt_PumpBasalRate_stop_pumping_completely`, `alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`, `alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`, `alarm_kvo_ButtonDuringSquare`, `alarm_kvo_PumpCCBRate`, `alarm_kvo_PumpBasalRate`, `alarm_kvo_PumpPatientButtonVTBI`, `stop_PumpBasalRate`, `stop_PumpPatientButtonVTBI`, `stop_PumpCCBRate`, `stop_ButtonDuringSquare`, `stop_PumpKVORate`, `alarm_halt_WaitForStart_hw_detected_failure`, `alarm_halt_WaitForStart_stop_pumping_completely`, `alarm_halt_Priming_hw_detected_failure`, `alarm_halt_Priming_stop_pumping_completely`, `alarm_halt_PumpKVORate_hw_detected_failure`, `alarm_halt_PumpKVORate_stop_pumping_completely`, `alarm_kvo_WaitForStart`, `alarm_kvo_Priming`, `network_kvo_PumpBasalRate`, `network_kvo_PumpPatientButtonVTBI`, `network_kvo_PumpCCBRate`, `network_kvo_ButtonDuringSquare`, `resume_network_kvo`, `alarm_kvo_PumpNetworkKVORate`, `alarm_halt_PumpNetworkKVORate_hw_detected_failure`, `alarm_halt_PumpNetworkKVORate_stop_pumping_completely`, `stop_PumpNetworkKVORate`, `flush_WaitForStart`, `flush_PumpingSuspended`, `end_flush`, `alarm_halt_Flushing_hw_detected_failure`, `alarm_halt_Flushing_stop_pumping_completely`, it sends at `infusion_flow_rate`, and when the
send starts what Max_Drug_Per_Hour_Watcher's infusion_flow_rate assumes of the value holds (`ifl_value`'s target end). -/
theorem ifl_value_reaches (w : RCWiring er eg) {n : ℕ} (r : Run (PCA.machine er) n)
    (hinit : 0 < n → r.state 0 = PCA.State.powerOn ∧ PCA.assertion er .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n)
    (hτ : r.step i = PCA.Trans.rxpri ∨
      r.step i = PCA.Trans.prd_end_priming ∨
      r.step i = PCA.Trans.prd_timeout ∨
      r.step i = PCA.Trans.pri ∨
      r.step i = PCA.Trans.sap ∨
      r.step i = PCA.Trans.patient_button ∨
      r.step i = PCA.Trans.vtbi_delivered ∨
      r.step i = PCA.Trans.square_bolus ∨
      r.step i = PCA.Trans.square_delivered ∨
      r.step i = PCA.Trans.pb_square ∨
      r.step i = PCA.Trans.pb_square_delivered ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_ButtonDuringSquare_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpCCBRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpBasalRate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.alarm_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.alarm_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpBasalRate ∨
      r.step i = PCA.Trans.stop_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.stop_PumpCCBRate ∨
      r.step i = PCA.Trans.stop_ButtonDuringSquare ∨
      r.step i = PCA.Trans.stop_PumpKVORate ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_WaitForStart_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_Priming_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Priming_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.alarm_kvo_WaitForStart ∨
      r.step i = PCA.Trans.alarm_kvo_Priming ∨
      r.step i = PCA.Trans.network_kvo_PumpBasalRate ∨
      r.step i = PCA.Trans.network_kvo_PumpPatientButtonVTBI ∨
      r.step i = PCA.Trans.network_kvo_PumpCCBRate ∨
      r.step i = PCA.Trans.network_kvo_ButtonDuringSquare ∨
      r.step i = PCA.Trans.resume_network_kvo ∨
      r.step i = PCA.Trans.alarm_kvo_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_PumpNetworkKVORate_stop_pumping_completely ∨
      r.step i = PCA.Trans.stop_PumpNetworkKVORate ∨
      r.step i = PCA.Trans.flush_WaitForStart ∨
      r.step i = PCA.Trans.flush_PumpingSuspended ∨
      r.step i = PCA.Trans.end_flush ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_hw_detected_failure ∨
      r.step i = PCA.Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .ifl_value (realOf (GetIn er.infusion_flow_rate er.itm er.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, PCA.«infusion_flow_rate/V» er (birth snd) := by
    rcases hτ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact PCA.«sends:rxpri.4» er r hinit hi h
    · exact PCA.«sends:prd_end_priming.4» er r hinit hi h
    · exact PCA.«sends:prd_timeout.3» er r hinit hi h
    · exact PCA.«sends:pri.4» er r hinit hi h
    · exact PCA.«sends:sap.4» er r hinit hi h
    · exact PCA.«sends:patient_button.4» er r hinit hi h
    · exact PCA.«sends:vtbi_delivered.3» er r hinit hi h
    · exact PCA.«sends:square_bolus.5» er r hinit hi h
    · exact PCA.«sends:square_delivered.3» er r hinit hi h
    · exact PCA.«sends:pb_square.5» er r hinit hi h
    · exact PCA.«sends:pb_square_delivered.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_ButtonDuringSquare_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpCCBRate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpBasalRate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:stop_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpKVORate.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_WaitForStart_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Priming_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpKVORate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_WaitForStart.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_Priming.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpBasalRate.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpPatientButtonVTBI.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_PumpCCBRate.4» er r hinit hi h
    · exact PCA.«sends:network_kvo_ButtonDuringSquare.4» er r hinit hi h
    · exact PCA.«sends:resume_network_kvo.4» er r hinit hi h
    · exact PCA.«sends:alarm_kvo_PumpNetworkKVORate.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4» er r hinit hi h
    · exact PCA.«sends:stop_PumpNetworkKVORate.4» er r hinit hi h
    · exact PCA.«sends:flush_WaitForStart.4» er r hinit hi h
    · exact PCA.«sends:flush_PumpingSuspended.4» er r hinit hi h
    · exact PCA.«sends:end_flush.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_hw_detected_failure.4» er r hinit hi h
    · exact PCA.«sends:alarm_halt_Flushing_stop_pumping_completely.4» er r hinit hi h
  exact ⟨snd, SYS.Operation_Thread_Group_i.Operation_Thread_Group_i_correct eg .ifl_value _ _ (ifl_value_source w hV)⟩

/-- The features `pom`'s and `dlh_value`'s target ends read, of the package's ghosts and properties, are
Max_Drug_Per_Hour_Watcher's. -/
structure MDWWiring (em : MDW.Env) (eg : SYS.Operation_Thread_Group_i.Env) : Prop where
  iPCA_Assertions : eg.iPCA_Assertions = em.iPCA_Assertions
  iPCA_Properties : eg.iPCA_Properties = em.iPCA_Properties
  MAX_DRUG_PER_HOUR : eg.MAX_DRUG_PER_HOUR = em.MAX_DRUG_PER_HOUR
  DRUG_IN_LAST_HOUR : eg.DRUG_IN_LAST_HOUR = em.DRUG_IN_LAST_HOUR
  Samples_Per_Hour : eg.Samples_Per_Hour = em.Samples_Per_Hour
  INFUSION_RATE : eg.INFUSION_RATE = em.INFUSION_RATE
  Period : eg.Period = em.Period

/-- **Max_Drug_Per_Hour_Watcher's `at_max_drug_per_hour` reaches Rate_Controller's.**  In every run
of the watcher that starts in `powerOn` with its assertion true, whenever it takes `at_max`, it
sends at `at_max_drug_per_hour`;  when the send starts what Rate_Controller's port assumes holds
(`pom`'s target end:  the watcher's guaranty is that assumption);  and the event arrives there. -/
theorem pom_reaches (w : MDWWiring em eg)
    (c : EventConnectionSemantics em.at_max_drug_per_hour er.at_max_drug_per_hour)
    {n : ℕ} (r : Run (MDW.machine em) n)
    (hinit : 0 < n → r.state 0 = MDW.State.powerOn ∧ MDW.assertion em .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = MDW.Trans.at_max) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .pom () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives er.at_max_drug_per_hour u := by
  obtain ⟨snd, ho, hM⟩ := MDW.«sends:at_max.2» em r hinit hi hτ
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.Operation_Thread_Group_i.target, w.iPCA_Assertions, w.iPCA_Properties,
    w.MAX_DRUG_PER_HOUR, w.Samples_Per_Hour, w.INFUSION_RATE, w.Period]
  exact hM

/-- **Max_Drug_Per_Hour_Watcher's `drug_in_last_hour` reaches Patient_Bolus_Checker's.**  In every
run of the watcher that starts in `powerOn` with its assertion true, whenever it takes a sample
(`fill`, `slide`), it sends at `drug_in_last_hour`;  when the send starts the ghost
`DRUG_IN_LAST_HOUR` is the sum of the last hour's samples of the infusion rate
(`MDW.«drug_in_last_hour/V»`), and the value sent is it, as Patient_Bolus_Checker's port assumes
(`dlh_value`'s target end:  the watcher's value is that assumption). -/
theorem dlh_value_reaches (w : MDWWiring em eg) {n : ℕ} (r : Run (MDW.machine em) n)
    (hinit : 0 < n → r.state 0 = MDW.State.powerOn ∧ MDW.assertion em .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = MDW.Trans.fill ∨ r.step i = MDW.Trans.slide) :
    ∃ snd : Occurrence, MDW.«drug_in_last_hour/V» em (birth snd) ∧
      SYS.Operation_Thread_Group_i.target eg .dlh_value
        (realOf (GetIn em.drug_in_last_hour em.itm em.value (birth snd))) (birth snd) := by
  obtain ⟨snd, hV⟩ : ∃ snd : Occurrence, MDW.«drug_in_last_hour/V» em (birth snd) := by
    rcases hτ with h | h
    · exact MDW.«sends:fill.3» em r hinit hi h
    · exact MDW.«sends:slide.3» em r hinit hi h
  refine ⟨snd, hV, ?_⟩
  simp only [SYS.Operation_Thread_Group_i.target, w.iPCA_Assertions, w.DRUG_IN_LAST_HOUR]
  exact hV.2

end Values
