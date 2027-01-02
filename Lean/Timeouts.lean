import Timeline
open SFS PO
set_option linter.unusedSectionVars false

/-!
# Timeouts:  the pump has runs that take each of its timeouts

`PrimeTimeout.lean` has a run that takes `prd_timeout`.  The other transitions of the pump's
threads dispatched on time passing are Rate_Controller's `vtbi_delivered`, `square_delivered` and
`pb_square_delivered`, each the end of a bolus, and Power_Control's `bbc1`, its period
(`ElapsedSince`, a timeout with no ports).  Here one use of the pump takes them all
(`takes_timeouts`):

| at | Rate_Controller | it then infuses at, ml per hour |
|---|---|---|
| 0 s | `go`:  power on | 0 |
| 0 s | `rxo`, `pbrok`, `rxpri`:  the prescription is checked and priming starts | 600 |
| 6 s | **`prd_timeout`**:  priming has lasted 6 s | 0 |
| 10 s | `sap`:  the clinician starts the infusion | 2, basal |
| 20 s | `patient_button`:  the patient requests a bolus, 1 ml at 60 ml per hour, with the basal | 62 |
| 80 s | **`vtbi_delivered`**:  it has lasted 60 s | 2 |
| 1000 s | `square_request`, `square_bolus`:  the clinician requests a bolus, of a duration within its limits, 900 s | 6 |
| 1010 s | `pb_square`:  the patient requests one during it, 15 minutes after the last;  890 s of the clinician's remain | 62 |
| 1070 s | **`pb_square_delivered`**:  it has lasted 60 s, and the clinician's resumes | 6 |
| 1960 s | **`square_delivered`**:  the 890 s that remained have passed | 2 |

and Power_Control's `bbc1` is taken at 60 s and 120 s.  Both are runs in one `WholeSystem.Model`,
`ModelExists.model` with this `story`, in order (`Timeline.InOrder`) and correct (`PO.Correct`).
The patient's requests are events that `PATIENT_REQUEST_NOT_TOO_SOON` holds of, as
Rate_Controller assumes:  its button is pressed at them and at no time in the 15 minutes before.

It assumes what `PrimeTimeout.lean` does, for longer:  `Function.Surjective featureAccess`, and
that time is recorded to 1961 s, with ticks at the microsteps at which something changes (`Ticks`,
satisfiable by `Timeline.ticks_possible`).

**Not here:**  Boss_Thread, whose twelve timeouts are in `iPCA_Boss.sysml`.  It is
proved correct (`BT.lean`, 2026-12-29), but no run is given that takes them.
-/

namespace Timeouts
open ModelExists Timeline

/-- The seconds at which something happens, and the next 1 s and 5 ms samples. -/
noncomputable def when_ : Finset ℝ := {0, 1, 6, 7, 10, 11, 20, 21, 60, 80, 81, 120, 1000, 1001,
  1010, 1011, 1070, 1071, 1960, 1961, 0.005, 6.005, 10.005, 20.005,
  80.005, 1000.005, 1010.005, 1070.005, 1960.005}

/-! Each is one, proved once:  the steps below look them up. -/
@[simp] theorem mem_0 : (0 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1 : (1 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_6 : (6 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_7 : (7 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_10 : (10 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_11 : (11 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_20 : (20 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_21 : (21 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_60 : (60 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_80 : (80 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_81 : (81 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_120 : (120 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1000 : (1000 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1001 : (1001 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1010 : (1010 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1011 : (1011 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1070 : (1070 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1071 : (1071 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1960 : (1960 : ℝ) ∈ when_ := by simp [when_]
@[simp] theorem mem_1961 : (1961 : ℝ) ∈ when_ := by simp [when_]

variable (T : Ticks when_ 32)

/-- The last action `a`. -/
noncomputable abbrev action (a : String) : Occurrence := .const (enumItem "LastAction" a)

/-- The patient presses the button at 20 s and at 1010 s, for a second. -/
noncomputable def button : Occurrence :=
  change (moment 20 0) no (change (moment 21 0) yes (change (moment 1010 0) no
    (change (moment 1011 0) yes no)))

include T in
theorem button_pressed {t : Time} (ht : button t = trueItem) :
    20 ≤ seconds t ∧ seconds t < 21 ∨ 1010 ≤ seconds t := by
  have hn : no t ≠ trueItem := trueItem_ne_falseItem.symm
  unfold button at ht
  by_cases h1 : t < moment 20 0
  · rw [change_before h1] at ht; exact absurd ht hn
  rw [change_after (tick T (by simp) (by simp)) h1] at ht
  by_cases h2 : t < moment 21 0
  · exact .inl (seconds_window T (by simp) (by simp) (by simp) ⟨not_lt.mp h1, h2⟩)
  rw [change_after (tick T (by simp) (by simp)) h2] at ht
  by_cases h3 : t < moment 1010 0
  · rw [change_before h3] at ht; exact absurd ht hn
  right
  have := seconds_le_of_le (not_lt.mp h3)
  rwa [moment_seconds T (by simp) (by simp)] at this

include T in
theorem button_request (t : Time) (ht : seconds t ∈ ({20, 1010} : Set ℝ)) :
    button t = trueItem ∧
      ∀ u : Time, seconds t - 900 < seconds u → seconds u < seconds t → button u ≠ trueItem := by
  have at_ : ∀ {s s' : ℝ}, s ∈ when_ → s' ∈ when_ → seconds t = s → s < s' →
      moment s 0 ≤ t ∧ t < moment s' 0 := by
    intro s s' hs hs' h h'
    constructor
    · show (moment s 0).val ≤ t.val
      rw [moment_val T hs (Nat.zero_le _)]
      exact toLex_le_toLex.mpr (.inr ⟨h.symm, Nat.zero_le _⟩)
    · exact seconds_lt _ _ (by rwa [h, moment_seconds T hs' (Nat.zero_le _)])
  refine ⟨?_, fun u h1 h2 hu => ?_⟩
  · rcases ht with ht | ht
    · obtain ⟨h1, h2⟩ := at_ (s' := 21) (by simp) (by simp) ht (by norm_num)
      rw [button, change_after (tick T (by simp) (by simp)) (not_lt.mpr h1), change_before h2]
      rfl
    · obtain ⟨h1, h2⟩ := at_ (s' := 1011) (by simp) (by simp) ht (by norm_num)
      have h3 : ∀ {s : ℝ}, s ∈ when_ → s < 1010 → ¬ t < moment s 0 := fun hs hl =>
        not_lt.mpr (((moment_le T hs (by simp) (by simp) (by simp)).mpr (.inl hl)).trans h1)
      rw [button, change_after (tick T (by simp) (by simp)) (h3 (by simp) (by norm_num)),
        change_after (tick T (by simp) (by simp)) (h3 (by simp) (by norm_num)),
        change_after (tick T (by simp) (by simp)) (not_lt.mpr h1), change_before h2]
      rfl
  · rcases button_pressed T hu with ⟨h3, h4⟩ | h3 <;> rcases ht with ht | ht <;>
      rw [show seconds t = _ from ht] at h1 h2 <;> linarith

set_option maxHeartbeats 1600000 in
/-- What happens, and when. -/
noncomputable def story : Story where
  infusingAt := {0, 10}
  primingAt := {0}
  requestAt := {20, 1010}
  bolusAt := {1000}
  alarmAt := never
  infusing := there
  priming := there
  request := there
  bolus := there
  button := button
  overheated := no
  pbDuration := change (moment 0 16) nothing (real 60)
  squareRemaining := change (moment 1000 7) nothing (change (moment 1010 4) (real 900) (real 890))
  tla := change (moment 1000 9) nothing (change (moment 1070 3) (real 1000) (real 1070))
  lastAction :=
    change (moment 0 24) (action "PowerOn") (change (moment 6 3) (action "StartPriming")
    (change (moment 10 4) (action "EndPriming") (change (moment 20 4) (action "StartButton")
    (change (moment 80 3) (action "PatientButton") (change (moment 1000 11) (action "ResumeBasal")
    (change (moment 1010 6) (action "StartSquareBolus")
    (change (moment 1070 5) (action "PatientButton")
    (change (moment 1960 3) (action "ResumeSquareBolus") (action "ResumeBasal")))))))))
  rate :=
    change (moment 0 26) (real 0) (change (moment 6 5) (real (mlph 600))
    (change (moment 10 6) (real 0) (change (moment 20 6) (real (mlph 2))
    (change (moment 80 5) (real (mlph 62)) (change (moment 1000 13) (real (mlph 2))
    (change (moment 1010 8) (real (mlph 6)) (change (moment 1070 7) (real (mlph 62))
    (change (moment 1960 5) (real (mlph 6)) (real (mlph 2))))))))))
  request_ok := button_request T
  alarm_ok := fun _ ht => ht.elim
  rate_sampled := by
    refine sampled_change T 0 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal 0)) ?_
    refine sampled_change T 6 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 600))) ?_
    refine sampled_change T 10 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal 0)) ?_
    refine sampled_change T 20 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 2))) ?_
    refine sampled_change T 80 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 62))) ?_
    refine sampled_change T 1000 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 2))) ?_
    refine sampled_change T 1010 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 6))) ?_
    refine sampled_change T 1070 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 62))) ?_
    refine sampled_change T 1960 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 6))) ?_
    exact discrete_const (ofReal (mlph 2))
  action_sampled := by
    refine sampled_change_period T (by norm_num) 0 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 1200 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 2000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 4000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 16000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 200000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 202000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 214000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 392000 (by norm_num) (by simp)
      (by norm_num [when_]) (by simp) (by simp)
      (discrete_const _) ?_
    exact discrete_const _
  rate_ok := fun t ht => by
    iterate 9
      refine rate_change T (by simp) (by simp) (by simp) (by simp) (by simp) ht
        (by simp [rateFor, action_iff, real, const, const_apply, realOf_ofReal]) ?_
    simp [rateFor, action_iff, real, const, const_apply, realOf_ofReal]

variable (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

attribute [local instance] ModelExists.events ModelExists.arrivals

/-- Rate_Controller's features in it. -/
noncomputable abbrev env : PCA.Env := rateControllerEnv h (story T)

/-! ## The transitions -/

theorem does_go : PCA.«sem:go» (env T h) (during 0 1 0 8) := by
  refine ⟨during 0 2 0 3, during 0 4 0 4, during 0 5 0 6, during 0 7 0 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ <;> holds_at T story [PCA.M_powerOn, PCA.M_WaitForRx, PCA.«go.1/W», PCA.«go.1/Q», PCA.«go.3/Q»]

theorem does_rxo : PCA.«sem:rxo» (env T h) (during 0 10 0 12) := by
  refine ⟨during 0 11 0 11, ?_, ?_, ?_⟩ <;> intro _ <;> holds_at T story [PCA.«rxo.1/Q»]

theorem does_pbrok : PCA.«sem:pbrok» (env T h) (during 0 14 0 19) := by
  refine ⟨during 0 15 0 16, during 0 17 0 18, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«pbrok/P», PCA.M_RxApproved]

theorem does_rxpri : PCA.«sem:rxpri» (env T h) (during 0 21 0 31) := by
  refine ⟨during 0 22 0 22, during 0 23 0 24, during 0 25 0 26, during 0 27 0 27, during 0 28 0 29, during 0 30 0 30,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«rxpri.1/Q», PCA.«rxpri.2/Q», PCA.«rxpri.3/Q», PCA.«rxpri.4/Q», PCA.«rxpri.5/Q», PCA.M_Priming]

theorem does_prd_timeout : PCA.«sem:prd_timeout» (env T h) (during 6 1 6 10) := by
  refine ⟨during 6 2 6 3, during 6 4 6 5, during 6 6 6 6, during 6 7 6 8, during 6 9 6 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ <;> holds_at T story [PCA.«prd_end_priming.2/W», PCA.«prd_end_priming.2/Q»,
      PCA.«prd_end_priming.3/Q», PCA.«prd_end_priming.5/Q», PCA.M_WaitForStart]

theorem does_sap : PCA.«sem:sap» (env T h) (during 10 1 10 11) := by
  refine ⟨during 10 2 10 2, during 10 3 10 4, during 10 5 10 6, during 10 7 10 7, during 10 8 10 9, during 10 10 10 10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«sap.1/Q», PCA.«sap.2/Q», PCA.«sap.3/Q», PCA.«sap.5/Q», PCA.M_PumpBasalRate]

theorem does_patient_button : PCA.«sem:patient_button» (env T h) (during 20 1 20 11) := by
  refine ⟨during 20 2 20 2, during 20 3 20 4, during 20 5 20 6, during 20 7 20 7, during 20 8 20 9, during 20 10 20 10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«patient_button.1/Q», PCA.«patient_button.2/Q»,
      PCA.«patient_button.3/Q», PCA.«patient_button.5/Q», PCA.M_PumpPatientButtonVTBI]

theorem does_vtbi_delivered : PCA.«sem:vtbi_delivered» (env T h) (during 80 1 80 10) := by
  refine ⟨during 80 2 80 3, during 80 4 80 5, during 80 6 80 6, during 80 7 80 8, during 80 9 80 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ <;> holds_at T story [PCA.«vtbi_delivered.1/W», PCA.«vtbi_delivered.1/Q»,
      PCA.«sap.3/Q», PCA.«sap.5/Q», PCA.M_PumpBasalRate]

theorem does_square_request : PCA.«sem:square_request» (env T h) (during 1000 1 1000 3) := by
  refine ⟨during 1000 2 1000 2,
    ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«square_request.1/Q»]

theorem does_square_bolus : PCA.«sem:square_bolus» (env T h) (during 1000 5 1000 18) := by
  refine ⟨during 1000 6 1000 7, during 1000 8 1000 9, during 1000 10 1000 11, during 1000 12 1000 13, during 1000 14 1000 14, during 1000 15 1000 16, during 1000 17 1000 17,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«square_bolus/P», PCA.«square_bolus.1/Q», PCA.«square_bolus.3/Q», PCA.«square_bolus.4/Q», PCA.«square_bolus.6/Q», PCA.M_PumpCCBRate]

theorem does_pb_square : PCA.«sem:pb_square» (env T h) (during 1010 1 1010 13) := by
  refine ⟨during 1010 2 1010 2, during 1010 3 1010 4, during 1010 5 1010 6, during 1010 7 1010 8, during 1010 9 1010 9, during 1010 10 1010 11, during 1010 12 1010 12,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«pb_square.1/Q», PCA.«square_bolus.1/Q», PCA.«pb_square.3/Q», PCA.«pb_square.4/Q», PCA.«pb_square.6/Q», PCA.M_ButtonDuringSquare]

theorem does_pb_square_delivered : PCA.«sem:pb_square_delivered» (env T h) (during 1070 1 1070 12) := by
  refine ⟨during 1070 2 1070 3, during 1070 4 1070 5, during 1070 6 1070 7, during 1070 8 1070 8, during 1070 9 1070 10, during 1070 11 1070 11,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«square_bolus.1/Q», PCA.«pb_square_delivered.2/Q», PCA.«square_bolus.4/Q», PCA.«square_bolus.6/Q», PCA.M_PumpCCBRate]

theorem does_square_delivered : PCA.«sem:square_delivered» (env T h) (during 1960 1 1960 10) := by
  refine ⟨during 1960 2 1960 3, during 1960 4 1960 5, during 1960 6 1960 6, during 1960 7 1960 8, during 1960 9 1960 9,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«vtbi_delivered.1/W», PCA.«vtbi_delivered.1/Q», PCA.«sap.3/Q», PCA.«sap.5/Q», PCA.M_PumpBasalRate]

/-! ## The timeouts -/

include T in
theorem after_zero {u : Time} (hu : 0 < seconds u) {k : ℕ} (hk : k ≤ 32) : ¬ u < moment 0 k :=
  fun hl => absurd ((seconds_le_of_lt hl).trans_eq (moment_seconds T (s := 0) (by simp) hk)) (not_le.mpr hu)

/-- A patient's bolus lasts 60 s. -/
theorem pb_lasts {u : Time} (hu : 0 < seconds u) :
    realOf (Get (env T h).Rate_Controller (env T h).pb_duration u) = 60 := by
  have h1 := after_zero T hu (k := 16) (by simp)
  simp [Get, interpValAt, rateControllerEnv, access_obj, look, rateController, story, change_after, tick T, h1, real,
    const, const_apply, realOf_ofReal]
/-- A clinician's lasts 900 s, until a patient's interrupts it. -/
theorem remains_900 {u : Time} (h1 : moment 1000 19 ≤ u) (h2 : u < moment 1010 0) :
    realOf (Get (env T h).Rate_Controller (env T h).square_remaining u) = 900 := by
  have h3 : ¬ u < moment 1000 7 := not_lt.mpr
    (((moment_le T (by simp) (by simp) (by simp) (by simp)).mpr (.inr ⟨rfl, by simp⟩)).trans h1)
  have h4 : u < moment 1010 4 := h2.trans_le
    ((moment_le T (by simp) (by simp) (by simp) (by simp)).mpr (.inr ⟨rfl, by simp⟩))
  simp [Get, interpValAt, rateControllerEnv, access_obj, look, rateController, story, change_after,
    change_before, tick T, h3, h4, real, const, const_apply, realOf_ofReal]
/-- Of that 890 s remain, 10 s having passed. -/
theorem remains_890 {u : Time} (h1 : moment 1070 13 ≤ u) :
    realOf (Get (env T h).Rate_Controller (env T h).square_remaining u) = 890 := by
  have h3 : ¬ u < moment 1000 7 := not_lt.mpr
    (((moment_le T (by simp) (by simp) (by simp) (by simp)).mpr (.inl (by norm_num))).trans h1)
  have h4 : ¬ u < moment 1010 4 := not_lt.mpr
    (((moment_le T (by simp) (by simp) (by simp) (by simp)).mpr (.inl (by norm_num))).trans h1)
  simp [Get, interpValAt, rateControllerEnv, access_obj, look, rateController, story, change_after,
    tick T, h3, h4, real, const, const_apply, realOf_ofReal]

include T in
/-- An event at one of a port's seconds is dispatched on. -/
theorem arrives {E : Set ℝ} {s : ℝ} (hs : s ∈ when_) (hE : s ∈ E) :
    interpAt (Assert.DSLCond.toCond (dispatchPort h E there)) (moment s 0) ∧
      ∃ v : Item, Assert.DSLMem.mem v (GetIn (dispatchPort h E there) (el "incomingBuffer")
        (el "elements") (moment s 0)) := by
  refine ⟨(event_dispatch h E there _).mpr ?_, ?_⟩
  · rw [moment_seconds T hs (Nat.zero_le _)]
    exact ⟨hE, tick_instant T hs⟩
  · simpa [GetIn, dispatchPort, access_obj, look, interpValAt] using waiting _

/-- There is none at other seconds. -/
theorem no_event {E : Set ℝ} {q : Occurrence} {u : Time} {p : Prop} (hE : seconds u ∉ E) :
    ¬ (interpAt (Assert.DSLCond.toCond (dispatchPort h E q)) u ∧ p) :=
  fun a => hE ((event_dispatch h E q u).mp a.1).1

/-- `seconds u`, between the bounds in the context, is none of those of a port's events. -/
macro "not_then" : tactic => `(tactic|
  (intro hE
   simp only [story, Set.mem_insert_iff, Set.mem_singleton_iff] at hE
   first
   | linarith
   | (rcases hE with hE | hE <;> linarith)))

variable {o : Occurrence}

theorem X_prd_timeout (ho : birth o = moment 0 32) :
    PCA.X_prd_timeout (env T h) o (moment 6 0) := by
  have h6 : (6.0 : ℝ) = 6 := by norm_num
  rw [PCA.X_prd_timeout, h6]
  refine ⟨timedOut T h (s0 := 0) (by simp) (by simp) (by norm_num) (by simp [story])
    (by simp +contextual [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a)
  · exact (event_no h no _).mp a.1
  · exact not_timedOut h (by not_then) a
  · exact (event_no h _ _).mp a.1
  · exact (event_no h _ _).mp a.1
  · exact (event_no h _ _).mp a.1

theorem X_sap (ho : birth o = moment 6 11) : PCA.X_sap (env T h) o (moment 10 0) := by
  refine ⟨arrives T h (by simp) (by simp [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a)
  · exact no_event h (by not_then) a
  · exact no_event h (by not_then) a
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_patient_button (ho : birth o = moment 10 12) :
    PCA.X_patient_button (env T h) o (moment 20 0) := by
  refine ⟨arrives T h (by simp) (by simp [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a | a | a)
  · exact no_event h (by not_then) a
  · exact (event_no h _ _).mp a.1
  · exact no_event h (by not_then) a
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_vtbi_delivered (ho : birth o = moment 20 12) :
    PCA.X_vtbi_delivered (env T h) o (moment 80 0) := by
  rw [PCA.X_vtbi_delivered, pb_lasts T h (by rw [moment_seconds T] <;> norm_num)]
  refine ⟨timedOut T h (s0 := 20) (by simp) (by simp) (by norm_num) (by simp [story])
    (by norm_num [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a)
  · exact not_timedOut h (by not_then) (pb_lasts T h (u := u) (by linarith) ▸ a)
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_square_request (ho : birth o = moment 80 11) :
    PCA.X_square_request (env T h) o (moment 1000 0) := by
  refine ⟨arrives T h (by simp) (by simp [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a | a | a)
  · exact no_event h (by not_then) a
  · exact (event_no h _ _).mp a.1
  · exact no_event h (by not_then) a
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_pb_square (ho : birth o = moment 1000 19) :
    PCA.X_pb_square (env T h) o (moment 1010 0) := by
  refine ⟨arrives T h (by simp) (by simp [story]), fun u hu => ?_⟩
  have hb : seconds (birth o) = 1000 := by rw [ho, moment_seconds T (by simp) (by simp)]
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a | a)
  · rw [remains_900 T h hu.1 hu.2, ElapsedSince, hb] at a; linarith
  · exact no_event h (by not_then) a
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_pb_square_delivered (ho : birth o = moment 1010 14) :
    PCA.X_pb_square_delivered (env T h) o (moment 1070 0) := by
  rw [PCA.X_pb_square_delivered, pb_lasts T h (by rw [moment_seconds T] <;> norm_num)]
  refine ⟨timedOut T h (s0 := 1010) (by simp) (by simp) (by norm_num) (by simp [story])
    (by norm_num [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a)
  · exact not_timedOut h (by not_then) (pb_lasts T h (u := u) (by linarith) ▸ a)
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

theorem X_square_delivered (ho : birth o = moment 1070 13) :
    PCA.X_square_delivered (env T h) o (moment 1960 0) := by
  have hb : seconds (birth o) = 1070 := by rw [ho, moment_seconds T (by simp) (by simp)]
  rw [PCA.X_square_delivered, remains_890 T h ((moment_le T (by simp) (by simp) (by simp)
    (by simp)).mpr (.inl (by norm_num)))]
  refine ⟨by rw [ElapsedSince, hb, moment_seconds T (by simp) (by simp)]; norm_num, fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a | a | a)
  · rw [remains_890 T h hu.1, ElapsedSince, hb] at a; linarith
  · exact no_event h (by not_then) a
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1
  · exact (event_no h no _).mp a.1

/-! ## The run -/

/-- The states it passes through. -/
def states : ℕ → PCA.State
  | 0 => .powerOn | 1 => .WaitForRx | 2 => .CheckPBR | 3 => .RxApproved | 4 => .Priming
  | 5 => .WaitForStart | 6 => .PumpBasalRate | 7 => .PumpPatientButtonVTBI | 8 => .PumpBasalRate
  | 9 => .CheckDuration | 10 => .PumpCCBRate | 11 => .ButtonDuringSquare | 12 => .PumpCCBRate
  | _ => .PumpBasalRate
/-- The transitions it takes. -/
def steps : ℕ → PCA.Trans
  | 0 => .go | 1 => .rxo | 2 => .pbrok | 3 => .rxpri | 4 => .prd_timeout | 5 => .sap
  | 6 => .patient_button | 7 => .vtbi_delivered | 8 => .square_request | 9 => .square_bolus
  | 10 => .pb_square | 11 => .pb_square_delivered | _ => .square_delivered
/-- When it takes them, in seconds. -/
def at_ : ℕ → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 6 | 5 => 10 | 6 => 20 | 7 => 80 | 8 => 1000
  | 9 => 1000 | 10 => 1010 | 11 => 1070 | _ => 1960
/-- The microstep each starts at. -/
def first : ℕ → ℕ
  | 1 => 9 | 2 => 13 | 3 => 20 | 9 => 4 | _ => 0
/-- The microstep each is done at. -/
def last : ℕ → ℕ
  | 0 => 8 | 1 => 12 | 2 => 19 | 3 => 31 | 5 => 11 | 6 => 11 | 8 => 3 | 9 => 18 | 10 => 13
  | 11 => 12 | _ => 10

theorem layout : Layout when_ 32 13 at_ first last where
  mem := fun i hi => by interval_cases i <;> simp [at_]
  le := fun i hi => by interval_cases i <;> simp [first, last]
  room := fun i hi => by interval_cases i <;> simp [last]
  follows := fun i hi => by
    have hi : i < 12 := by omega
    interval_cases i <;> norm_num [at_, first, last]

/-- At power on its last action is `PowerOn`. -/
theorem starts_off : PCA.M_powerOn (env T h) (birth ((perfs at_ first last) 0)) := by
  rw [perfs_birth T layout (by decide)]
  show PCA.M_powerOn (env T h) (moment 0 0)
  holds_at T story [PCA.M_powerOn]

include T in
theorem eff_end {i : ℕ} (hi : i < 13) {k : ℕ} (hk : k ≤ last i) :
    effectiveEnd (during (at_ i) k (at_ i) (last i)) = effectiveEnd (perfs at_ first last i) := by
  have hr := layout.room i hi
  rw [perfs_end T layout hi, during_end T (layout.mem i hi) (by omega) (layout.mem i hi) hr
    (.inr ⟨rfl, hk⟩)]

set_option maxHeartbeats 1600000 in
/-- **The run.** -/
noncomputable def run : Run (PCA.machine (env T h)) 13 where
  state := states
  stateOcc := stateOccs at_ first last
  step := steps
  perf := perfs at_ first last
  source_step := fun i hi => by interval_cases i <;> rfl
  target_step := fun i hi => by interval_cases i <;> rfl
  performs := fun i hi => by
    have he : ∀ {k}, k ≤ last i → _ := fun {k} => eff_end T hi (k := k)
    interval_cases i
    · refine ⟨during 0 1 0 8, ?_, he (by decide), does_go T h⟩
      intro _; holds_at T story [PCA.M_powerOn]
    · refine ⟨during 0 10 0 12, ?_, he (by decide), does_rxo T h⟩
      intro _; holds_at T story [PCA.«rxo.1/Q»]
    · refine ⟨during 0 14 0 19, ?_, he (by decide), does_pbrok T h⟩
      intro _; holds_at T story [PCA.«pbrok/P»]
    · refine ⟨during 0 21 0 31, ?_, he (by decide), does_rxpri T h⟩
      intro _; holds_at T story [PCA.«rxpri.1/Q»]
    · refine ⟨during 6 1 6 10, ?_, he (by decide), does_prd_timeout T h⟩
      intro _; holds_at T story [PCA.«prd_end_priming.2/W»]
    · refine ⟨during 10 1 10 11, ?_, he (by decide), does_sap T h⟩
      intro _; holds_at T story [PCA.«sap.1/Q»]
    · refine ⟨during 20 1 20 11, ?_, he (by decide), does_patient_button T h⟩
      intro _; holds_at T story [PCA.«patient_button.1/Q»]
    · refine ⟨during 80 1 80 10, ?_, he (by decide), does_vtbi_delivered T h⟩
      intro _; holds_at T story [PCA.«vtbi_delivered.1/W»]
    · refine ⟨during 1000 1 1000 3, ?_, he (by decide), does_square_request T h⟩
      intro _; holds_at T story [PCA.«square_request.1/Q»]
    · refine ⟨during 1000 5 1000 18, ?_, he (by decide), does_square_bolus T h⟩
      intro _; holds_at T story [PCA.«square_bolus/P»]
    · refine ⟨during 1010 1 1010 13, ?_, he (by decide), does_pb_square T h⟩
      intro _; holds_at T story [PCA.«pb_square.1/Q»]
    · refine ⟨during 1070 1 1070 12, ?_, he (by decide), does_pb_square_delivered T h⟩
      intro _; holds_at T story [PCA.«square_bolus.1/Q»]
    · refine ⟨during 1960 1 1960 10, ?_, he (by decide), does_square_delivered T h⟩
      intro _; holds_at T story [PCA.«vtbi_delivered.1/W»]
  taken := fun i hi => by
    rw [perfs_birth T layout hi]
    have hb : ∀ {j}, j + 1 = i → birth (stateOccs at_ first last i) = moment (at_ j) (last j + 1) :=
      fun {j} hj => by subst hj; exact stateOccs_birth T layout hi
    interval_cases i
    · trivial
    · show PCA.X_rxo (env T h) _ (moment 0 9)
      have ho := hb (j := 0) rfl
      rw [PCA.X_rxo, ho]
      simp only [at_, last, Nat.zero_add, Set.Ico_self]
      holds_at T story [conj_iff]
    · show PCA.X_pbrok (env T h) (moment 0 13)
      holds_at T story [PCA.X_pbrok]
    · show PCA.X_rxpri (env T h) _ (moment 0 20)
      have ho := hb (j := 2) rfl
      rw [PCA.X_rxpri, ho]
      simp only [at_, last, Nat.reduceAdd, Set.Ico_self]
      holds_at T story [conj_iff]
    · exact X_prd_timeout T h (hb (j := 3) rfl)
    · exact X_sap T h (hb (j := 4) rfl)
    · exact X_patient_button T h (hb (j := 5) rfl)
    · exact X_vtbi_delivered T h (hb (j := 6) rfl)
    · exact X_square_request T h (hb (j := 7) rfl)
    · show PCA.X_square_bolus (env T h) (moment 1000 4)
      holds_at T story [PCA.X_square_bolus]
    · exact X_pb_square T h (hb (j := 9) rfl)
    · exact X_pb_square_delivered T h (hb (j := 10) rfl)
    · exact X_square_delivered T h (hb (j := 11) rfl)
  persists := fun i hi _ => by
    rw [perfs_birth T layout hi]
    have hi : i < 12 := by omega
    interval_cases i
    · show PCA.M_WaitForRx (env T h) (moment 0 9)
      holds_at T story [PCA.M_WaitForRx]
    · show PCA.M_CheckPBR (env T h) (moment 0 13)
      holds_at T story [PCA.M_CheckPBR]
    · show PCA.M_RxApproved (env T h) (moment 0 20)
      holds_at T story [PCA.M_RxApproved]
    · show PCA.M_Priming (env T h) (moment 6 0)
      holds_at T story [PCA.M_Priming]
    · show PCA.M_WaitForStart (env T h) (moment 10 0)
      holds_at T story [PCA.M_WaitForStart]
    · show PCA.M_PumpBasalRate (env T h) (moment 20 0)
      holds_at T story [PCA.M_PumpBasalRate]
    · show PCA.M_PumpPatientButtonVTBI (env T h) (moment 80 0)
      holds_at T story [PCA.M_PumpPatientButtonVTBI]
    · show PCA.M_PumpBasalRate (env T h) (moment 1000 0)
      holds_at T story [PCA.M_PumpBasalRate]
    · show PCA.M_PumpBasalRate (env T h) (moment 1000 4)
      holds_at T story [PCA.M_PumpBasalRate]
    · show PCA.M_PumpCCBRate (env T h) (moment 1010 0)
      holds_at T story [PCA.M_PumpCCBRate]
    · show PCA.M_ButtonDuringSquare (env T h) (moment 1070 0)
      holds_at T story [PCA.M_ButtonDuringSquare]
    · show PCA.M_PumpCCBRate (env T h) (moment 1960 0)
      holds_at T story [PCA.M_PumpCCBRate]

/-! ## Power_Control's

Its timeout has no ports:  it is dispatched each time its period, 60 s, has elapsed since it was
last (`ElapsedSince`). -/

/-- When it is dispatched:  after `powerOn` at 0 s, at 60 s and 120 s. -/
def powerAt : ℕ → ℝ
  | 0 => 0 | 1 => 60 | _ => 120
/-- The microstep it is done at. -/
def powerLast : ℕ → ℕ
  | 0 => 0 | _ => 3

theorem powerLayout : Layout when_ 32 3 powerAt (fun _ => 0) powerLast where
  mem := fun i hi => by interval_cases i <;> simp [powerAt]
  le := fun _ _ => Nat.zero_le _
  room := fun i hi => by interval_cases i <;> simp [powerLast]
  follows := fun i hi => by
    have hi : i < 2 := by omega
    interval_cases i <;> norm_num [powerAt]

theorem period (u : Time) :
    realOf (Get (powerEnv h (story T)).Power_Control (powerEnv h (story T)).period_s u) = 60 := by
  simp [Get, interpValAt, powerEnv, powerControl, access_obj, look, real, const, const_apply,
    realOf_ofReal]

theorem X_bbc1 {o : Occurrence} {s s' : ℝ} {k : ℕ} (hs : s ∈ when_) (hk : k ≤ 32)
    (hs' : s' ∈ when_) (hd : s' - s = 60) (ho : birth o = moment s k) :
    PWC.X_bbc1 (powerEnv h (story T)) o (moment s' 0) := by
  have hb : seconds (birth o) = s := by rw [ho, moment_seconds T hs hk]
  refine ⟨?_, fun u hu a => ?_⟩
  · rw [period, ElapsedSince, hb, moment_seconds T hs' (Nat.zero_le _), hd]
  · rw [period, ElapsedSince, hb] at a
    rw [ho] at hu
    obtain ⟨-, h2⟩ := seconds_window T hs hk hs' hu
    linarith

/-! The pump is on mains, its battery's current 0, so every condition of the dispatch's effect holds
throughout, and its `if` (`bbc1.7.1`) takes its `else`. -/

theorem not_on_battery (t : Time) : ¬ PWC.«bbc1.7.1/B» (powerEnv h (story T)) t := by
  simp [PWC.«bbc1.7.1/B», powerEnv, GetIn, interpValAt, port, access_obj, look, real, const,
    const_apply, realOf_ofReal, Assert.DSLLt.lt]
  norm_num

theorem not_battery_branch (t : Time) : ¬ PWC.«bbc1.7.1.1/W» (powerEnv h (story T)) t := by
  simp [PWC.«bbc1.7.1.1/W», powerEnv, ghosts, Get, interpValAt, access_obj, look, real, const,
    const_apply, realOf_ofReal, Assert.DSLLt.lt, Assert.DSLEq.eq, Assert.DSLAnd.conj]

theorem battery_power_right (t : Time) : PWC.«bbc1.7.1/Q» (powerEnv h (story T)) t := by
  simp [PWC.«bbc1.7.1/Q», powerEnv, ghosts, Get, GetIn, interpValAt, port, access_obj, look, real,
    no, const, const_apply, realOf_ofReal, Assert.DSLLt.lt, Assert.DSLEq.eq, Assert.DSLAnd.conj,
    trueItem_ne_falseItem.symm]

theorem battery_time_right (t : Time) : PWC.«bbc1.9.1/Q» (powerEnv h (story T)) t := by
  simp [PWC.«bbc1.9.1/Q», powerEnv, ghosts, Get, GetIn, interpValAt, port, access_obj, look,
    no, const, const_apply, Assert.DSLEq.eq]

theorem mains_selected (t : Time) : PWC.«bbc1.7.1/IfPre» (powerEnv h (story T)) t :=
  .inr ⟨not_on_battery T h t, by
    simp [PWC.«bbc1.7.1.2/W», powerEnv, ghosts, Get, interpValAt, access_obj, look, real, const,
      const_apply, realOf_ofReal, Assert.DSLLt.lt, Assert.DSLEq.eq, Assert.DSLAnd.conj,
      trueItem_ne_falseItem.symm]⟩

theorem front (t : Time) : PWC.«bbc1/Front» (powerEnv h (story T)) t :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, mains_selected T h t, by
    simp [PWC.«bbc1.8/Q», powerEnv, powerControl, ghosts, Get, interpValAt, access_obj, look, no,
      const, const_apply, Assert.DSLEq.eq]⟩

/-- What one dispatch of Power_Control does, at `s` seconds, from microstep 1 to 3. -/
theorem power_effect {s : ℝ} (hs : s ∈ when_) :
    PWC.«sem:bbc1» (powerEnv h (story T)) (during s 1 s 3) := by
  have hb := during_birth T hs (i := 1) (j := 3) (by decide) hs (by decide) (.inr ⟨rfl, by decide⟩)
  have he := during_end T hs (i := 1) (j := 3) (by decide) hs (by decide) (.inr ⟨rfl, by decide⟩)
  have hb2 := during_birth T hs (i := 2) (j := 3) (by decide) hs (by decide) (.inr ⟨rfl, by decide⟩)
  have he2 := during_end T hs (i := 2) (j := 3) (by decide) hs (by decide) (.inr ⟨rfl, by decide⟩)
  have hQ := battery_power_right T h
  have hR := battery_time_right T h
  have hP := mains_selected T h
  have hn : next (birth (during s 1 s 3)) (birth (during s 2 s 3)) := by
    rw [hb, hb2]; exact moment_next T hs (by decide)
  have he' : effectiveEnd (during s 2 s 3) = effectiveEnd (during s 1 s 3) := he2.trans he.symm
  have hx : ∃ t, existsAt (during s 2 s 3) t :=
    ⟨moment s 2, (during_exists T hs (by decide) hs (by decide) _).mpr
      ⟨le_rfl, (moment_lt T hs (by decide) hs (by decide)).mpr (.inr ⟨rfl, by decide⟩)⟩⟩
  have hno : ∀ t, ¬ existsAt nothing t := fun t ht => ht rfl
  have hif : PWC.«sem:bbc1.7.1» (powerEnv h (story T)) (during s 1 s 3) :=
    ⟨nothing, during s 2 s 3, ⟨fun g => absurd g (not_on_battery T h _), fun _ => ⟨hx, hn, he', hno⟩⟩,
      fun w => absurd w (not_battery_branch T h _), fun _ => ((hP _).resolve_left fun g => not_on_battery T h _ g.1).2,
      fun _ => hQ _, fun _ => hQ _⟩
  have h7 : PWC.«sem:bbc1.7» (powerEnv h (story T)) (during s 1 s 3) :=
    ⟨during s 1 s 3, during s 1 s 3, fun _ => hP _, fun _ => hQ _, fun _ => trivial, hif,
      fun _ => hQ _⟩
  have h9 : PWC.«sem:bbc1.9» (powerEnv h (story T)) (during s 1 s 3) :=
    ⟨during s 1 s 3, during s 1 s 3, fun w => w, fun _ => hR _, fun _ => trivial, fun _ => hR _,
      fun _ => hR _⟩
  refine ⟨during s 1 s 3, during s 1 s 3, during s 1 s 3, during s 1 s 3, during s 1 s 3,
    during s 1 s 3, during s 1 s 3, during s 1 s 3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h7, h9⟩
  all_goals first | exact fun w => w | trivial

/-- Power_Control's run:  started, then two periods. -/
noncomputable def powerRun : Run (PWC.machine (powerEnv h (story T))) 3 where
  state := fun i => if i = 0 then .powerOn else .run
  stateOcc := stateOccs powerAt (fun _ => 0) powerLast
  step := fun i => if i = 0 then .bbc0 else .bbc1
  perf := perfs powerAt (fun _ => 0) powerLast
  source_step := fun i hi => by interval_cases i <;> rfl
  target_step := fun i hi => by interval_cases i <;> rfl
  performs := fun i hi => by
    have he : ∀ k ≤ powerLast i, effectiveEnd (during (powerAt i) k (powerAt i) (powerLast i)) =
        effectiveEnd (perfs powerAt (fun _ => 0) powerLast i) := fun k hk => by
      have hr := powerLayout.room i hi
      rw [perfs_end T powerLayout hi, during_end T (powerLayout.mem i hi) (by omega)
        (powerLayout.mem i hi) hr (.inr ⟨rfl, hk⟩)]
    interval_cases i
    · trivial
    · exact ⟨during 60 1 60 3, fun _ => front T h _, he 1 (by decide),
        power_effect T h (powerLayout.mem 1 (by decide))⟩
    · exact ⟨during 120 1 120 3, fun _ => front T h _, he 1 (by decide),
        power_effect T h (powerLayout.mem 2 (by decide))⟩
  taken := fun i hi => by
    rw [perfs_birth T powerLayout hi]
    interval_cases i
    · trivial
    · exact X_bbc1 T h (powerLayout.mem 0 (by decide)) (by decide)
        (powerLayout.mem 1 (by decide)) (by norm_num [powerAt])
        (stateOccs_birth T powerLayout (i := 0) (by decide))
    · exact X_bbc1 T h (powerLayout.mem 1 (by decide)) (by decide)
        (powerLayout.mem 2 (by decide)) (by norm_num [powerAt])
        (stateOccs_birth T powerLayout (i := 1) (by decide))
  persists := fun i hi _ => by
    have hi : i < 2 := by omega
    interval_cases i <;> trivial

/-! ## All of them -/

theorem rate_at {i : ℕ} (hi : i < 13) {ρ : ℝ}
    (hρ : (i, ρ) ∈ [(3, (600 : ℝ)), (4, 0), (5, 2), (6, 62), (7, 2), (9, 6), (10, 62), (11, 6),
      (12, 2)]) :
    realOf (GetIn (env T h).infusion_flow_rate (env T h).itm (env T h).value
      (effectiveEnd (perfs at_ first last i))) = mlph ρ := by
  have hr : ∀ t, GetIn (env T h).infusion_flow_rate (env T h).itm (env T h).value t =
      (story T).rate t := fun t => by
    simp [GetIn, interpValAt, rateControllerEnv, port, access_obj, look]
  rw [perfs_end T layout hi, hr]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hρ
  rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [mlph, at_, last, story, change_before, change_after, tick T, moment_lt T, real, const,
      const_apply, realOf_ofReal]

include T h in
/-- **The pump has runs that take each of its timeouts:**  for some port events and arrivals, there
is a `WholeSystem.Model` in which

- `Rate_Controller` has a run from `powerOn` at the start, in order and correct, that takes
  `prd_timeout` at 6 s, `vtbi_delivered` at 80 s, `pb_square_delivered` at 1070 s and
  `square_delivered` at 1960 s, commanding the rate of each state it enters (`ρ` ml per hour, `mlph ρ` m³/s);
- `Power_Control` has one, in order and correct, that is dispatched at 60 s and at 120 s. -/
theorem takes_timeouts :
    ∃ (_ : PortEventFn) (_ : ArrivalFn) (M : WholeSystem.Model),
      (∃ r : Run (PCA.machine M.pca) 13,
        r.state 0 = PCA.State.powerOn ∧ birth (r.perf 0) = start ∧
        InOrder r ∧ PO.Correct (PCA.machine M.pca) r ∧
        (r.step 4 = PCA.Trans.prd_timeout ∧ seconds (birth (r.perf 4)) = 6) ∧
        (r.step 7 = PCA.Trans.vtbi_delivered ∧ seconds (birth (r.perf 7)) = 80) ∧
        (r.step 11 = PCA.Trans.pb_square_delivered ∧ seconds (birth (r.perf 11)) = 1070) ∧
        (r.step 12 = PCA.Trans.square_delivered ∧ seconds (birth (r.perf 12)) = 1960) ∧
        ∀ i < 13, ∀ ρ : ℝ, (i, ρ) ∈ [(3, (600 : ℝ)), (4, 0), (5, 2), (6, 62), (7, 2), (9, 6),
            (10, 62), (11, 6), (12, 2)] →
          realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value
            (effectiveEnd (r.perf i))) = mlph ρ) ∧
      ∃ r : Run (PWC.machine M.pwc) 3,
        r.state 0 = PWC.State.powerOn ∧ birth (r.perf 0) = start ∧
        InOrder r ∧ PO.Correct (PWC.machine M.pwc) r ∧
        (r.step 1 = PWC.Trans.bbc1 ∧ seconds (birth (r.perf 1)) = 60) ∧
        (r.step 2 = PWC.Trans.bbc1 ∧ seconds (birth (r.perf 2)) = 120) := by
  have hs : ∀ {i}, i < 13 → seconds (birth ((run T h).perf i)) = at_ i := fun {i} hi => by
    have := layout.le i hi; have := layout.room i hi
    exact (congrArg seconds (perfs_birth T layout hi)).trans
      (moment_seconds T (layout.mem i hi) (by omega))
  have hp : ∀ {i}, i < 3 → seconds (birth ((powerRun T h).perf i)) = powerAt i := fun {i} hi =>
    (congrArg seconds (perfs_birth T powerLayout hi)).trans
      (moment_seconds T (powerLayout.mem i hi) (Nat.zero_le _))
  refine ⟨events, arrivals, ModelExists.model h (story T),
    ⟨run T h, rfl, (perfs_birth T layout (by decide)).trans moment_start,
      inOrder_of_layout T layout _ rfl rfl,
      PCA.PCA_correct (env T h) (run T h) fun _ => ⟨rfl, starts_off T h⟩,
      ⟨rfl, hs (by decide)⟩, ⟨rfl, hs (by decide)⟩, ⟨rfl, hs (by decide)⟩, ⟨rfl, hs (by decide)⟩,
      fun i hi ρ hρ => rate_at T h hi hρ⟩,
    ⟨powerRun T h, rfl, (perfs_birth T powerLayout (by decide)).trans moment_start,
      inOrder_of_layout T powerLayout _ rfl rfl,
      PWC.PWC_correct (powerEnv h (story T)) (powerRun T h) fun _ => ⟨rfl, trivial⟩,
      ⟨rfl, hp (by decide)⟩, ⟨rfl, hp (by decide)⟩⟩⟩

end Timeouts
