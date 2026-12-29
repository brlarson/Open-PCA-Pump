import Timeline
open SFS PO
set_option linter.unusedSectionVars false

/-!
# PrimeTimeout:  the pump has a run that takes `prd_timeout`

`prd_timeout` ends priming when 6 seconds pass after `begin_priming` without an `end_priming`.
While `finitePartition` was an axiom no positive time passed, so no run could take it, and all
proved of it was vacuous.  Here is a run that does (`takes_prd_timeout`):

| at | Rate_Controller |
|---|---|
| 0 s | `powerOn --go--> WaitForRx --rxo--> CheckPBR --pbrok--> RxApproved --rxpri--> Priming` |
| 0 to 6 s | waits in `Priming` |
| 6 s | `Priming --prd_timeout--> WaitForStart` |

It is a run of the `Rate_Controller` of a whole `WholeSystem.Model`, `ModelExists.model` with this
`story`, and nothing in it is degenerate (`Timeline.InOrder`):  each state is entered at the tick after the
transition into it is done, and is left at the instant the next transition starts;  each
transition takes only microsteps.  So do its effect and each of the effect's actions, one
or two microsteps each, in succession:  `la`, the durations and the infusion rate get their values
when the assignments to them are done.

## What it assumes

- `Function.Surjective featureAccess`, as `ModelExists.model_exists` does.
- `Ticks {0, 0.005, 1, 6, 6.005, 7} 24`:  recorded time goes past 7 seconds, and the ticks, the
  finitely many instants at which an occurrence may change, include the first microsteps at 0 s and
  at 6 s, at which this run's do, and when each new rate is first sampled:  1 s after, by
  Max_Drug_Per_Hour_Watcher, and 5 ms after, by Flow_Rate_Checker.  `now` and the ticks are opaque,
  so this cannot be proved of them, but it can be of some ticks whenever enough time is recorded
  (`Timeline.ticks_possible`):  the hypothesis is satisfiable.

That some such hypothesis is needed is `needs_six_seconds`:  if any run of `Rate_Controller`
takes `prd_timeout`, at least 6 seconds are recorded.

`Timeouts.lean` has runs that take the pump's other timeouts, which need more time.
-/

namespace PrimeTimeout
open ModelExists Timeline

/-- The seconds at which something happens. -/
noncomputable abbrev when_ : Finset ℝ := {0, 0.005, 1, 6, 6.005, 7}

variable (T : Ticks when_ 24)

/-- What happens, and when:  nothing has a value until it is assigned, but the last action and the
rate, those of a stopped pump. -/
noncomputable def story : Story where
  infusingAt := {0}
  primingAt := {0}
  requestAt := never
  bolusAt := never
  alarmAt := never
  infusing := there
  priming := there
  request := nothing
  bolus := nothing
  button := no
  overheated := no
  pbDuration := change (moment 0 8) nothing (real 60)
  squareRemaining := nothing
  tla := nothing
  lastAction := change (moment 0 16) (.const (enumItem "LastAction" "StopButton")) (change (moment 6 3)
    (.const (enumItem "LastAction" "StartPriming")) (.const (enumItem "LastAction" "EndPriming")))
  rate := change (moment 0 18) (real 0) (change (moment 6 5) (real (mlph 600)) (real 0))
  request_ok := fun _ ht => ht.elim
  alarm_ok := fun _ ht => ht.elim
  rate_sampled := by
    refine sampled_change T 0 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal 0)) ?_
    refine sampled_change T 6 (by norm_num) (by simp) (by norm_num) (by simp) (by simp)
      (discrete_const (ofReal (mlph 600))) ?_
    exact discrete_const (ofReal 0)
  action_sampled := by
    refine sampled_change_period T (by norm_num) 0 (by norm_num) (by simp)
      (by norm_num) (by simp) (by simp) (discrete_const _) ?_
    refine sampled_change_period T (by norm_num) 1200 (by norm_num) (by simp)
      (by norm_num) (by simp) (by simp) (discrete_const _) ?_
    exact discrete_const _
  rate_ok := fun t ht => by
    iterate 2
      refine rate_change T (by simp) (by simp) (by simp) (by simp) (by simp) ht
        (by simp [rateFor, action_iff, real, const, const_apply, realOf_ofReal]) ?_
    simp [rateFor, action_iff, real, const, const_apply, realOf_ofReal]

variable (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

attribute [local instance] ModelExists.events ModelExists.arrivals

/-- Rate_Controller's features in it. -/
noncomputable abbrev env : PCA.Env := rateControllerEnv h (story T)

/-! ## The transitions -/

include T in
theorem does_rxo : PCA.«sem:rxo» (env T h) (during 0 2 0 4) := by
  refine ⟨during 0 3 0 3, ?_, ?_, ?_⟩ <;> intro _ <;> holds_at T story [PCA.«rxo.1/Q»]

include T in
theorem does_pbrok : PCA.«sem:pbrok» (env T h) (during 0 6 0 11) := by
  refine ⟨during 0 7 0 8, during 0 9 0 10, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«pbrok/P», PCA.M_RxApproved]

include T in
theorem does_rxpri : PCA.«sem:rxpri» (env T h) (during 0 13 0 23) := by
  refine ⟨during 0 14 0 14, during 0 15 0 16, during 0 17 0 18, during 0 19 0 19, during 0 20 0 21, during 0 22 0 22,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    holds_at T story [PCA.«rxpri.1/Q», PCA.«rxpri.2/Q», PCA.«rxpri.3/Q», PCA.«rxpri.4/Q», PCA.«rxpri.5/Q», PCA.M_Priming]

include T in
theorem does_prd_timeout : PCA.«sem:prd_timeout» (env T h) (during 6 1 6 10) := by
  refine ⟨during 6 2 6 3, during 6 4 6 5, during 6 6 6 6, during 6 7 6 8, during 6 9 6 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ <;> holds_at T story [PCA.«prd_end_priming.2/W», PCA.«prd_end_priming.2/Q»,
      PCA.«prd_end_priming.3/Q», PCA.«prd_end_priming.5/Q», PCA.M_WaitForStart]

include T in
theorem times_out {o : Occurrence} (ho : birth o = moment 0 24) :
    PCA.X_prd_timeout (env T h) o (moment 6 0) := by
  have h6 : (6.0 : ℝ) = 6 := by norm_num
  rw [PCA.X_prd_timeout, h6]
  refine ⟨timedOut T h (s0 := 0) (by simp) (by simp) (by norm_num) (by simp [story])
    (by simp +contextual [story]), fun u hu => ?_⟩
  rw [ho] at hu
  obtain ⟨h1, h2⟩ := seconds_window T (by simp) (by simp) (by simp) hu
  rintro (a | a | a | a | a)
  · exact (event_no h no _).mp a.1
  · refine not_timedOut h (fun hE => ?_) a
    have hE : seconds u - 6 = 0 := hE
    linarith
  · exact (event_no h _ _).mp a.1
  · exact (event_no h _ _).mp a.1
  · exact (event_no h _ _).mp a.1

/-! ## The run -/

/-- The states it passes through. -/
def states : ℕ → PCA.State
  | 0 => .powerOn | 1 => .WaitForRx | 2 => .CheckPBR | 3 => .RxApproved | 4 => .Priming
  | _ => .WaitForStart
/-- The transitions it takes. -/
def steps : ℕ → PCA.Trans
  | 0 => .go | 1 => .rxo | 2 => .pbrok | 3 => .rxpri | _ => .prd_timeout
/-- When it takes them, in seconds. -/
def at_ : ℕ → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 6
/-- The microstep each starts at. -/
def first : ℕ → ℕ
  | 1 => 1 | 2 => 5 | 3 => 12 | _ => 0
/-- The microstep each is done at. -/
def last : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 11 | 3 => 23 | _ => 10

theorem layout : Layout when_ 24 5 at_ first last where
  mem := fun i hi => by interval_cases i <;> simp [at_]
  le := fun i hi => by interval_cases i <;> simp [first, last]
  room := fun i hi => by interval_cases i <;> simp [last]
  follows := fun i hi => by
    have hi : i < 4 := by omega
    interval_cases i <;> norm_num [at_, first, last]

include T in
theorem eff_end {i : ℕ} (hi : i < 5) {k : ℕ} (hk : k ≤ last i) :
    effectiveEnd (during (at_ i) k (at_ i) (last i)) = effectiveEnd (perfs at_ first last i) := by
  have hr := layout.room i hi
  rw [perfs_end T layout hi, during_end T (layout.mem i hi) (by omega) (layout.mem i hi) hr
    (.inr ⟨rfl, hk⟩)]

/-- **The run.** -/
noncomputable def run : Run (PCA.machine (env T h)) 5 where
  state := states
  stateOcc := stateOccs at_ first last
  step := steps
  perf := perfs at_ first last
  source_step := fun i hi => by interval_cases i <;> rfl
  target_step := fun i hi => by interval_cases i <;> rfl
  performs := fun i hi => by
    have he : ∀ {k}, k ≤ last i → _ := fun {k} => eff_end T hi (k := k)
    interval_cases i
    · trivial
    · refine ⟨during 0 2 0 4, ?_, he (by decide), does_rxo T h⟩
      intro _; holds_at T story [PCA.«rxo.1/Q»]
    · refine ⟨during 0 6 0 11, ?_, he (by decide), does_pbrok T h⟩
      intro _; holds_at T story [PCA.«pbrok/P»]
    · refine ⟨during 0 13 0 23, ?_, he (by decide), does_rxpri T h⟩
      intro _; holds_at T story [PCA.«rxpri.1/Q»]
    · refine ⟨during 6 1 6 10, ?_, he (by decide), does_prd_timeout T h⟩
      intro _; holds_at T story [PCA.«prd_end_priming.2/W»]
  taken := fun i hi => by
    rw [perfs_birth T layout hi]
    have hb : ∀ {j}, j + 1 = i → birth (stateOccs at_ first last i) = moment (at_ j) (last j + 1) :=
      fun {j} hj => by subst hj; exact stateOccs_birth T layout hi
    interval_cases i
    · trivial
    · show PCA.X_rxo (env T h) _ (moment 0 1)
      have ho := hb (j := 0) rfl
      rw [PCA.X_rxo, ho]
      simp only [at_, last, Nat.zero_add, Set.Ico_self]
      holds_at T story [conj_iff]
    · show PCA.X_pbrok (env T h) (moment 0 5)
      holds_at T story [PCA.X_pbrok]
    · show PCA.X_rxpri (env T h) _ (moment 0 12)
      have ho := hb (j := 2) rfl
      rw [PCA.X_rxpri, ho]
      simp only [at_, last, Nat.reduceAdd, Set.Ico_self]
      holds_at T story [conj_iff]
    · exact times_out T h (hb (j := 3) rfl)
  persists := fun i hi _ => by
    rw [perfs_birth T layout hi]
    have hi : i < 4 := by omega
    interval_cases i
    · trivial
    · show PCA.M_CheckPBR (env T h) (moment 0 5)
      holds_at T story [PCA.M_CheckPBR]
    · show PCA.M_RxApproved (env T h) (moment 0 12)
      holds_at T story [PCA.M_RxApproved]
    · show PCA.M_Priming (env T h) (moment 6 0)
      holds_at T story [PCA.M_Priming]

include T h in
/-- **The pump has a run that takes `prd_timeout`:**  for some port events and arrivals, there is a
`WholeSystem.Model` whose `Rate_Controller` has a run, from `powerOn` at the start, in order and
correct, whose fifth transition is `prd_timeout`, taken at 6 seconds.  It commands the priming
rate, 600 ml per hour, when `Priming` is entered and until the timeout, and 0 when `prd_timeout` is done. -/
theorem takes_prd_timeout :
    ∃ (_ : PortEventFn) (_ : ArrivalFn) (M : WholeSystem.Model) (r : Run (PCA.machine M.pca) 5),
      r.state 0 = PCA.State.powerOn ∧ birth (r.perf 0) = start ∧
      r.state 4 = PCA.State.Priming ∧ seconds (birth (r.stateOcc 4)) = 0 ∧
      r.step 4 = PCA.Trans.prd_timeout ∧ seconds (birth (r.perf 4)) = 6 ∧
      r.state 5 = PCA.State.WaitForStart ∧
      InOrder r ∧ PO.Correct (PCA.machine M.pca) r ∧
      (∀ t ∈ Set.Icc (birth (r.stateOcc 4)) (birth (r.perf 4)),
        realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value t) = mlph 600) ∧
      realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (effectiveEnd (r.perf 4))) = 0 := by
  have b0 : birth ((run T h).perf 0) = start :=
    (perfs_birth T layout (by decide)).trans moment_start
  have b4 : birth ((run T h).perf 4) = moment 6 0 := perfs_birth T layout (by decide)
  have e4 : effectiveEnd ((run T h).perf 4) = moment 6 10 := perfs_end T layout (by decide)
  have s4 : birth ((run T h).stateOcc 4) = moment 0 24 :=
    stateOccs_birth T layout (i := 3) (by decide)
  have hr : ∀ t, GetIn (env T h).infusion_flow_rate (env T h).itm (env T h).value t = (story T).rate t :=
    fun t => by simp [GetIn, interpValAt, rateControllerEnv, port, access_obj, look]
  refine ⟨events, arrivals, ModelExists.model h (story T), run T h, rfl, b0, rfl, ?_, rfl, ?_, rfl,
    inOrder_of_layout T layout _ rfl rfl,
    PCA.PCA_correct (env T h) (run T h) fun _ => ⟨rfl, trivial⟩, fun t ht => ?_, ?_⟩
  · rw [s4, moment_seconds T (by simp) (by simp)]
  · rw [b4, moment_seconds T (by simp) (by simp)]
  · rw [s4, b4] at ht
    have h1 : ¬ t < moment 0 18 := not_lt.mpr
      (((moment_le T (by simp) (by simp) (by simp) (by simp)).mpr (.inr ⟨rfl, by simp⟩)).trans ht.1)
    have h2 : t < moment 6 5 := lt_of_le_of_lt ht.2
      ((moment_lt T (by simp) (by simp) (by simp) (by simp)).mpr (.inr ⟨rfl, by simp⟩))
    refine (congrArg realOf (hr t)).trans ?_
    rw [story, change_after (tick T (by simp) (by simp)) h1, change_before h2]
    exact realOf_ofReal (mlph 600)
  · rw [e4]
    refine (congrArg realOf (hr _)).trans ?_
    norm_num [story, change_after, tick T, moment_lt T, real, const, const_apply, realOf_ofReal]

/-- **It takes 6 seconds:**  whatever the features and events, if a run of `Rate_Controller` takes
`prd_timeout`, it is at 6 seconds or later, so at least 6 seconds are recorded. -/
theorem needs_six_seconds [PortEventFn] [ArrivalFn] {e : PCA.Env} {n : ℕ}
    (r : Run (PCA.machine e) n) {i : ℕ} (hi : i < n) (hs : r.step i = PCA.Trans.prd_timeout) :
    6 ≤ seconds (birth (r.perf i)) ∧ (6 : ℝ) ≤ now := by
  have ht := r.taken i hi
  rw [hs] at ht
  obtain ⟨⟨⟨q, -, u, hu, -⟩, -⟩, -⟩ := ht
  have h0 := seconds_nonneg u
  have h1 := seconds_le_now (birth (r.perf i))
  norm_num at hu
  constructor <;> linarith

end PrimeTimeout
