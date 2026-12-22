import ModelExists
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
`story`, and nothing in it is degenerate (`InOrder`):  each state is entered at the tick after the
transition into it is done, and is left at the instant the next transition starts;  each
transition takes only microsteps.  So do its effect and each of the effect's actions, one
microstep each, in succession:  `la`, the durations and the infusion rate get their values at the
instants of the assignments to them.

## What it assumes

- `Function.Surjective featureAccess`, as `ModelExists.model_exists` does.
- `Ticks`:  recorded time goes past 6 seconds, and the ticks, the finitely many instants at which
  an occurrence may change, include the first microsteps at 0 s and at 6 s, at which this run's
  do.  `now` and the ticks are opaque, so this cannot be proved of them, but it can be of some
  ticks whenever enough time is recorded (`ticks_possible`):  the hypothesis is satisfiable.

That some such hypothesis is needed is `needs_six_seconds`:  if any run of `Rate_Controller`
takes `prd_timeout`, at least 6 seconds are recorded.
-/

namespace PrimeTimeout
open ModelExists

/-! ## Instants -/

open Classical in
/-- Microstep `k` at `s` seconds (`start`, if that is not in recorded time). -/
noncomputable def moment (s : ℝ) (k : ℕ) : Time :=
  if h : toLex (s, k) ∈ TIME then ⟨toLex (s, k), h⟩ else start

/-- The hypothesis on recorded time:  it lasts past microstep 6 at 6 seconds, and an occurrence
may change at microsteps 0 to 17 at 0 seconds and 0 to 6 at 6 seconds. -/
structure Ticks [TickModel] : Prop where
  lasts : toLex ((6 : ℝ), 6) ≤ nowI
  zero : ∀ k ≤ 17, ∃ i, ticks i = moment 0 k
  six : ∀ k ≤ 6, ∃ i, ticks i = moment 6 k

/-- There are ticks at any finitely many instants. -/
theorem ticks_through (S : Finset Time) :
    ∃ T : TickModel, ∀ t ∈ S, ∃ i, T.ticks i = t := by
  classical
  let last : Time := ⟨nowI, dl_nowt⟩
  let S' : Finset Time := insert start (insert last S)
  have h0 : start ∈ S' := Finset.mem_insert_self _ _
  have hn : last ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : S'.card = (S'.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, h0⟩)).symm
  let f := S'.orderEmbOfFin hcard
  have hf : ∀ t ∈ S', ∃ i, f i = t := fun t ht => by
    have : t ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact ht
    exact this
  refine ⟨{ tickCount := S'.card - 1, ticks := f, ticks_zero := ?_, ticks_last := ?_
            ticks_mono := fun i j hij => f.strictMono hij }, fun t ht =>
    hf t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))⟩
  · obtain ⟨i, hi⟩ := hf _ h0
    exact le_antisymm ((f.monotone (Fin.zero_le i)).trans hi.le) (f 0).2.1
  · obtain ⟨i, hi⟩ := hf _ hn
    exact le_antisymm (f _).2.2 (hi.ge.trans (f.monotone (Fin.le_last i)))

/-- **`Ticks` is satisfiable** whenever enough time is recorded. -/
theorem ticks_possible (h : toLex ((6 : ℝ), 6) ≤ nowI) : ∃ T : TickModel, @Ticks T := by
  classical
  obtain ⟨T, hT⟩ := ticks_through
    ((Finset.range 18).image (moment 0) ∪ (Finset.range 7).image (moment 6))
  refine ⟨T, h, fun k hk => hT _ ?_, fun k hk => hT _ ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

variable (T : Ticks)

include T in
theorem tick_zero (k : ℕ) (hk : k ≤ 17) : isTick (moment 0 k) := T.zero k hk
include T in
theorem tick_six (k : ℕ) (hk : k ≤ 6) : isTick (moment 6 k) := T.six k hk

include T in
theorem val_zero (k : ℕ) : (moment 0 k).val = toLex ((0 : ℝ), k) := by
  have : toLex ((0 : ℝ), k) ∈ TIME :=
    ⟨toLex_le_toLex.mpr (Or.inr ⟨rfl, Nat.zero_le _⟩),
      (toLex_le_toLex.mpr (Or.inl (by norm_num))).trans T.lasts⟩
  rw [moment, dite_eq_left this]
include T in
theorem val_six {k : ℕ} (hk : k ≤ 6) : (moment 6 k).val = toLex ((6 : ℝ), k) := by
  have : toLex ((6 : ℝ), k) ∈ TIME :=
    ⟨toLex_le_toLex.mpr (Or.inl (by norm_num)),
      (toLex_le_toLex.mpr (Or.inr ⟨rfl, hk⟩)).trans T.lasts⟩
  rw [moment, dite_eq_left this]

include T in
theorem seconds_zero (k : ℕ) : seconds (moment 0 k) = 0 := by rw [seconds, val_zero T]; rfl
include T in
theorem seconds_six {k : ℕ} (hk : k ≤ 6) : seconds (moment 6 k) = 6 := by
  rw [seconds, val_six T hk]; rfl

include T in
theorem zero_lt_zero {j k : ℕ} : moment 0 j < moment 0 k ↔ j < k := by
  rw [← Subtype.coe_lt_coe, val_zero T, val_zero T, Prod.Lex.lt_iff]; simp
include T in
theorem six_lt_six {j k : ℕ} (hj : j ≤ 6) (hk : k ≤ 6) : moment 6 j < moment 6 k ↔ j < k := by
  rw [← Subtype.coe_lt_coe, val_six T hj, val_six T hk, Prod.Lex.lt_iff]; simp
include T in
theorem zero_lt_six {j k : ℕ} (hk : k ≤ 6) : moment 0 j < moment 6 k := by
  rw [← Subtype.coe_lt_coe, val_zero T, val_six T hk, Prod.Lex.lt_iff]; simp
include T in
theorem not_six_lt_zero {j k : ℕ} (hj : j ≤ 6) : ¬ moment 6 j < moment 0 k :=
  (zero_lt_six T hj).asymm

/-- Nothing comes between a microstep and the next. -/
theorem le_of_lt_succ {u : Time} {s : ℝ} {k : ℕ} (h : u.val < toLex (s, k + 1)) :
    u.val ≤ toLex (s, k) := by
  rw [Prod.Lex.lt_iff] at h
  rw [Prod.Lex.le_iff]
  exact h.imp id fun h => ⟨h.1, Nat.lt_succ_iff.mp h.2⟩

include T in
theorem zero_succ {u : Time} {k : ℕ} (h : u < moment 0 (k + 1)) : u ≤ moment 0 k := by
  rw [← Subtype.coe_le_coe, val_zero T]
  exact le_of_lt_succ (val_zero T _ ▸ h)
include T in
theorem six_succ {u : Time} {k : ℕ} (hk : k + 1 ≤ 6) (h : u < moment 6 (k + 1)) :
    u ≤ moment 6 k := by
  rw [← Subtype.coe_le_coe, val_six T (by omega)]
  exact le_of_lt_succ (val_six T hk ▸ h)

/-! ## Occurrences that change -/

open Classical in
/-- `A` until the tick `τ`, `B` from then on. -/
noncomputable def change (τ : Time) (hτ : isTick τ) (A B : Occurrence) : Occurrence where
  valueAt := fun t => if t < τ then A t else B t
  discrete := fun t1 t2 hle hno => by
    have hiff : t1 < τ ↔ t2 < τ := by
      refine ⟨fun h1 => ?_, fun h2 => lt_of_le_of_lt hle h2⟩
      by_contra h2
      obtain ⟨i, hi⟩ := hτ
      exact hno ⟨i, hi ▸ ⟨h1, not_lt.mp h2⟩⟩
    simp only [hiff, A.discrete t1 t2 hle hno, B.discrete t1 t2 hle hno]

theorem change_apply (τ : Time) (hτ : isTick τ) (A B : Occurrence) (t : Time) [Decidable (t < τ)] :
    (change τ hτ A B) t = if t < τ then A t else B t := by
  unfold change
  simp only
  split <;> rfl

theorem change_before {τ : Time} {hτ : isTick τ} {A B : Occurrence} {t : Time} (h : t < τ) :
    (change τ hτ A B) t = A t := by classical rw [change_apply, ite_eq_left h]
theorem change_after {τ : Time} {hτ : isTick τ} {A B : Occurrence} {t : Time} (h : ¬ t < τ) :
    (change τ hτ A B) t = B t := by classical rw [change_apply, ite_eq_right h]

/-- Something, whatever it is. -/
noncomputable def there : Occurrence := const Set.univ

theorem there_nonempty (t : Time) : (there t).Nonempty := by
  obtain ⟨g, -⟩ := (item_reals : ∃ f : ℝ → Item, Function.Injective f)
  exact ⟨g 0, trivial⟩

/-- What exists from the tick `a` until just before the tick `c`:  a state, a transition, an
action. -/
noncomputable def lasting (a c : Time) (ha : isTick a) (hc : isTick c) : Occurrence :=
  change a ha (const ∅) (change c hc there (const ∅))

theorem lasting_exists {a c : Time} (ha : isTick a) (hc : isTick c) (t : Time) :
    existsAt (lasting a c ha hc) t ↔ a ≤ t ∧ t < c := by
  classical
  have hy : there t ≠ ∅ := (there_nonempty t).ne_empty
  rw [existsAt, interpValAt, lasting, change_apply, change_apply]
  by_cases h1 : t < a
  · simp [h1, const, const_apply]
  · by_cases h2 : t < c
    · simp [h1, h2, hy, not_lt.mp h1]
    · simp [h1, h2, const, const_apply]

theorem lasting_birth {a c : Time} (ha : isTick a) (hc : isTick c) (h : a < c) :
    birth (lasting a c ha hc) = a := by
  have hex := (lasting_exists ha hc a).mpr ⟨le_rfl, h⟩
  exact (birthIff ⟨a, hex⟩).mpr ⟨hex, fun t1 ht1 h1 =>
    absurd ((lasting_exists ha hc t1).mp h1).1 (not_le.mpr ht1.2)⟩

theorem lasting_death {a b c : Time} (ha : isTick a) (hc : isTick c) (hab : a ≤ b) (hbc : b < c)
    (hno : ∀ u : Time, u < c → u ≤ b) : death (lasting a c ha hc) = some b :=
  deathIff.mpr ⟨(lasting_exists ha hc b).mpr ⟨hab, hbc⟩, fun t1 ht1 h1 =>
    absurd (hno t1 ((lasting_exists ha hc t1).mp h1).2) (not_le.mpr ht1.1)⟩

/-- What lasts from microstep `i` to microstep `j` at 0 seconds. -/
noncomputable def atZero (i j : ℕ) (hi : i ≤ 17 := by decide) (hj : j + 1 ≤ 17 := by decide) :
    Occurrence := lasting (moment 0 i) (moment 0 (j + 1)) (tick_zero T i hi) (tick_zero T _ hj)
/-- What lasts from microstep `i` to microstep `j` at 6 seconds. -/
noncomputable def atSix (i j : ℕ) (hi : i ≤ 6 := by decide) (hj : j + 1 ≤ 6 := by decide) :
    Occurrence := lasting (moment 6 i) (moment 6 (j + 1)) (tick_six T i hi) (tick_six T _ hj)
/-- What lasts from microstep 17 at 0 seconds to microstep 0 at 6 seconds:  `Priming`. -/
noncomputable def priming : Occurrence :=
  lasting (moment 0 17) (moment 6 1) (tick_zero T 17 le_rfl) (tick_six T 1 (by decide))

theorem atZero_birth (i j : ℕ) (hi hj) (h : i ≤ j) : birth (atZero T i j hi hj) = moment 0 i :=
  lasting_birth _ _ ((zero_lt_zero T).mpr (by omega))
theorem atZero_death (i j : ℕ) (hi hj) (h : i ≤ j) :
    death (atZero T i j hi hj) = some (moment 0 j) :=
  lasting_death _ _ (not_lt.mp fun hl => by rw [zero_lt_zero T] at hl; omega)
    ((zero_lt_zero T).mpr (by omega)) fun _ => zero_succ T
theorem atZero_end (i j : ℕ) (hi hj) (h : i ≤ j) :
    effectiveEnd (atZero T i j hi hj) = moment 0 j := by
  rw [effectiveEnd, atZero_death T i j hi hj h]; rfl
theorem atSix_birth (i j : ℕ) (hi hj) (h : i ≤ j) : birth (atSix T i j hi hj) = moment 6 i :=
  lasting_birth _ _ ((six_lt_six T hi hj).mpr (by omega))
theorem atSix_death (i j : ℕ) (hi hj) (h : i ≤ j) :
    death (atSix T i j hi hj) = some (moment 6 j) :=
  lasting_death _ _ (not_lt.mp fun hl => by rw [six_lt_six T (by omega) hi] at hl; omega)
    ((six_lt_six T (by omega) hj).mpr (by omega)) fun _ => six_succ T hj
theorem atSix_end (i j : ℕ) (hi hj) (h : i ≤ j) :
    effectiveEnd (atSix T i j hi hj) = moment 6 j := by
  rw [effectiveEnd, atSix_death T i j hi hj h]; rfl
theorem priming_birth : birth (priming T) = moment 0 17 :=
  lasting_birth _ _ (zero_lt_six T (by decide))
theorem priming_end : effectiveEnd (priming T) = moment 6 0 := by
  have hd : death (priming T) = some (moment 6 0) :=
    lasting_death _ _ (zero_lt_six T (by decide)).le
      ((six_lt_six T (by decide) (by decide)).mpr (by decide)) fun _ => six_succ T (by decide)
  rw [effectiveEnd, hd]; rfl

/-! ## The story -/

attribute [local instance] ModelExists.events ModelExists.arrivals

noncomputable def startPriming : Occurrence := const (enumItem "LastAction" "StartPriming")
noncomputable def endPriming : Occurrence := const (enumItem "LastAction" "EndPriming")

/-- What changes, and when:  nothing has a value until it is assigned.  The clinician's
`begin_infusion` and `begin_priming`, at 0 seconds, wait in their buffers. -/
noncomputable def story : Story where
  pbDuration := change (moment 0 7) (tick_zero T 7 (by decide)) (const ∅) (real 60)
  squareDuration := change (moment 0 8) (tick_zero T 8 (by decide)) (const ∅) (real 120)
  lastAction := change (moment 0 13) (tick_zero T 13 (by decide)) (const ∅)
    (change (moment 6 2) (tick_six T 2 (by decide)) startPriming endPriming)
  rate := change (moment 0 14) (tick_zero T 14 (by decide)) (const ∅)
    (change (moment 6 3) (tick_six T 3 (by decide)) (real 600) (real 0))
  infusing := there
  priming := there

variable (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

/-- Rate_Controller's features in it. -/
noncomputable abbrev env : PCA.Env := rateControllerEnv h (story T)


theorem enum_iff (a b : String) :
    enumItem "LastAction" a = enumItem "LastAction" b ↔ a = b :=
  ⟨fun e => (enumItem_injective _ _ _ _ e).2, fun e => e ▸ rfl⟩

theorem lt_natCast (a : ℕ) (b : ℝ) : Assert.DSLLt.lt a b = ((a : ℝ) < b) := rfl

/-- Something waits in the buffer. -/
theorem waiting (t : Time) : ∃ v : Item, Assert.DSLMem.mem v (there t) := there_nonempty t

/-- A condition holds at an instant of the story:  its connectives, its events, its features'
values then. -/
macro "story_holds" T:ident : tactic => `(tactic|
  (simp only [conj_iff, disj_iff, eq_iff, neg_iff, lt_iff, lt_natCast, event_yes, event_no,
     event_dispatch, rateControllerEnv]
   simp [Get, GetIn, interpValAt, access_obj, look, port, dispatchPort, ghosts, properties,
     rateController, story, startPriming, endPriming, change_before, change_after, zero_lt_zero $T, zero_lt_six $T,
     six_lt_six $T, not_six_lt_zero $T, seconds_zero $T, seconds_six $T, enum_iff, waiting,
     atZero_birth, atZero_end, atSix_birth, atSix_end, yes, no, real, int, const, const_apply, basal, pbr, sbr, vtb, realOf_ofReal]))

/-! ## The transitions -/

theorem does_rxo : PCA.«sem:rxo» (env T h) (atZero T 2 4) := by
  refine ⟨atZero T 3 3, ?_, ?_, ?_⟩ <;> intro _ <;>
    simp only [atZero_birth, atZero_end, le_refl, Nat.reduceLeDiff, PCA.«rxo.1/Q»] <;> story_holds T

theorem does_pbrok : PCA.«sem:pbrok» (env T h) (atZero T 6 9) := by
  refine ⟨atZero T 7 7, atZero T 8 8, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    simp only [atZero_birth, atZero_end, le_refl, Nat.reduceLeDiff, PCA.«pbrok/P»,
      PCA.«pbrok.1/Q», PCA.«pbrok.2/Q»] <;> story_holds T <;> norm_num

theorem does_rxpri : PCA.«sem:rxpri» (env T h) (atZero T 11 16) := by
  refine ⟨atZero T 12 12, atZero T 13 13, atZero T 14 14, atZero T 15 15,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    simp only [atZero_birth, atZero_end, le_refl, Nat.reduceLeDiff, PCA.«rxpri.1/Q»,
      PCA.«rxpri.2/Q», PCA.«rxpri.3/Q», PCA.M_Priming] <;> story_holds T <;> norm_num

theorem does_prd_timeout : PCA.«sem:prd_timeout» (env T h) (atSix T 1 5) := by
  refine ⟨atSix T 2 2, atSix T 3 3, atSix T 4 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;>
    simp only [atSix_birth, atSix_end, le_refl, Nat.reduceLeDiff, PCA.«prd_end_priming.2/W»,
      PCA.«prd_end_priming.2/Q», PCA.«prd_end_priming.3/Q», PCA.M_WaitForStart] <;>
    story_holds T <;> norm_num

/-- Priming times out at 6 seconds:  `begin_priming`'s event was at 0 seconds, and there has been
none since. -/
theorem times_out : TimedOut {(env T h).begin_priming} 6 (moment 6 0) := by
  have h6 : seconds (moment 6 0) = 6 := seconds_six T (by decide)
  refine ⟨⟨_, rfl, start, by rw [seconds_start, h6, sub_self],
    (event_dispatch h there start).mpr seconds_start⟩, ?_⟩
  rintro q - u hu - ⟨-, rfl⟩
  rw [seconds_start, h6, sub_self] at hu
  exact lt_irrefl _ hu

/-- It does not before. -/
theorem no_earlier {u : Time} (hu : u < moment 6 0) :
    ¬ TimedOut {(env T h).begin_priming} 6 u := by
  rintro ⟨⟨q, -, v, hv, hq⟩, -⟩
  have h0 : seconds v = 0 := hq.2
  have hs : seconds u = 6 := by linarith
  have h1 : toLex (seconds u, microstep u) < toLex ((6 : ℝ), 0) := by
    have := Subtype.coe_lt_coe.mpr hu
    rwa [val_six T (by decide)] at this
  rw [hs, Prod.Lex.lt_iff] at h1
  simp at h1

/-! ## The run -/

/-- The states it passes through. -/
def states : ℕ → PCA.State
  | 0 => .powerOn | 1 => .WaitForRx | 2 => .CheckPBR | 3 => .RxApproved | 4 => .Priming
  | _ => .WaitForStart
/-- The transitions it takes. -/
def steps : ℕ → PCA.Trans
  | 0 => .go | 1 => .rxo | 2 => .pbrok | 3 => .rxpri | _ => .prd_timeout
noncomputable def stateOccs : ℕ → Occurrence
  | 0 => atZero T 0 0 | 1 => atZero T 1 1 | 2 => atZero T 5 5 | 3 => atZero T 10 10
  | _ => priming T
noncomputable def perfs : ℕ → Occurrence
  | 0 => atZero T 0 0 | 1 => atZero T 1 4 | 2 => atZero T 5 9 | 3 => atZero T 10 16
  | _ => atSix T 0 5

/-- **The run.** -/
noncomputable def run : Run (PCA.machine (env T h)) 5 where
  state := states
  stateOcc := stateOccs T
  step := steps
  perf := perfs T
  source_step := fun i hi => by interval_cases i <;> rfl
  target_step := fun i hi => by interval_cases i <;> rfl
  performs := fun i hi => by
    interval_cases i
    · trivial
    · refine ⟨atZero T 2 4, ?_, ?_, does_rxo T h⟩
      · intro _
        simp only [atZero_birth, Nat.reduceLeDiff, PCA.«rxo.1/Q»]
        story_holds T
      · simp only [perfs, atZero_end, Nat.reduceLeDiff]
    · refine ⟨atZero T 6 9, ?_, ?_, does_pbrok T h⟩
      · intro _
        simp only [atZero_birth, Nat.reduceLeDiff, PCA.«pbrok/P»]
        story_holds T
        norm_num
      · simp only [perfs, atZero_end, Nat.reduceLeDiff]
    · refine ⟨atZero T 11 16, ?_, ?_, does_rxpri T h⟩
      · intro _
        simp only [atZero_birth, Nat.reduceLeDiff, PCA.«rxpri.1/Q»]
        story_holds T
        norm_num
      · simp only [perfs, atZero_end, Nat.reduceLeDiff]
    · refine ⟨atSix T 1 5, ?_, ?_, does_prd_timeout T h⟩
      · intro _
        simp only [atSix_birth, Nat.reduceLeDiff, PCA.«prd_end_priming.2/W»]
        story_holds T
        norm_num
      · simp only [perfs, atSix_end, Nat.reduceLeDiff]
  taken := fun i hi => by
    interval_cases i
    · trivial
    · show PCA.X_rxo (env T h) (atZero T 1 1) (birth (atZero T 1 4))
      simp only [atZero_birth, Nat.reduceLeDiff, le_refl, PCA.X_rxo, Set.Ico_self]
      story_holds T
    · show PCA.X_pbrok (env T h) (birth (atZero T 5 9))
      simp only [atZero_birth, Nat.reduceLeDiff, PCA.X_pbrok]
      story_holds T
      norm_num
    · show PCA.X_rxpri (env T h) (atZero T 10 10) (birth (atZero T 10 16))
      simp only [atZero_birth, Nat.reduceLeDiff, le_refl, PCA.X_rxpri, Set.Ico_self]
      story_holds T
    · show PCA.X_prd_timeout (env T h) (priming T) (birth (atSix T 0 5))
      rw [atSix_birth T 0 5 _ _ (by decide)]
      have h6 : (6.0 : ℝ) = 6 := by norm_num
      rw [PCA.X_prd_timeout, h6]
      refine ⟨times_out T h, fun u hu => ?_⟩
      rintro (⟨he, -⟩ | ht)
      · exact (event_no h no u).mp he
      · exact no_earlier T h hu.2 ht
  persists := fun i hi => by
    have hi : i < 4 := by omega
    interval_cases i
    · exact fun _ => trivial
    · intro _
      show PCA.M_CheckPBR (env T h) (birth (atZero T 5 9))
      simp only [atZero_birth, Nat.reduceLeDiff, PCA.M_CheckPBR]
      story_holds T
    · intro _
      show PCA.M_RxApproved (env T h) (birth (atZero T 10 16))
      simp only [atZero_birth, Nat.reduceLeDiff, PCA.M_RxApproved]
      story_holds T
      norm_num
    · intro _
      show PCA.M_Priming (env T h) (birth (atSix T 0 5))
      simp only [atSix_birth, Nat.zero_le, PCA.M_Priming]
      story_holds T
      norm_num

/-- A run whose occurrences follow each other as FlatStates says:  each transition is a
performance that is done, and takes only microsteps;  each state is entered no later than its
transition starts and left when it does;  and the next state starts at the tick after the
transition into it is done. -/
structure InOrder {m : Machine} {n : ℕ} (r : Run m n) : Prop where
  done : ∀ i < n, death (r.perf i) = some (effectiveEnd (r.perf i))
  forward : ∀ i < n, birth (r.perf i) ≤ effectiveEnd (r.perf i)
  negligible : ∀ i < n, Negligible (r.perf i)
  entered : ∀ i < n, birth (r.stateOcc i) ≤ birth (r.perf i)
  left : ∀ i < n, effectiveEnd (r.stateOcc i) = birth (r.perf i)
  immediate : ∀ i, i + 1 < n → Immediate (r.perf i) (r.stateOcc (i + 1))

include T in
theorem next_zero (k : ℕ) (hk : k + 1 ≤ 17) : next (moment 0 k) (moment 0 (k + 1)) :=
  ⟨tick_zero T k (by omega), tick_zero T _ hk, (zero_lt_zero T).mpr (Nat.lt_succ_self k),
    fun ⟨_, _, h1, h2⟩ => absurd (zero_succ T h2) (not_le.mpr h1)⟩

theorem run_inOrder : InOrder (run T h) where
  done := fun i hi => by
    interval_cases i <;>
      simp only [run, perfs, atZero_death, atZero_end, atSix_death, atSix_end, Nat.reduceLeDiff,
        Nat.zero_le, le_refl]
  forward := fun i hi => by
    interval_cases i <;>
      simp [run, perfs, atZero_birth, atZero_end, atSix_birth, atSix_end, ← not_lt,
        zero_lt_zero T, six_lt_six T]
  negligible := fun i hi => by
    interval_cases i <;>
      simp [Negligible, run, perfs, atZero_birth, atZero_end, atSix_birth, atSix_end,
        seconds_zero T, seconds_six T]
  entered := fun i hi => by
    interval_cases i <;>
      simp [run, perfs, stateOccs, atZero_birth, atSix_birth, priming_birth, (zero_lt_six T _).le]
  left := fun i hi => by
    interval_cases i <;>
      simp [run, perfs, stateOccs, atZero_birth, atZero_end, atSix_birth, priming_end]
  immediate := fun i hi => by
    have hi : i < 4 := by omega
    interval_cases i <;>
      simp only [Immediate, run, perfs, stateOccs, atZero_birth, atZero_end, priming_birth,
        Nat.reduceLeDiff, Nat.reduceAdd, le_refl]
    · exact next_zero T 0 (by decide)
    · exact next_zero T 4 (by decide)
    · exact next_zero T 9 (by decide)
    · exact next_zero T 16 (by decide)

include T h in
/-- **The pump has a run that takes `prd_timeout`:**  for some port events and arrivals, there is a
`WholeSystem.Model` whose `Rate_Controller` has a run, from `powerOn` at the start, in order and
correct, whose fifth transition is `prd_timeout`, taken at 6 seconds.  It commands the priming
rate, 600, when `Priming` is entered and until the timeout, and 0 when `prd_timeout` is done. -/
theorem takes_prd_timeout :
    ∃ (_ : PortEventFn) (_ : ArrivalFn) (M : WholeSystem.Model) (r : Run (PCA.machine M.pca) 5),
      r.state 0 = PCA.State.powerOn ∧ birth (r.perf 0) = start ∧
      r.state 4 = PCA.State.Priming ∧ seconds (birth (r.stateOcc 4)) = 0 ∧
      r.step 4 = PCA.Trans.prd_timeout ∧ seconds (birth (r.perf 4)) = 6 ∧
      r.state 5 = PCA.State.WaitForStart ∧
      InOrder r ∧ PO.Correct (PCA.machine M.pca) r ∧
      (∀ t ∈ Set.Icc (birth (r.stateOcc 4)) (birth (r.perf 4)),
        realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value t) = 600) ∧
      realOf (GetIn M.pca.infusion_flow_rate M.pca.itm M.pca.value (effectiveEnd (r.perf 4))) = 0 := by
  have h0 : moment 0 0 = start := Subtype.ext (val_zero T 0)
  have b0 : birth ((run T h).perf 0) = start :=
    (atZero_birth T 0 0 (by decide) (by decide) le_rfl).trans h0
  have b4 : birth ((run T h).perf 4) = moment 6 0 :=
    atSix_birth T 0 5 (by decide) (by decide) (by decide)
  have e4 : effectiveEnd ((run T h).perf 4) = moment 6 5 :=
    atSix_end T 0 5 (by decide) (by decide) (by decide)
  have s4 : birth ((run T h).stateOcc 4) = moment 0 17 := priming_birth T
  refine ⟨events, arrivals, model h (story T), run T h, rfl, b0, rfl, ?_, rfl, ?_, rfl,
    run_inOrder T h, PCA.PCA_correct (env T h) (run T h) fun _ => ⟨rfl, trivial⟩, ?_, ?_⟩
  · rw [s4, seconds_zero T]
  · rw [b4, seconds_six T (by decide)]
  · intro t ht
    rw [s4, b4] at ht
    have h1 : ¬ t < moment 0 14 := not_lt.mpr (((zero_lt_zero T).mpr (by decide)).le.trans ht.1)
    have h2 : t < moment 6 3 := lt_of_le_of_lt ht.2
      ((six_lt_six T (by decide) (by decide)).mpr (by decide))
    simp [ModelExists.model, rateControllerEnv, GetIn, interpValAt, port, access_obj, look, story,
      change_before, change_after, h1, h2, real, const, const_apply, realOf_ofReal]
  · rw [e4]
    simp [ModelExists.model, rateControllerEnv, GetIn, interpValAt, port, access_obj, look, story,
      change_after, not_six_lt_zero T, six_lt_six T, real, const, const_apply, realOf_ofReal]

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
