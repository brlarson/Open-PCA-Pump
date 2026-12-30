import ModelExists
open SFS PO
set_option linter.unusedSectionVars false

/-!
# Timeline:  what a run's occurrences are made of

To show that a state machine has a run (`PrimeTimeout.lean`, `Timeouts.lean`), its states,
transitions and values must be given as occurrences:  what exists from one instant to another
(`during`), what has one value and then another (`change`).  An occurrence changes only at ticks,
and which instants those are is opaque, so a run's file assumes that there are ticks where its
occurrences change (`Ticks`).  That can be assumed:  there are ticks at any finitely many instants
of recorded time (`ticks_possible`).

A run is laid out by when each transition is taken (`at_`, in seconds) and its first and last
microsteps there.  Such a run is `InOrder` (`inOrder_of_layout`).
-/

namespace Timeline

/-! ## Instants -/

open Classical in
/-- Microstep `k` at `s` seconds (`start`, if that is not in recorded time). -/
noncomputable def moment (s : ℝ) (k : ℕ) : Time :=
  if h : toLex (s, k) ∈ TIME then ⟨toLex (s, k), h⟩ else start

/-- The hypothesis on recorded time:  it includes microsteps 0 to `K` at each of the seconds `S`,
and an occurrence may change at them. -/
structure Ticks [TickModel] (S : Finset ℝ) (K : ℕ) : Prop where
  nonneg : ∀ s ∈ S, 0 ≤ s
  lasts : ∀ s ∈ S, toLex (s, K) ≤ nowI
  ticks : ∀ s ∈ S, ∀ k ≤ K, ∃ i, ticks i = moment s k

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
theorem ticks_possible {S : Finset ℝ} {K : ℕ} (h0 : ∀ s ∈ S, 0 ≤ s)
    (h : ∀ s ∈ S, toLex (s, K) ≤ nowI) : ∃ T : TickModel, @Ticks T S K := by
  classical
  obtain ⟨T, hT⟩ := ticks_through
    ((S ×ˢ Finset.range (K + 1)).image fun p => moment p.1 p.2)
  exact ⟨T, h0, h, fun s hs k hk => hT _ (Finset.mem_image.mpr
    ⟨(s, k), Finset.mem_product.mpr ⟨hs, Finset.mem_range.mpr (by omega)⟩, rfl⟩)⟩

variable {S : Finset ℝ} {K : ℕ} (T : Ticks S K)

include T in
theorem tick {s : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k ≤ K) : isTick (moment s k) := T.ticks s hs k hk

include T in
theorem moment_val {s : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k ≤ K) :
    (moment s k).val = toLex (s, k) := by
  have : toLex (s, k) ∈ TIME :=
    ⟨toLex_le_toLex.mpr ((T.nonneg s hs).lt_or_eq.imp id fun h => ⟨h, Nat.zero_le _⟩),
      (toLex_le_toLex.mpr (Or.inr ⟨rfl, hk⟩)).trans (T.lasts s hs)⟩
  rw [moment, dite_eq_left this]

include T in
theorem moment_seconds {s : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k ≤ K) : seconds (moment s k) = s := by
  rw [seconds, moment_val T hs hk]; rfl

theorem moment_zero (s : ℝ) : moment s 0 = instant s := rfl
theorem moment_start : moment 0 0 = start := ModelExists.instant_zero

include T in
theorem moment_lt {s s' : ℝ} {j k : ℕ} (hs : s ∈ S) (hj : j ≤ K) (hs' : s' ∈ S) (hk : k ≤ K) :
    moment s j < moment s' k ↔ s < s' ∨ s = s' ∧ j < k := by
  rw [← Subtype.coe_lt_coe, moment_val T hs hj, moment_val T hs' hk, Prod.Lex.lt_iff]; rfl
include T in
theorem moment_le {s s' : ℝ} {j k : ℕ} (hs : s ∈ S) (hj : j ≤ K) (hs' : s' ∈ S) (hk : k ≤ K) :
    moment s j ≤ moment s' k ↔ s < s' ∨ s = s' ∧ j ≤ k := by
  rw [← Subtype.coe_le_coe, moment_val T hs hj, moment_val T hs' hk, Prod.Lex.le_iff]; rfl

include T in
/-- Nothing comes between a microstep and the next. -/
theorem moment_succ {u : Time} {s : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k + 1 ≤ K)
    (h : u < moment s (k + 1)) : u ≤ moment s k := by
  have h : u.val < (moment s (k + 1)).val := h
  rw [← Subtype.coe_le_coe, moment_val T hs (by omega), Prod.Lex.le_iff]
  rw [moment_val T hs hk, Prod.Lex.lt_iff] at h
  exact h.imp id fun h => ⟨h.1, Nat.lt_succ_iff.mp h.2⟩

include T in
/-- A microstep and the next are successive ticks. -/
theorem moment_next {s : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k + 1 ≤ K) :
    next (moment s k) (moment s (k + 1)) :=
  have hlt : moment s k < moment s (k + 1) :=
    (moment_lt T hs (by omega) hs hk).mpr (.inr ⟨rfl, Nat.lt_succ_self k⟩)
  ⟨tick T hs (by omega), tick T hs hk, hlt, fun ⟨_, _, h1, h2⟩ =>
    absurd (moment_succ T hs hk h2) (not_le.mpr h1)⟩

include T in
/-- The seconds of an instant from one moment until just before another, at whose first microstep
something happens. -/
theorem seconds_window {u : Time} {s s' : ℝ} {k : ℕ} (hs : s ∈ S) (hk : k ≤ K) (hs' : s' ∈ S)
    (hu : u ∈ Set.Ico (moment s k) (moment s' 0)) : s ≤ seconds u ∧ seconds u < s' := by
  refine ⟨moment_seconds T hs hk ▸ seconds_le_of_le hu.1, ?_⟩
  have h : u.val < (moment s' 0).val := hu.2
  rw [moment_val T hs' (Nat.zero_le _), Prod.Lex.lt_iff] at h
  exact h.resolve_right fun h => Nat.not_lt_zero _ h.2

/-! ## Occurrences that change -/

open Classical in
/-- `A` until `τ`, `B` from then on (if `τ` is a tick;  `A` otherwise). -/
noncomputable def change (τ : Time) (A B : Occurrence) : Occurrence :=
  if hτ : isTick τ then
  { valueAt := fun t => if t < τ then A t else B t
    discrete := fun t1 t2 hle hno => by
      have hiff : t1 < τ ↔ t2 < τ := by
        refine ⟨fun h1 => ?_, fun h2 => lt_of_le_of_lt hle h2⟩
        by_contra h2
        obtain ⟨i, hi⟩ := hτ
        exact hno ⟨i, hi ▸ ⟨h1, not_lt.mp h2⟩⟩
      simp only [hiff, A.discrete t1 t2 hle hno, B.discrete t1 t2 hle hno] }
  else A

theorem change_before {τ : Time} {A B : Occurrence} {t : Time} (h : t < τ) :
    (change τ A B) t = A t := by
  unfold change
  split
  · exact ite_eq_left h
  · rfl
theorem change_after {τ : Time} {A B : Occurrence} {t : Time} (hτ : isTick τ) (h : ¬ t < τ) :
    (change τ A B) t = B t := by
  unfold change
  rw [dite_eq_left hτ]
  exact ite_eq_right h

include T in
/-- At microstep 0, as at a dispatch, what changes at a later microstep of `s` seconds has not
changed until after `s` seconds. -/
theorem change_dispatch {s : ℝ} {k : ℕ} (hs : s ∈ S) (h0 : 0 < k) (hk : k ≤ K) {A B : Occurrence}
    {t : Time} (ht : microstep t = 0) :
    (change (moment s k) A B) t = open Classical in if seconds t ≤ s then A t else B t := by
  have hiff : t < moment s k ↔ seconds t ≤ s := by
    rw [← Subtype.coe_lt_coe, moment_val T hs hk, Prod.Lex.lt_iff, le_iff_lt_or_eq]
    refine or_congr Iff.rfl (and_iff_left ?_)
    show microstep t < k
    omega
  by_cases h : t < moment s k
  · rw [change_before h, ite_eq_left (hiff.mp h)]
  · rw [change_after (tick T hs hk) h, ite_eq_right (mt hiff.mpr h)]

include T in
/-- A rate that is the one for the last action at each dispatch still is, if both change during the
same second. -/
theorem rate_change {s : ℝ} {k k' : ℕ} (hs : s ∈ S) (h0 : 0 < k) (hk : k ≤ K) (h0' : 0 < k')
    (hk' : k' ≤ K) {A B A' B' : Occurrence} {t : Time} (ht : microstep t = 0)
    (hA : realOf (A t) = ModelExists.rateFor (A' t)) (hB : realOf (B t) = ModelExists.rateFor (B' t)) :
    realOf ((change (moment s k) A B) t) =
      ModelExists.rateFor ((change (moment s k') A' B') t) := by
  classical
  rw [change_dispatch T hs h0 hk ht, change_dispatch T hs h0' hk' ht]
  split_ifs
  · exact hA
  · exact hB

/-- The seconds of the last whole second. -/
theorem seconds_ago (t : Time) : seconds (ago 1 t 0) = ⌊seconds t⌋ := by
  have e : (((⌊seconds t / 1⌋ - (0 : ℕ) : ℤ) : ℝ) * 1) = (⌊seconds t⌋ : ℝ) := by simp
  rw [ago, e]
  exact seconds_instant (by exact_mod_cast Int.floor_nonneg.mpr (seconds_nonneg t))
    ((Int.floor_le _).trans (seconds_le_now t))

include T in
/-- What is sampled each second changes at whole seconds:  a change during second `n`, after its
sample is taken, is in the next one. -/
theorem sampled_change {s : ℝ} (n : ℕ) {k : ℕ} (hn : s = n) (hs : s ∈ S) (hs' : s + 1 ∈ S)
    (h0 : 0 < k) (hk : k ≤ K) {A B : Occurrence} (hA : Discrete fun t => A (ago 1 t 0))
    (hB : Discrete fun t => B (ago 1 t 0)) :
    Discrete fun t => (change (moment s k) A B) (ago 1 t 0) := by
  classical
  subst hn
  have key : (fun t => (change (moment n k) A B) (ago 1 t 0)) =
      (change (moment ((n : ℝ) + 1) 0) ⟨_, hA⟩ ⟨_, hB⟩).valueAt := by
    funext t
    rw [change_dispatch T hs h0 hk (microstep_ago 1 t 0), seconds_ago]
    have hiff : t < moment ((n : ℝ) + 1) 0 ↔ (⌊seconds t⌋ : ℝ) ≤ n := by
      rw [← Subtype.coe_lt_coe, moment_val T hs' (Nat.zero_le _), Prod.Lex.lt_iff]
      have h1 : (⌊seconds t⌋ : ℝ) ≤ n ↔ seconds t < (n : ℝ) + 1 := by
        rw [show ((n : ℝ)) = ((n : ℤ) : ℝ) by simp, Int.cast_le, ← Int.lt_add_one_iff, Int.floor_lt]
        push_cast; rfl
      rw [h1]
      exact or_iff_left fun h => Nat.not_lt_zero _ h.2
    by_cases h : t < moment ((n : ℝ) + 1) 0
    · rw [ite_eq_left (hiff.mp h)]; exact (change_before (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) h).symm
    · rw [ite_eq_right (mt hiff.mpr h)]
      exact (change_after (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) (tick T hs' (Nat.zero_le _)) h).symm
  rw [key]
  exact (change _ _ _).discrete

/-- The seconds at which the last period started. -/
theorem seconds_ago_period {P : ℝ} (hP : 0 < P) (t : Time) :
    seconds (ago P t 0) = ⌊seconds t / P⌋ * P := by
  have e : (((⌊seconds t / P⌋ - (0 : ℕ) : ℤ) : ℝ) * P) = (⌊seconds t / P⌋ : ℝ) * P := by simp
  rw [ago, e]
  have h1 : (⌊seconds t / P⌋ : ℝ) * P ≤ seconds t := (le_div_iff₀ hP).mp (Int.floor_le _)
  exact seconds_instant (mul_nonneg (by
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (seconds_nonneg t) hP.le)) hP.le)
    (h1.trans (seconds_le_now t))

include T in
/-- As `sampled_change`, of what is sampled each period `P`. -/
theorem sampled_change_period {P : ℝ} (hP : 0 < P) {s : ℝ} (n : ℕ) {k : ℕ} (hn : s = n * P)
    (hs : s ∈ S) (hs' : s + P ∈ S) (h0 : 0 < k) (hk : k ≤ K) {A B : Occurrence}
    (hA : Discrete fun t => A (ago P t 0)) (hB : Discrete fun t => B (ago P t 0)) :
    Discrete fun t => (change (moment s k) A B) (ago P t 0) := by
  classical
  have key : (fun t => (change (moment s k) A B) (ago P t 0)) =
      (change (moment (s + P) 0) ⟨_, hA⟩ ⟨_, hB⟩).valueAt := by
    funext t
    rw [change_dispatch T hs h0 hk (microstep_ago P t 0), seconds_ago_period hP]
    have hiff : t < moment (s + P) 0 ↔ (⌊seconds t / P⌋ : ℝ) * P ≤ s := by
      rw [← Subtype.coe_lt_coe, moment_val T hs' (Nat.zero_le _), Prod.Lex.lt_iff]
      have h1 : (⌊seconds t / P⌋ : ℝ) * P ≤ s ↔ seconds t < s + P := by
        rw [hn, mul_le_mul_iff_left₀ hP, show ((n : ℝ)) = ((n : ℤ) : ℝ) by simp, Int.cast_le,
          ← Int.lt_add_one_iff, Int.floor_lt, div_lt_iff₀ hP]
        push_cast
        rw [add_mul, one_mul]
      rw [h1]
      exact or_iff_left fun h => Nat.not_lt_zero _ h.2
    by_cases h : t < moment (s + P) 0
    · rw [ite_eq_left (hiff.mp h)]; exact (change_before (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) h).symm
    · rw [ite_eq_right (mt hiff.mpr h)]
      exact (change_after (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) (tick T hs' (Nat.zero_le _)) h).symm
  rw [key]
  exact (change _ _ _).discrete

/-- Something, whatever it is. -/
noncomputable def there : Occurrence := .const Set.univ
/-- Nothing. -/
noncomputable def nothing : Occurrence := .const ∅

theorem there_nonempty (t : Time) : (there t).Nonempty := by
  obtain ⟨g, -⟩ := (item_reals : ∃ f : ℝ → Item, Function.Injective f)
  exact ⟨g 0, trivial⟩

/-- What exists from microstep `i` at `s` seconds to microstep `j` at `s'` seconds:  a state, a
transition, an action. -/
noncomputable def during (s : ℝ) (i : ℕ) (s' : ℝ) (j : ℕ) : Occurrence :=
  change (moment s i) nothing (change (moment s' (j + 1)) there nothing)

section
variable {s s' : ℝ} {i j : ℕ} (hs : s ∈ S) (hi : i ≤ K) (hs' : s' ∈ S) (hj : j + 1 ≤ K)
include T hs hi hs' hj

theorem during_exists (t : Time) :
    existsAt (during s i s' j) t ↔ moment s i ≤ t ∧ t < moment s' (j + 1) := by
  rw [existsAt, interpValAt, during]
  by_cases h1 : t < moment s i
  · rw [change_before h1]
    exact ⟨fun h => absurd rfl h, fun h => absurd h1 (not_lt.mpr h.1)⟩
  · rw [change_after (tick T hs hi) h1]
    by_cases h2 : t < moment s' (j + 1)
    · rw [change_before h2]
      exact ⟨fun _ => ⟨not_lt.mp h1, h2⟩, fun _ => (there_nonempty t).ne_empty⟩
    · rw [change_after (tick T hs' hj) h2]
      exact ⟨fun h => absurd rfl h, fun h => absurd h.2 h2⟩

variable (h : s < s' ∨ s = s' ∧ i ≤ j)
include h

theorem during_birth : birth (during s i s' j) = moment s i := by
  have hex := (during_exists T hs hi hs' hj (moment s i)).mpr
    ⟨le_rfl, (moment_lt T hs hi hs' hj).mpr (h.imp id fun h => ⟨h.1, by omega⟩)⟩
  exact (birthIff ⟨_, hex⟩).mpr ⟨hex, fun t1 ht1 h1 =>
    absurd ((during_exists T hs hi hs' hj t1).mp h1).1 (not_le.mpr ht1.2)⟩

theorem during_death : death (during s i s' j) = some (moment s' j) :=
  deathIff.mpr ⟨(during_exists T hs hi hs' hj _).mpr
      ⟨(moment_le T hs hi hs' (by omega)).mpr h,
        (moment_lt T hs' (by omega) hs' hj).mpr (Or.inr ⟨rfl, Nat.lt_succ_self j⟩)⟩,
    fun t1 ht1 h1 => absurd (moment_succ T hs' hj ((during_exists T hs hi hs' hj t1).mp h1).2)
      (not_le.mpr ht1.1)⟩

theorem during_end : effectiveEnd (during s i s' j) = moment s' j := by
  rw [effectiveEnd, during_death T hs hi hs' hj h]; rfl

end

/-! ## Timeouts -/

attribute [local instance] ModelExists.events ModelExists.arrivals

variable (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

include T in
/-- A timeout `d` after an event, with none since. -/
theorem timedOut {E : Set ℝ} {q : Occurrence} {d s s0 : ℝ} (hs : s ∈ S) (hs0 : s0 ∈ S)
    (hd : s - d = s0) (hE : s0 ∈ E) (hno : ∀ r ∈ E, s0 < r → ¬ r ≤ s) :
    TimedOut {ModelExists.dispatchPort h E q} d (moment s 0) := by
  have h1 : seconds (moment s 0) = s := moment_seconds T hs (Nat.zero_le _)
  have h0 : seconds (moment s0 0) = s0 := moment_seconds T hs0 (Nat.zero_le _)
  refine ⟨⟨_, rfl, moment s0 0, by rw [h0, h1, hd], (ModelExists.event_dispatch h E q _).mpr
    ⟨by rwa [h0], by rw [h0]; exact tick T hs0 (Nat.zero_le _)⟩⟩, ?_⟩
  rintro _ rfl u hu hle ho
  rw [h1, hd] at hu
  exact hno _ ((ModelExists.event_dispatch h E q u).mp (occurs_portEvent ho)).1 hu
    (h1 ▸ seconds_le_of_le hle)

/-- No timeout `d` after no event. -/
theorem not_timedOut {E : Set ℝ} {q : Occurrence} {d : ℝ} {u : Time} (hE : seconds u - d ∉ E) :
    ¬ TimedOut {ModelExists.dispatchPort h E q} d u := by
  rintro ⟨⟨_, rfl, v, hv, hq⟩, -⟩
  exact hE (hv ▸ ((ModelExists.event_dispatch h E q v).mp hq).1)

/-! ## Conditions, at an instant of a story -/

include T in
theorem tick_instant {s : ℝ} (hs : s ∈ S) : isTick (instant s) := tick T hs (Nat.zero_le _)

theorem enum_iff (a b : String) :
    enumItem "LastAction" a = enumItem "LastAction" b ↔ a = b :=
  ⟨fun e => (enumItem_injective _ _ _ _ e).2, fun e => e ▸ rfl⟩

theorem lt_natCast (a : ℕ) (b : ℝ) : Assert.DSLLt.lt a b = ((a : ℝ) < b) := rfl
theorem le_natCast (a : ℝ) (b : ℕ) : Assert.DSLLe.le a b = (a ≤ (b : ℝ)) := rfl

/-- Something waits in the buffer. -/
theorem waiting (t : Time) : ∃ v : Item, Assert.DSLMem.mem v (there t) := there_nonempty t

open ModelExists in
/-- `holds_at T story [...]`:  the conditions `...` hold at an instant of `story`:  their
connectives, their events, their features' values then. -/
macro "holds_at " T:ident st:ident "[" ds:ident,* "]" : tactic => `(tactic|
  (simp only [$[$ds:ident],*, conj_iff, disj_iff, eq_iff, neg_iff, lt_iff, lt_natCast, le_iff,
     le_natCast, event_no,
     event_dispatch, rateControllerEnv]
   try simp [Get, GetIn, interpValAt, access_obj, look, port, dispatchPort, ghosts, properties,
     rateController, $st:ident, waiting, yes, no, real, int, const, const_apply, basal, pbr, sbr,
     vtb, mtbb, sdur, realOf_ofReal, mode, modeFor]
   try norm_num [mlph, ml, change_before, change_after, tick $T, tick_instant $T, moment_lt $T,
     moment_seconds $T, during_birth $T, during_end $T, enum_iff, const_apply, realOf_ofReal]
   try simp))

/-! ## Runs -/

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

/-- The transitions of a run laid out in time:  the `i`th at `at_ i` seconds, from microstep
`first i` to `last i`. -/
noncomputable def perfs (at_ : ℕ → ℝ) (first last : ℕ → ℕ) (i : ℕ) : Occurrence :=
  during (at_ i) (first i) (at_ i) (last i)
/-- Its states:  each from the microstep after one transition to the start of the next. -/
noncomputable def stateOccs (at_ : ℕ → ℝ) (first last : ℕ → ℕ) : ℕ → Occurrence
  | 0 => during (at_ 0) (first 0) (at_ 0) (first 0)
  | i + 1 => during (at_ i) (last i + 1) (at_ (i + 1)) (first (i + 1))

/-- A layout is good:  its seconds and microsteps are within `Ticks S K`, and each transition
follows the one before. -/
structure Layout (S : Finset ℝ) (K n : ℕ) (at_ : ℕ → ℝ) (first last : ℕ → ℕ) : Prop where
  mem : ∀ i < n, at_ i ∈ S
  le : ∀ i < n, first i ≤ last i
  room : ∀ i < n, last i + 1 ≤ K
  follows : ∀ i, i + 1 < n → at_ i < at_ (i + 1) ∨ at_ i = at_ (i + 1) ∧ last i + 1 ≤ first (i + 1)

section
variable {at_ : ℕ → ℝ} {first last : ℕ → ℕ} {n : ℕ} (L : Layout S K n at_ first last)
include T L

theorem perfs_birth {i : ℕ} (hi : i < n) : birth (perfs at_ first last i) = moment (at_ i) (first i) :=
  during_birth T (L.mem i hi) (by have := L.le i hi; have := L.room i hi; omega) (L.mem i hi)
    (L.room i hi) (Or.inr ⟨rfl, L.le i hi⟩)
theorem perfs_end {i : ℕ} (hi : i < n) :
    effectiveEnd (perfs at_ first last i) = moment (at_ i) (last i) :=
  during_end T (L.mem i hi) (by have := L.le i hi; have := L.room i hi; omega) (L.mem i hi)
    (L.room i hi) (Or.inr ⟨rfl, L.le i hi⟩)
theorem stateOccs_birth {i : ℕ} (hi : i + 1 < n) :
    birth (stateOccs at_ first last (i + 1)) = moment (at_ i) (last i + 1) :=
  during_birth T (L.mem i (by omega)) (L.room i (by omega)) (L.mem _ hi)
    (by have := L.le _ hi; have := L.room _ hi; omega) (L.follows i hi)

theorem inOrder_of_layout {m : Machine} (r : Run m n) (hp : r.perf = perfs at_ first last)
    (ho : r.stateOcc = stateOccs at_ first last) : InOrder r where
  done := fun i hi => by
    rw [hp, perfs_end T L hi]
    exact during_death T (L.mem i hi) (by have := L.le i hi; have := L.room i hi; omega)
      (L.mem i hi) (L.room i hi) (Or.inr ⟨rfl, L.le i hi⟩)
  forward := fun i hi => by
    have := L.le i hi; have := L.room i hi
    rw [hp, perfs_birth T L hi, perfs_end T L hi]
    exact (moment_le T (L.mem i hi) (by omega) (L.mem i hi) (by omega)).mpr
      (Or.inr ⟨rfl, L.le i hi⟩)
  negligible := fun i hi => by
    have := L.le i hi; have := L.room i hi
    rw [hp, Negligible, perfs_birth T L hi, perfs_end T L hi,
      moment_seconds T (L.mem i hi) (by omega), moment_seconds T (L.mem i hi) (by omega)]
  entered := fun i hi => by
    have := L.le i hi; have := L.room i hi
    rw [hp, ho, perfs_birth T L hi]
    cases i with
    | zero =>
      exact (during_birth T (L.mem 0 hi) (by omega) (L.mem 0 hi) (by omega)
        (Or.inr ⟨rfl, le_rfl⟩)).le
    | succ i =>
      rw [stateOccs_birth T L hi]
      exact (moment_le T (L.mem i (by omega)) (L.room i (by omega)) (L.mem _ hi) (by omega)).mpr
        (L.follows i hi)
  left := fun i hi => by
    have := L.le i hi; have := L.room i hi
    rw [hp, ho, perfs_birth T L hi]
    cases i with
    | zero =>
      exact during_end T (L.mem 0 hi) (by omega) (L.mem 0 hi) (by omega) (Or.inr ⟨rfl, le_rfl⟩)
    | succ i =>
      exact during_end T (L.mem i (by omega)) (L.room i (by omega)) (L.mem _ hi) (by omega)
        (L.follows i hi)
  immediate := fun i hi => by
    have hr := L.room i (by omega)
    have hm := L.mem i (by omega)
    rw [hp, ho, Immediate, perfs_end T L (by omega), stateOccs_birth T L hi]
    exact ⟨tick T hm (by omega), tick T hm hr,
      (moment_lt T hm (by omega) hm hr).mpr (Or.inr ⟨rfl, Nat.lt_succ_self _⟩),
      fun ⟨_, _, h1, h2⟩ => absurd (moment_succ T hm hr h2) (not_le.mpr h1)⟩

end

end Timeline
