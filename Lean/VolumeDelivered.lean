import PO
import PCA
import Timeline
import Timeouts
open SFS PO
set_option linter.unusedSectionVars false

/-!
# VolumeDelivered:  a clinician's bolus delivers the prescribed volume, interrupted or not

A clinician's bolus infuses the prescribed volume (`vtbi`) over the duration chosen, above the basal
rate.  A patient's bolus may interrupt it (R4.2.0(5));  the clinician's then resumes for the time that
remained.  Until 2026-12-29 it ended when its duration had passed since it was requested, whatever
interrupted it:  cut short, or if it was already over when resumed, not ended at all.

Here, for any run of Rate_Controller, from the transition `i` that starts a clinician's bolus
(`square_bolus`) to the `j`th, the one that ends it (`square_delivered`), no other having been started
between them:

- `inside`:  between them the pump is in `PumpCCBRate` or `ButtonDuringSquare`, a patient's bolus, and
  nowhere else;
- `duration_fixed`:  its duration is not changed during it, whatever is chosen meanwhile, and however it ends;
- `lasts_its_duration`:  the time it spends in `PumpCCBRate` is the duration chosen, however often it is
  interrupted;
- `delivers_vtbi`:  so what it infuses there, above the basal rate, is `vtbi`, if `vtbi` over the
  duration and the basal rate together are within the pump's `Max_Rate`;
- `delivers_no_more`:  if they are not, the pump infuses at `Max_Rate`, and it is less.

That it does so of a run that exists is `a_bolus`:  `Timeouts.lean`'s, whose clinician's bolus of 1 ml
over 900 s is interrupted after 10 s for 60 s.

## What it assumes

`Kept`:  the variables keep their values in a state, and get those assigned to them in a transition.
Rate_Controller's assignments say so, but an action's meaning in `PO.lean` is its assertions, which
cannot relate a variable's value to its value before;  so it is stated, transition by transition, as
the model has it, not proved.  Also that a state is entered at the seconds of the transition into it
(`FlatStates`' `EntrySemantics`), that a transition takes only microsteps, and that the prescription does
not change during the bolus.

**Not here:**  that the pump infuses at the rate commanded (its contract, `InfusionRate.lean`), what a
bolus stopped by an alarm or the stop button has delivered, or a patient's bolus, whose `vtbi` is above
the basal rate too, but short of it if the two rates pass `Max_Rate`.
-/

namespace VolumeDelivered
open PCA

section
variable [PortEventFn] [ArrivalFn] {e : Env}

/-- A number Rate_Controller's variable `x` has. -/
noncomputable def val (e : Env) (x : KerML.Root.Element) (t : Time) : ℝ :=
  realOf (Get e.Rate_Controller x t)

/-- The rate commanded, at `infusion_flow_rate`. -/
noncomputable def commanded (e : Env) (t : Time) : ℝ :=
  realOf (GetIn e.infusion_flow_rate e.itm e.value t)

/-- What the pump infuses at for a clinician's bolus of `V` over `D`, with the basal rate `B`, if it
can infuse at no more than `M` (`CLINICIAN_BOLUS_FLOW`). -/
noncomputable def flow (V D B M : ℝ) : ℝ := min (V / D + B) M

/-- The seconds a run waits in its `k`th state. -/
noncomputable def wait {n : ℕ} (r : Run (machine e) n) (k : ℕ) : ℝ :=
  seconds (birth (r.perf k)) - seconds (birth (r.stateOcc k))

/-- **Rate_Controller's assignments, as the model has them,** in a run of `n` transitions, from its
`i`th, which starts a clinician's bolus, to its `j`th, which ends it.  `tla` is when the bolus last
began or resumed;  `V`, `D`, `B` and `M` are the prescribed volume, the duration chosen, the basal rate
and the most the pump can infuse at, when the bolus starts. -/
structure Kept (e : Env) (tla : KerML.Root.Element) {n : ℕ} (r : Run (machine e) n) (i j : ℕ)
    (V D B M : ℝ) : Prop where
  /-- a transition takes only microsteps, and so does entering its state -/
  negligible : ∀ k < n, Negligible (r.perf k)
  enters : ∀ k, k + 1 < n → Microstep (r.perf k) (r.stateOcc (k + 1))
  entered : ∀ k < n, birth (r.stateOcc k) ≤ birth (r.perf k)
  /-- in a state, what remains and when it began keep their values -/
  waits : ∀ k, i < k → k ≤ j →
    val e e.square_remaining (birth (r.perf k)) = val e e.square_remaining (birth (r.stateOcc k)) ∧
      val e tla (birth (r.perf k)) = val e tla (birth (r.stateOcc k))
  /-- the prescription and the duration, when the bolus starts -/
  vtbi : realOf (GetIn e.vtbi e.itm e.value (birth (r.perf i))) = V
  duration : val e e.square_duration (birth (r.perf i)) = D
  basal : realOf (GetIn e.basal_rate e.itm e.value (birth (r.perf i))) = B
  most : realOf (Get e.iPCA_Properties e.Max_Rate (birth (r.perf i))) = M
  /-- `square_bolus`:  `square_remaining := square_duration`, `tla := seconds(currentTime)` -/
  starts : val e e.square_remaining (birth (r.stateOcc (i + 1))) = D ∧
    val e tla (birth (r.stateOcc (i + 1))) = seconds (birth (r.perf i))
  /-- `pb_square`:  `square_remaining := square_remaining - (seconds(currentTime) - tla)` -/
  interrupted : ∀ k, i < k → k < j → r.step k = Trans.pb_square →
    val e e.square_remaining (birth (r.stateOcc (k + 1))) =
      val e e.square_remaining (birth (r.perf k)) -
        (seconds (birth (r.perf k)) - val e tla (birth (r.perf k)))
  /-- `pb_square_delivered`:  `tla := seconds(currentTime)`, and `square_remaining` is kept -/
  resumes : ∀ k, i < k → k < j → r.step k = Trans.pb_square_delivered →
    val e e.square_remaining (birth (r.stateOcc (k + 1))) =
        val e e.square_remaining (birth (r.perf k)) ∧
      val e tla (birth (r.stateOcc (k + 1))) = seconds (birth (r.perf k))
  /-- both `square_bolus` and `pb_square_delivered` command the clinician's bolus's rate, of a
  prescription that does not change during it, and the port keeps it while the pump infuses it -/
  rate : ∀ k, i < k → k ≤ j → r.state k = State.PumpCCBRate →
    ∀ u, birth (r.stateOcc k) ≤ u → u ≤ birth (r.perf k) → commanded e u = flow V D B M

variable {tla : KerML.Root.Element} {n : ℕ} {r : Run (machine e) n} {i j : ℕ} {V D B M : ℝ}

/-- Between the start of a clinician's bolus and its end, the pump infuses it, or a patient's during
it:  the only ways into those two states are its start, its resumption and its interruption. -/
theorem inside (hj : j < n) (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) :
    ∀ k, i < k → k ≤ j → r.state k = State.PumpCCBRate ∨ r.state k = State.ButtonDuringSquare := by
  suffices h : ∀ d k, k + d = j → i < k →
      r.state k = State.PumpCCBRate ∨ r.state k = State.ButtonDuringSquare from
    fun k h1 h2 => h (j - k) k (by omega) h1
  intro d
  induction d with
  | zero =>
    intro k hk _
    obtain rfl : k = j := by omega
    exact .inl ((r.source_step k hj).symm.trans (by rw [hend]; rfl))
  | succ d ih =>
    intro k hk hik
    have ht := r.target_step k (by omega)
    have hs := r.source_step k (by omega)
    have hn := hno k hik (by omega)
    rcases ih (k + 1) (by omega) (by omega) with h | h <;> rw [h] at ht <;>
      generalize r.step k = τ at ht hs hn <;> rw [← hs] <;> cases τ <;>
      simp_all [machine, source, target]

/-- In `ButtonDuringSquare` it can only be resumed, and in `PumpCCBRate` interrupted, before it ends. -/
theorem steps_between (hj : j < n) (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) {k : ℕ} (h1 : i < k) (h2 : k < j) :
    (r.state k = State.PumpCCBRate → r.step k = Trans.pb_square ∧
        r.state (k + 1) = State.ButtonDuringSquare) ∧
      (r.state k = State.ButtonDuringSquare → r.step k = Trans.pb_square_delivered ∧
        r.state (k + 1) = State.PumpCCBRate) := by
  have ht := r.target_step k (by omega)
  have hs := r.source_step k (by omega)
  have h' := inside hj hend hno (k + 1) (by omega) (by omega)
  constructor <;> intro h <;> rw [h] at hs <;> rw [← ht] at h' ⊢ <;>
    generalize r.step k = τ at hs h' ⊢ <;> cases τ <;> simp_all [machine, source, target]

/-- A clinician's bolus is going on:  it is being infused, or a patient's during it. -/
def InBolus (s : State) : Prop := s = State.PumpCCBRate ∨ s = State.ButtonDuringSquare

/-- **No duration is taken during a clinician's bolus**, neither one chosen (`choose_duration`) nor a
prescription's (`pbrok`), the two transitions that assign `square_duration`. -/
theorem none_taken {k : ℕ} (hk : k < n) (h : InBolus (r.state k)) :
    r.step k ≠ Trans.choose_duration ∧ r.step k ≠ Trans.pbrok := by
  have hs := r.source_step k hk
  constructor <;> intro e' <;> rw [e'] at hs <;> rcases h with h | h <;> rw [h] at hs <;> cases hs

/-- **The duration of a clinician's bolus is not changed during the bolus**, from its start until it ends,
however it ends:  in every state of it, and when it is left, it is what it was when the bolus started.
Assumed, as the model's assignments have it:  a variable keeps its value in a state (`waits`), and through a
transition that does not assign it (`kept`). -/
theorem duration_fixed
    (waits : ∀ k < n, val e e.square_duration (birth (r.perf k)) =
      val e e.square_duration (birth (r.stateOcc k)))
    (kept : ∀ k, k + 1 < n → r.step k ≠ Trans.choose_duration → r.step k ≠ Trans.pbrok →
      val e e.square_duration (birth (r.stateOcc (k + 1))) = val e e.square_duration (birth (r.perf k)))
    (hi : r.step i = Trans.square_bolus) {k : ℕ} (hik : i < k) (hk : k < n)
    (hin : ∀ m, i < m → m ≤ k → InBolus (r.state m)) :
    val e e.square_duration (birth (r.stateOcc k)) = val e e.square_duration (birth (r.perf i)) ∧
      val e e.square_duration (birth (r.perf k)) = val e e.square_duration (birth (r.perf i)) := by
  induction k, hik using Nat.le_induction with
  | base =>
    have h := kept i hk (fun h => by cases hi.symm.trans h) (fun h => by cases hi.symm.trans h)
    exact ⟨h, (waits _ hk).trans h⟩
  | succ k hik ih =>
    have hik : i < k := hik
    have h1 := (ih (by omega) fun m a b => hin m a (by omega)).2
    obtain ⟨a, b⟩ := none_taken (by omega) (hin k hik (by omega))
    have h := (kept k hk a b).trans h1
    exact ⟨h, (waits _ hk).trans h⟩

/-- The time spent in `PumpCCBRate` after the bolus starts and before the `k`th transition. -/
noncomputable def infusing (r : Run (machine e) n) (i k : ℕ) : ℝ :=
  open Classical in ∑ m ∈ (Finset.Ioo i k).filter (r.state · = State.PumpCCBRate), wait r m

open Classical in
theorem infusing_succ {k : ℕ} (h : i < k) :
    infusing r i (k + 1) =
      infusing r i k + if r.state k = State.PumpCCBRate then wait r k else 0 := by
  have : Finset.Ioo i (k + 1) = insert k (Finset.Ioo i k) := by ext m; simp; omega
  rw [infusing, this, Finset.filter_insert]
  split_ifs with hs
  · rw [Finset.sum_insert (by simp), infusing, add_comm]
  · simp [infusing]

/-- As each state of the bolus is entered, what has been infused and what remains make up its duration;
and in `PumpCCBRate`, `tla` is when it was entered. -/
theorem remains (K : Kept e tla r i j V D B M) (hj : j < n) (hi : r.step i = Trans.square_bolus)
    (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) :
    ∀ k, i < k → k ≤ j →
      infusing r i k + val e e.square_remaining (birth (r.stateOcc k)) = D ∧
        (r.state k = State.PumpCCBRate →
          val e tla (birth (r.stateOcc k)) = seconds (birth (r.stateOcc k))) := by
  have hs : ∀ k, k + 1 < n → seconds (birth (r.perf k)) = seconds (birth (r.stateOcc (k + 1))) :=
    fun k hk => (K.negligible k (by omega)).trans (K.enters k hk)
  intro k hik
  induction k, hik using Nat.le_induction with
  | base =>
    intro hk
    refine ⟨?_, fun _ => K.starts.2.trans (hs i (by omega))⟩
    rw [K.starts.1, infusing, show Finset.Ioo i i.succ = ∅ from by ext m; simp]
    simp
  | succ k hik ih =>
    have hik : i < k := hik
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨hC, hB⟩ := steps_between hj hend hno hik (show k < j by omega)
    obtain ⟨w1, w2⟩ := K.waits k hik (by omega)
    rw [infusing_succ hik]
    rcases inside hj hend hno k hik (by omega) with h | h
    · obtain ⟨hst, hnx⟩ := hC h
      refine ⟨?_, fun h' => by rw [hnx] at h'; cases h'⟩
      rw [ite_eq_left h, K.interrupted k hik (by omega) hst, w1, w2, h2 h, wait]
      linarith
    · obtain ⟨hst, -⟩ := hB h
      obtain ⟨a1, a2⟩ := K.resumes k hik (by omega) hst
      refine ⟨?_, fun _ => a2.trans (hs k (by omega))⟩
      rw [ite_eq_right (by rw [h]; simp), a1, w1, add_zero]
      exact h1

/-- **A clinician's bolus lasts the duration chosen**, whatever interrupts it. -/
theorem lasts_its_duration (K : Kept e tla r i j V D B M) (hij : i < j) (hj : j < n)
    (hi : r.step i = Trans.square_bolus) (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) :
    infusing r i (j + 1) = val e e.square_duration (birth (r.perf i)) := by
  have hstate : r.state j = State.PumpCCBRate :=
    (r.source_step j hj).symm.trans (by rw [hend]; rfl)
  have ht := r.taken j hj
  rw [hend] at ht
  have he : wait r j = val e e.square_remaining (birth (r.perf j)) := ht.1
  rw [infusing_succ hij, ite_eq_left hstate, he, (K.waits j hij le_rfl).1, K.duration]
  exact (remains K hj hi hend hno j hij le_rfl).1

/-- What the bolus infuses above the basal rate `B`:  in each `PumpCCBRate` it passes through, the rate
commanded there (as it is entered, and until it is left:  `Kept.rate`), less the basal, for as long as
it is there. -/
noncomputable def volume (r : Run (machine e) n) (i j : ℕ) (B : ℝ) : ℝ :=
  open Classical in
    ∑ m ∈ (Finset.Ioo i (j + 1)).filter (r.state · = State.PumpCCBRate),
      (commanded e (birth (r.stateOcc m)) - B) * wait r m

theorem volume_eq (K : Kept e tla r i j V D B M) (hj : j < n) :
    volume r i j B = (flow V D B M - B) * infusing r i (j + 1) := by
  classical
  rw [volume, infusing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
  rw [K.rate m hm.1.1 (by omega) hm.2 _ le_rfl (K.entered m (by omega))]

/-- A bolus is started only if its duration is positive. -/
theorem duration_pos (hi' : i < n) (hi : r.step i = Trans.square_bolus) :
    0 < val e e.square_duration (birth (r.perf i)) := by
  have ht := r.taken i hi'
  rw [hi] at ht
  have h : (0.0 : ℝ) < val e e.square_duration (birth (r.perf i)) := ht.1.1
  norm_num at h
  exact h

/-- **A clinician's bolus delivers the prescribed volume**, above the basal rate, whatever interrupts
it, if the pump can infuse at `vtbi` over its duration and the basal rate together. -/
theorem delivers_vtbi (K : Kept e tla r i j V D B M) (hij : i < j) (hj : j < n)
    (hi : r.step i = Trans.square_bolus) (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) (hM : V / D + B ≤ M) :
    volume r i j B = V := by
  have h0 := duration_pos (hij.trans hj) hi
  rw [K.duration] at h0
  rw [volume_eq K hj, lasts_its_duration K hij hj hi hend hno, K.duration, flow, min_eq_left hM,
    add_sub_cancel_right, div_mul_cancel₀ _ h0.ne']

/-- **Never more**:  if the pump cannot, it infuses at the most it can, and delivers less. -/
theorem delivers_no_more (K : Kept e tla r i j V D B M) (hij : i < j) (hj : j < n)
    (hi : r.step i = Trans.square_bolus) (hend : r.step j = Trans.square_delivered)
    (hno : ∀ k, i < k → k < j → r.step k ≠ Trans.square_bolus) :
    volume r i j B ≤ V := by
  have h0 := duration_pos (hij.trans hj) hi
  rw [K.duration] at h0
  rw [volume_eq K hj, lasts_its_duration K hij hj hi hend hno, K.duration]
  calc (flow V D B M - B) * D ≤ (V / D) * D :=
        mul_le_mul_of_nonneg_right (by have := min_le_left (V / D + B) M; unfold flow; linarith) h0.le
    _ = V := div_mul_cancel₀ _ h0.ne'

end

/-! ## One that exists -/

section
open ModelExists Timeline Timeouts

variable (T : Ticks when_ 32) (h : Function.Surjective
  (featureAccess : Occurrence → KerML.Root.Element → Occurrence))

include T h in
/-- **The pump has a run with a clinician's bolus that a patient's interrupts:**  `Timeouts.run`, in
order and correct, which starts a bolus of 1 ml over 900 s at 1000 s, is interrupted at 1010 s, resumes
at 1070 s and ends at 1960 s.  `Kept` holds of it, so the theorems above are not vacuous:  it infuses the
clinician's bolus for 900 s, and 1 ml above the basal rate. -/
theorem a_bolus :
    ∃ (_ : PortEventFn) (_ : ArrivalFn) (M : WholeSystem.Model) (r : Run (PCA.machine M.pca) 13),
      InOrder r ∧ PO.Correct (PCA.machine M.pca) r ∧
      (r.step 9 = Trans.square_bolus ∧ seconds (birth (r.perf 9)) = 1000) ∧
      r.step 10 = Trans.pb_square ∧ r.step 11 = Trans.pb_square_delivered ∧
      (r.step 12 = Trans.square_delivered ∧ seconds (birth (r.perf 12)) = 1960) ∧
      Kept M.pca (el "tla") r 9 12 (ml 1) 900 (mlph 2) (mlph 600) ∧
      infusing r 9 13 = 900 ∧ volume r 9 12 (mlph 2) = ml 1 := by
  let _ := ModelExists.events
  let _ := ModelExists.arrivals
  have p : ∀ {k}, k < 13 → birth ((run T h).perf k) = moment (at_ k) (first k) :=
    fun hk => perfs_birth T layout hk
  have s : ∀ {k}, k + 1 < 13 → birth ((run T h).stateOcc (k + 1)) = moment (at_ k) (last k + 1) :=
    fun hk => stateOccs_birth T layout hk
  have io : InOrder (run T h) := inOrder_of_layout T layout _ rfl rfl
  have p9 : birth ((run T h).perf 9) = moment 1000 4 := p (by decide)
  have p10 : birth ((run T h).perf 10) = moment 1010 0 := p (by decide)
  have p11 : birth ((run T h).perf 11) = moment 1070 0 := p (by decide)
  have p12 : birth ((run T h).perf 12) = moment 1960 0 := p (by decide)
  have s10 : birth ((run T h).stateOcc 10) = moment 1000 19 := s (k := 9) (by decide)
  have s11 : birth ((run T h).stateOcc 11) = moment 1010 14 := s (k := 10) (by decide)
  have s12 : birth ((run T h).stateOcc 12) = moment 1070 13 := s (k := 11) (by decide)
  have rem : ∀ t, val (env T h) (env T h).square_remaining t =
      realOf ((story T).squareRemaining t) := fun t => by
    simp [val, Get, interpValAt, rateControllerEnv, rateController, access_obj, look]
  have tl : ∀ t, val (env T h) (el "tla") t = realOf ((story T).tla t) := fun t => by
    simp [val, Get, interpValAt, rateControllerEnv, rateController, access_obj, look]
  have rt : ∀ t, commanded (env T h) t = realOf ((story T).rate t) := fun t => by
    simp [commanded, GetIn, interpValAt, rateControllerEnv, port, access_obj, look]
  have K : Kept (env T h) (el "tla") (run T h) 9 12 (ml 1) 900 (mlph 2) (mlph 600) :=
    { negligible := io.negligible
      entered := io.entered
      enters := fun k hk => by
        have hr := layout.room k (by omega); have hl := layout.le k (by omega)
        show seconds _ = seconds _
        rw [s hk, show effectiveEnd ((run T h).perf k) = moment (at_ k) (last k) from
          perfs_end T layout (by omega), moment_seconds T (layout.mem k (by omega)) (by omega),
          moment_seconds T (layout.mem k (by omega)) (by omega)]
      waits := fun k h1 h2 => by
        rw [rem, rem, tl, tl]
        interval_cases k <;> simp only [p10, p11, p12, s10, s11, s12] <;>
          (constructor <;>
            norm_num [story, change_before, change_after, tick T, moment_lt T, real, const, const_apply])
      vtbi := by
        simp [GetIn, interpValAt, rateControllerEnv, port, access_obj, look, vtb, real, const,
          const_apply, realOf_ofReal]
      duration := by
        simp [val, Get, interpValAt, rateControllerEnv, rateController, access_obj, look, sdur, real,
          const, const_apply, realOf_ofReal]
      basal := by
        simp [GetIn, interpValAt, rateControllerEnv, port, access_obj, look, basal, real, const,
          const_apply, realOf_ofReal]
      most := by
        simp [Get, interpValAt, rateControllerEnv, properties, access_obj, look, real, const,
          const_apply, realOf_ofReal]
      starts := by
        rw [rem, tl, s10, p9, moment_seconds T (by simp) (by simp)]
        norm_num [story, change_before, change_after, tick T, moment_lt T, real, const, const_apply,
          realOf_ofReal]
      interrupted := fun k h1 h2 hs => by
        interval_cases k
        · rw [rem, rem, tl, s11, p10, moment_seconds T (by simp) (by simp)]
          norm_num [story, change_before, change_after, tick T, moment_lt T, real, const, const_apply,
            realOf_ofReal]
        · cases hs
      resumes := fun k h1 h2 hs => by
        interval_cases k
        · cases hs
        · rw [rem, rem, tl, s12, p11, moment_seconds T (by simp) (by simp)]
          norm_num [story, change_before, change_after, tick T, moment_lt T, real, const, const_apply,
            realOf_ofReal]
      rate := fun k h1 h2 hs u hu hu' => by
        rw [rt]
        have hf : flow (ml 1) 900 (mlph 2) (mlph 600) = mlph 6 := by
          rw [flow, min_eq_left] <;> norm_num [ml, mlph]
        rw [hf]
        have lt : ∀ {a a' : ℝ} {b b' : ℕ}, a ∈ when_ → b ≤ 32 → a' ∈ when_ → b' ≤ 32 →
            (a < a' ∨ a = a' ∧ b < b') → moment a b < moment a' b' :=
          fun ha hb ha' hb' hh => (moment_lt T ha hb ha' hb').mpr hh
        interval_cases k
        · rw [s10] at hu; rw [p10] at hu'
          have hb : u < moment 1010 8 := hu'.trans_lt (lt (by simp) (by simp) (by simp) (by simp) (by norm_num))
          have ha : ∀ {a b}, a ∈ when_ → b ≤ 32 → (a < 1000 ∨ a = 1000 ∧ b < 19) → ¬ u < moment a b :=
            fun h1 h2 h3 => not_lt.mpr ((lt h1 h2 (by simp) (by simp) h3).le.trans hu)
          rw [story, change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_before hb]
          exact realOf_ofReal _
        · cases hs
        · rw [s12] at hu; rw [p12] at hu'
          have hb : u < moment 1960 5 := hu'.trans_lt (lt (by simp) (by simp) (by simp) (by simp) (by norm_num))
          have ha : ∀ {a b}, a ∈ when_ → b ≤ 32 → (a < 1070 ∨ a = 1070 ∧ b < 13) → ¬ u < moment a b :=
            fun h1 h2 h3 => not_lt.mpr ((lt h1 h2 (by simp) (by simp) h3).le.trans hu)
          rw [story, change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_after (tick T (by simp) (by simp)) (ha (by simp) (by simp) (by norm_num)),
            change_before hb]
          exact realOf_ofReal _ }
  have hno : ∀ k, 9 < k → k < 12 → (run T h).step k ≠ Trans.square_bolus := fun k h1 h2 => by
    interval_cases k <;> intro hs <;> cases hs
  refine ⟨ModelExists.events, ModelExists.arrivals, ModelExists.model h (story T), run T h, io,
    PCA.PCA_correct (env T h) (run T h) fun _ => ⟨rfl, starts_off T h⟩,
    ⟨rfl, by rw [p9, moment_seconds T (by simp) (by simp)]⟩, rfl, rfl,
    ⟨rfl, by rw [p12, moment_seconds T (by simp) (by simp)]⟩, K, ?_, ?_⟩
  · exact (lasts_its_duration K (by decide) (by decide) rfl rfl hno).trans K.duration
  · exact delivers_vtbi K (by decide) (by decide) rfl rfl hno (by norm_num [ml, mlph])

end

end VolumeDelivered
