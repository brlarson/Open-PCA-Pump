import PO
import AT
import StopPump
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# HazardsAnswered:  Alarm_Thread answers every hazard, in the second it is reported

Alarm_Thread hears 27 hazards (`hazards`), the clinician's reset and stop, and `quit`, all in one
state, `normal`.  `AT_correct` says what it does when it takes a transition;  this file, that it takes
the one for each hazard reported:

- `heard_at_once`:  a hazard reported while it is in `normal` is not waited on:  by then it has taken a
  transition, for something reported then or before;
- `answered_alone`:  if nothing else is reported first, or with it, that transition is the hazard's, at
  the very instant;
- `every_hazard_answered`:  whatever else is reported with it, the hazard's own transition is taken in
  the same second, after at most 30 others:  each of the other 28 ports' and, for reset and stop,
  `clear`, given that the run goes on long enough to tell (`GoesOn`);
- `stops_within`, `slows_within`:  so if it is one that stops the pump (`StopPump.stopping`), the pump's
  `halt` arrives within `D` seconds of the report, `D` the most the connections between them take;  and
  if one that slows it (`slowing`), Rate_Controller's `pump_at_KVO_rate` does;
- `halt_within`:  on the way to the pump's `halt`, `D` is one connection's delay.

No example run is given in which all it assumes holds.

## What it assumes

What the generated proofs do not carry of FlatStates and AADL, stated here as hypotheses:

- `Swift`:  a transition takes only microsteps, the next state is entered at its seconds, and
  `clearing`, an execution state, is left at once;
- `Buffered`:  a report waits in its port until its transition takes it, and is taken once;  and `quit`
  is not among those reported;
- `SendsDuring`:  what a transition sends, it sends while it is performed;
- `Within`:  a connection delivers within `D` seconds.  The model gives no `D`:  no requirement says how
  soon the pump must stop, and no thread or connection has a deadline.  It is to be measured.

**Not here:**  how long a hazard lasts before it is reported, which is its sensor's or watcher's
(Flow_Rate_Checker waits 10 s to 5 min to report a wrong flow, iPCA_Properties);  a processor's time to run
the thread, which `Swift` takes to be none;  and that the alarm or warning is announced, where that is
sent only if it has not been already.
-/

namespace HazardsAnswered
open AT

deriving instance DecidableEq for AT.Trans

/-- An event arrives at port `p`. -/
def Arrives (e : Env) (p : Occurrence) (t : Time) : Prop :=
  interpAt (Assert.DSLCond.toCond p) t ∧
    ∃ v : Item, Assert.DSLMem.mem v (GetIn p e.incomingBuffer e.elements t)

/-- What `normal`'s transition `τ` is dispatched on arrives. -/
def Reported (e : Env) (t : Time) : Trans → Prop
  | .md => Arrives e e.max_dose_warning t
  | .bw => Arrives e e.bolus_withheld t
  | .hlv => Arrives e e.hard_limit_violation t
  | .dnl => Arrives e e.drug_not_in_library t
  | .sec => Arrives e e.security_fault t
  | .er => Arrives e e.empty_res t
  | .lr => Arrives e e.low_res t
  | .pf => Arrives e e.priming_failure t
  | .ph => Arrives e e.pump_hpt t
  | .d => Arrives e e.defective_btty t
  | .btlo => Arrives e e.low_battery_warning t
  | .voo => Arrives e e.voltage_oor t
  | .psf => Arrives e e.supply_failure t
  | .bbu => Arrives e e.battery_backup t
  | .np => Arrives e e.no_power t
  | .uso => Arrives e e.upstream_occlusion t
  | .dso => Arrives e e.downstream_occlusion t
  | .bub => Arrives e e.bubble t
  | .door => Arrives e e.door_opened t
  | .ass => Arrives e e.alert_stop_start t
  | .lp => Arrives e e.long_pause t
  | .baso => Arrives e e.basal_overinfusion t
  | .bolo => Arrives e e.bolus_overinfusion t
  | .sbo => Arrives e e.square_bolus_overinfusion t
  | .basu => Arrives e e.basal_underinfusion t
  | .bolu => Arrives e e.bolus_underinfusion t
  | .sbu => Arrives e e.square_bolus_underinfusion t
  | .reset => Arrives e e.cp_reset_alarm t
  | .stop => Arrives e e.stop_button_pressed t
  | .quit_normal => Arrives e e.quit t
  | _ => False

/-- The hazards:  what Alarm_Thread hears, but for the clinician's reset and stop, and `quit`. -/
def hazards : Finset Trans :=
  {.md, .bw, .hlv, .dnl, .sec, .er, .lr, .pf, .ph, .d, .btlo, .voo, .psf, .bbu, .np, .uso, .dso,
   .bub, .door, .ass, .lp, .baso, .bolo, .sbo, .basu, .bolu, .sbu}

/-- All it hears. -/
def heard : Finset Trans := hazards ∪ {.reset, .stop, .quit_normal}

theorem source_heard {τ : Trans} : τ ∈ heard ↔ source τ = .normal := by
  cases τ <;> first
    | exact ⟨fun _ => rfl, fun _ => by decide⟩
    | exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp [source])⟩

theorem card_heard : heard.card = 30 := by decide

variable {e : Env} {n : ℕ} {r : Run (machine e) n}

/-- What dispatches it from `normal`, as VCgen writes it. -/
def Dispatched (e : Env) (t : Time) : Prop :=
    Arrives e e.max_dose_warning t ∨
    Arrives e e.bolus_withheld t ∨
    Arrives e e.hard_limit_violation t ∨
    Arrives e e.drug_not_in_library t ∨
    Arrives e e.security_fault t ∨
    Arrives e e.empty_res t ∨
    Arrives e e.low_res t ∨
    Arrives e e.priming_failure t ∨
    Arrives e e.pump_hpt t ∨
    Arrives e e.defective_btty t ∨
    Arrives e e.low_battery_warning t ∨
    Arrives e e.voltage_oor t ∨
    Arrives e e.supply_failure t ∨
    Arrives e e.battery_backup t ∨
    Arrives e e.no_power t ∨
    Arrives e e.upstream_occlusion t ∨
    Arrives e e.downstream_occlusion t ∨
    Arrives e e.bubble t ∨
    Arrives e e.door_opened t ∨
    Arrives e e.alert_stop_start t ∨
    Arrives e e.long_pause t ∨
    Arrives e e.basal_overinfusion t ∨
    Arrives e e.bolus_overinfusion t ∨
    Arrives e e.square_bolus_overinfusion t ∨
    Arrives e e.basal_underinfusion t ∨
    Arrives e e.bolus_underinfusion t ∨
    Arrives e e.square_bolus_underinfusion t ∨
    Arrives e e.cp_reset_alarm t ∨
    Arrives e e.stop_button_pressed t ∨
    Arrives e e.quit t

theorem dispatched_iff {t : Time} : Dispatched e t ↔ ∃ τ, Reported e t τ := by
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
    · exact ⟨.md, h⟩
    · exact ⟨.bw, h⟩
    · exact ⟨.hlv, h⟩
    · exact ⟨.dnl, h⟩
    · exact ⟨.sec, h⟩
    · exact ⟨.er, h⟩
    · exact ⟨.lr, h⟩
    · exact ⟨.pf, h⟩
    · exact ⟨.ph, h⟩
    · exact ⟨.d, h⟩
    · exact ⟨.btlo, h⟩
    · exact ⟨.voo, h⟩
    · exact ⟨.psf, h⟩
    · exact ⟨.bbu, h⟩
    · exact ⟨.np, h⟩
    · exact ⟨.uso, h⟩
    · exact ⟨.dso, h⟩
    · exact ⟨.bub, h⟩
    · exact ⟨.door, h⟩
    · exact ⟨.ass, h⟩
    · exact ⟨.lp, h⟩
    · exact ⟨.baso, h⟩
    · exact ⟨.bolo, h⟩
    · exact ⟨.sbo, h⟩
    · exact ⟨.basu, h⟩
    · exact ⟨.bolu, h⟩
    · exact ⟨.sbu, h⟩
    · exact ⟨.reset, h⟩
    · exact ⟨.stop, h⟩
    · exact ⟨.quit_normal, h⟩
  · rintro ⟨τ, h⟩
    cases τ
    · exact h.elim
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))))))))))))))))))
    · exact h.elim
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h)))))))))))))))))))))))))))))

/-- `normal`'s transitions' conditions. -/
theorem condition_iff {τ : Trans} (hτ : source τ = .normal) {o : Occurrence} {t : Time} :
    (machine e).condition τ o t ↔
      Reported e t τ ∧ ∀ u ∈ Set.Ico (birth o) t, ¬ Dispatched e u := by
  cases τ <;> first | exact Iff.rfl | exact absurd hτ (by simp [source])

/-- A run's transitions take only microsteps, each state is entered at the seconds of the transition
into it, no later than it is left, and `clearing` is left at once. -/
structure Swift (r : Run (machine e) n) : Prop where
  negligible : ∀ k < n, Negligible (r.perf k)
  enters : ∀ k, k + 1 ≤ n → Microstep (r.perf k) (r.stateOcc (k + 1))
  entered : ∀ k < n, birth (r.stateOcc k) ≤ birth (r.perf k)
  atOnce : ∀ k < n, r.state k = .clearing → seconds (birth (r.perf k)) = seconds (birth (r.stateOcc k))

/-- **A hazard is not waited on.**  When one is reported in `normal`, a transition has been taken, for
something reported by then. -/
theorem heard_at_once {i : ℕ} (hi : i < n) (hs : r.state i = .normal) {τ : Trans}
    {t : Time} (ht : birth (r.stateOcc i) ≤ t) (h : Reported e t τ) :
    birth (r.perf i) ≤ t ∧ source (r.step i) = .normal ∧
      Reported e (birth (r.perf i)) (r.step i) := by
  have hsrc : source (r.step i) = .normal := (r.source_step i hi).trans hs
  have hc := (condition_iff hsrc).mp (r.taken i hi)
  refine ⟨?_, hsrc, hc.1⟩
  by_contra hlt
  exact hc.2 t ⟨ht, not_le.mp hlt⟩ (dispatched_iff.mpr ⟨τ, h⟩)

/-- **Reported alone, it is answered at that instant.** -/
theorem answered_alone (sw : Swift r) {i : ℕ} (hi : i < n) (hs : r.state i = .normal) {τ : Trans}
    {t : Time} (ht : birth (r.stateOcc i) ≤ t) (h : Reported e t τ)
    (hfirst : ∀ u ∈ Set.Ico (birth (r.stateOcc i)) t, ∀ τ', ¬ Reported e u τ')
    (halone : ∀ τ', Reported e t τ' → τ' = τ) : r.step i = τ ∧ birth (r.perf i) = t := by
  obtain ⟨h1, -, h2⟩ := heard_at_once hi hs ht h
  have he : birth (r.perf i) = t := by
    rcases lt_or_eq_of_le h1 with hlt | he
    · exact absurd h2 (hfirst _ ⟨sw.entered i hi, hlt⟩ _)
    · exact he
  exact ⟨halone _ (he ▸ h2), he⟩

/-- How ports hold what is reported, from transition `i` until `τ`'s is taken:  `τ`'s report waits until
then, no other is taken twice in the second, and `quit` is not reported. -/
structure Buffered (r : Run (machine e) n) (i : ℕ) (τ : Trans) : Prop where
  waits : ∀ k, i < k → k ≤ n → r.state k = .normal → (∀ j, i ≤ j → j < k → r.step j ≠ τ) →
    seconds (birth (r.stateOcc k)) = seconds (birth (r.perf i)) →
      Reported e (birth (r.stateOcc k)) τ
  once : ∀ j k, i ≤ j → j < k → k < n → seconds (birth (r.perf j)) = seconds (birth (r.perf i)) →
    seconds (birth (r.perf k)) = seconds (birth (r.perf i)) → r.step j = r.step k →
      r.step j = .clear
  running : ∀ k, i ≤ k → k < n → r.step k ≠ .quit_normal

theorem goes_on (τ : Trans) (h : source τ = .normal ∨ source τ = .clearing) (hq : τ ≠ .quit_normal) :
    target τ = .normal ∨ target τ = .clearing := by
  cases τ <;> simp_all [source, target]

/-- The run goes on long enough to tell:  for 31 transitions, or until Alarm_Thread waits in `normal` with
`τ`'s report not there. -/
def GoesOn (r : Run (machine e) n) (i : ℕ) (τ : Trans) : Prop :=
  i + 30 < n ∨ i < n ∧ r.state n = .normal ∧ ¬ Reported e (birth (r.stateOcc n)) τ

/-- Until the hazard's transition is taken, every one is in the same second. -/
theorem same_second (sw : Swift r) {i : ℕ} (hs : r.state i = .normal) {τ : Trans}
    (b : Buffered r i τ) :
    ∀ k, i ≤ k → k < n → (∀ j, i ≤ j → j < k → r.step j ≠ τ) →
      (r.state k = .normal ∨ r.state k = .clearing) ∧
        seconds (birth (r.perf k)) = seconds (birth (r.perf i)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ _ => ⟨.inl hs, rfl⟩
  | succ k hik ih =>
    intro hkn hno
    have hk' : k < n := Nat.lt_of_succ_lt hkn
    obtain ⟨hst, hsec⟩ := ih hk' fun j h1 h2 => hno j h1 (Nat.lt_succ_of_lt h2)
    have hsrc := r.source_step k hk'
    have htgt := r.target_step k hk'
    have hq := b.running k hik hk'
    have hnext : r.state (k + 1) = .normal ∨ r.state (k + 1) = .clearing := by
      rw [← htgt]
      rw [← hsrc] at hst
      exact goes_on (r.step k) hst hq
    have hent : seconds (birth (r.stateOcc (k + 1))) = seconds (birth (r.perf i)) :=
      (sw.enters k hkn.le).symm.trans ((sw.negligible k hk').symm.trans hsec)
    refine ⟨hnext, ?_⟩
    rcases hnext with hn | hn
    · have hr := b.waits (k + 1) (Nat.lt_succ_of_le hik) hkn.le hn hno hent
      have h1 := (heard_at_once hkn hn le_rfl hr).1
      rw [le_antisymm h1 (sw.entered (k + 1) hkn), hent]
    · rw [sw.atOnce (k + 1) hkn hn, hent]

theorem into_clearing (τ : Trans) (h : target τ = .clearing) : τ = .reset ∨ τ = .stop := by
  cases τ <;> simp_all [target]

theorem from_normal (τ : Trans) (h : source τ = .normal ∨ source τ = .clearing) (hc : τ ≠ .clear) :
    source τ = .normal := by
  cases τ <;> simp_all [source]

/-- `clear` follows reset or stop. -/
theorem before_clear {k : ℕ} (hk : k + 1 < n) (h : r.step (k + 1) = .clear) :
    r.step k = .reset ∨ r.step k = .stop := by
  have h1 := r.source_step (k + 1) hk
  have h2 := r.target_step k (Nat.lt_of_succ_lt hk)
  rw [h] at h1
  exact into_clearing (r.step k) (h2.trans h1.symm)

open Classical in
/-- **Every hazard is answered.**  Reported at `t` in `normal`, with nothing reported before it, however
much is reported with it, its own transition is taken in `t`'s second, after at most 30 others. -/
theorem every_hazard_answered (sw : Swift r) {i : ℕ} (hs : r.state i = .normal)
    {τ : Trans} (hτ : τ ∈ hazards) {t : Time} (ht : birth (r.stateOcc i) ≤ t) (h : Reported e t τ)
    (hfirst : ∀ u ∈ Set.Ico (birth (r.stateOcc i)) t, ∀ τ', ¬ Reported e u τ')
    (b : Buffered r i τ) (hn : GoesOn r i τ) :
    ∃ j, i ≤ j ∧ j ≤ i + 30 ∧ j < n ∧ r.step j = τ ∧ seconds (birth (r.perf j)) = seconds t := by
  have hi : i < n := by rcases hn with hn | hn <;> [omega; exact hn.1]
  obtain ⟨h1, -, h2⟩ := heard_at_once hi hs ht h
  have he : birth (r.perf i) = t := by
    rcases lt_or_eq_of_le h1 with hlt | he
    · exact absurd h2 (hfirst _ ⟨sw.entered i hi, hlt⟩ _)
    · exact he
  by_cases hex : ∃ j, i ≤ j ∧ j ≤ i + 30 ∧ j < n ∧ r.step j = τ
  · obtain ⟨j, hj⟩ := hex
    classical
    let P := fun j => i ≤ j ∧ j ≤ i + 30 ∧ j < n ∧ r.step j = τ
    have hP : P (Nat.find (p := P) ⟨j, hj⟩) := Nat.find_spec (p := P) ⟨j, hj⟩
    refine ⟨Nat.find (p := P) ⟨j, hj⟩, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, ?_⟩
    rw [← he]
    refine (same_second sw hs b _ hP.1 hP.2.2.1 fun l hl1 hl2 hl3 => ?_).2
    exact Nat.find_min (p := P) ⟨j, hj⟩ hl2 ⟨hl1, by have := hP.2.1; omega, by have := hP.2.2.1; omega, hl3⟩
  · exfalso
    by_cases hlong : i + 30 < n
    swap
    · -- it went quiet:  the report still waiting would be there
      obtain ⟨-, hnorm, hnot⟩ := hn.resolve_left hlong
      have hno : ∀ j, i ≤ j → j < n → r.step j ≠ τ := fun j h1 h2 h3 =>
        hex ⟨j, h1, by omega, h2, h3⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hsec := (same_second sw hs b m (by omega) (by omega) fun j h1 h2 => hno j h1 (by omega)).2
      exact hnot (b.waits (m + 1) (by omega) le_rfl hnorm hno
        ((sw.enters m le_rfl).symm.trans ((sw.negligible m (by omega)).symm.trans hsec)))
    have hno : ∀ j, i ≤ j → j ≤ i + 30 → r.step j ≠ τ := fun j h1 h2 h3 =>
      hex ⟨j, h1, h2, by omega, h3⟩
    have hsame : ∀ k, i ≤ k → k ≤ i + 30 →
        (r.state k = .normal ∨ r.state k = .clearing) ∧
          seconds (birth (r.perf k)) = seconds (birth (r.perf i)) := fun k h1 h2 =>
      same_second sw hs b k h1 (by omega) fun j h3 h4 => hno j h3 (by omega)
    -- each of the 31 transitions, but `clear`s, for its port;  each `clear` for reset or stop
    let f : ℕ → Trans ⊕ Trans := fun k =>
      if r.step (i + k) = .clear then .inr (r.step (i + k - 1)) else .inl (r.step (i + k))
    have fc : ∀ k, r.step (i + k) = .clear → f k = .inr (r.step (i + k - 1)) := fun _ h => ite_eq_left h
    have fn : ∀ k, r.step (i + k) ≠ .clear → f k = .inl (r.step (i + k)) := fun _ h => ite_eq_right h
    let T : Finset (Trans ⊕ Trans) :=
      ((heard.erase τ).erase .quit_normal).image .inl ∪ {.inr .reset, .inr .stop}
    have hclear : ∀ k, k ≤ 30 → r.step (i + k) = .clear →
        ∃ l, i + k = l + 1 ∧ i ≤ l ∧ (r.step l = .reset ∨ r.step l = .stop) := by
      intro k hk hc
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have h3 := (r.source_step i hi).trans hs
        rw [show r.step i = .clear from hc] at h3
        exact absurd h3 (by simp [machine, source])
      · refine ⟨i + k - 1, by omega, by omega, before_clear (k := i + k - 1) (by omega) ?_⟩
        rwa [show i + k - 1 + 1 = i + k by omega]
    have hmaps : ∀ k ∈ Finset.range 31, f k ∈ T := by
      intro k hk
      have hk : k ≤ 30 := by have := Finset.mem_range.mp hk; omega
      by_cases hc : r.step (i + k) = .clear
      · obtain ⟨l, hl, -, h3⟩ := hclear k hk hc
        have hl' : i + k - 1 = l := by omega
        rw [fc k hc, hl']
        refine Finset.mem_union_right _ ?_
        rcases h3 with h3 | h3 <;> rw [h3]
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hsrc := r.source_step (i + k) (by omega)
        have hst := (hsame (i + k) (by omega) (by omega)).1
        have hnorm : source (r.step (i + k)) = .normal := by
          rw [← hsrc] at hst
          exact from_normal (r.step (i + k)) hst hc
        rw [fn k hc]
        refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
        exact Finset.mem_erase.mpr ⟨b.running _ (by omega) (by omega), Finset.mem_erase.mpr
          ⟨hno _ (by omega) (by omega), source_heard.mpr hnorm⟩⟩
    have hcard : T.card < (Finset.range 31).card := by
      have h3 : ((heard.erase τ).erase .quit_normal).card = 28 := by
        revert hτ; clear * -; revert τ; decide
      have h4 := Finset.card_union_le (((heard.erase τ).erase .quit_normal).image
        (Sum.inl : Trans → Trans ⊕ Trans)) {Sum.inr .reset, Sum.inr .stop}
      have h5 := Finset.card_image_le (s := (heard.erase τ).erase .quit_normal)
        (f := (Sum.inl : Trans → Trans ⊕ Trans))
      have h6 : ({Sum.inr .reset, Sum.inr .stop} : Finset (Trans ⊕ Trans)).card ≤ 2 :=
        Finset.card_le_two
      rw [Finset.card_range]
      show (((heard.erase τ).erase .quit_normal).image Sum.inl ∪ ({Sum.inr .reset, Sum.inr .stop} : Finset (Trans ⊕ Trans))).card < 31
      omega
    obtain ⟨a, ha, c, hc, hac, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have ha : a ≤ 30 := by have := Finset.mem_range.mp ha; omega
    have hc : c ≤ 30 := by have := Finset.mem_range.mp hc; omega
    -- so two of them are for the same report
    have key : ∀ a c, a ≤ 30 → c ≤ 30 → a < c → f a = f c → False := by
      intro a c ha hc hlt hf
      have honce : ∀ j k, i ≤ j → j < k → k ≤ i + 30 → r.step j = r.step k → r.step j = .clear :=
        fun j k h1 h2 h3 h4 => b.once j k h1 h2 (by omega) (hsame j h1 (by omega)).2
          (hsame k (by omega) h3).2 h4
      by_cases h1 : r.step (i + a) = .clear <;> by_cases h2 : r.step (i + c) = .clear
      · obtain ⟨l, hl, hil, h3⟩ := hclear a ha h1
        obtain ⟨m, hm, -, -⟩ := hclear c hc h2
        rw [fc a h1, fc c h2] at hf
        have hf := Sum.inr.inj hf
        rw [show i + a - 1 = l by omega, show i + c - 1 = m by omega] at hf
        have := honce l m hil (by omega) (by omega) hf
        rcases h3 with h3 | h3 <;> cases h3.symm.trans this
      · rw [fc a h1, fn c h2] at hf; exact absurd hf Sum.inr_ne_inl
      · rw [fn a h1, fc c h2] at hf; exact absurd hf Sum.inl_ne_inr
      · rw [fn a h1, fn c h2] at hf
        exact h1 (honce _ _ (by omega) (by omega) (by omega) (Sum.inl.inj hf))
    rcases Nat.lt_or_gt_of_ne hac with hlt | hlt
    · exact key a c ha hc hlt hf
    · exact key c a hc ha hlt hf.symm

/-! ## How soon -/

/-- Each event at `source` arrives at `target` within `D` seconds:  the connections between them,
their delays together. -/
def Within (D : ℝ) (source target : Occurrence) : Prop :=
  ∀ t : Time, Occurs source t → ∃ u : Time, t ≤ u ∧ seconds u ≤ seconds t + D ∧ SFS.Arrives target u

/-- Of the way from Alarm_Thread to the pump's `halt`, only one connection can delay:  the one between
subsystems, `PCA_Function.i`'s `ha_1`.  The delegations out and in take only microsteps. -/
theorem halt_within {src : Occurrence} (p : StopPump.Path src) {D : ℝ}
    (w : Within D p.ss p.toPump.sa) : Within D src p.toPump.pump := fun t ht =>
  let ⟨a, hta, hsa, ha⟩ := (p.spc.trans p.ap_halt) t ht
  let ⟨b, hab, hb, hb'⟩ := w a ha
  let ⟨c, hbc, hsc, hc⟩ := p.toPump.h b hb'
  ⟨c, (hta.trans hab).trans hbc, by rw [hsc, ← hsa]; exact hb, hc⟩

/-- When one of `τs` is taken, an event is sent at `p` while it is performed. -/
def SendsDuring (r : Run (machine e) n) (τs : List Trans) (p : Occurrence) : Prop :=
  ∀ k < n, r.step k ∈ τs →
    ∃ t, birth (r.perf k) ≤ t ∧ t ≤ effectiveEnd (r.perf k) ∧ Occurs p t

theorem arrives_within (sw : Swift r) {τs : List Trans} {p q : Occurrence} {D : ℝ}
    (sd : SendsDuring r τs p) (w : Within D p q) {k : ℕ} (hk : k < n) (h : r.step k ∈ τs) :
    ∃ u, birth (r.perf k) ≤ u ∧ seconds u ≤ seconds (birth (r.perf k)) + D ∧ SFS.Arrives q u := by
  obtain ⟨t, h1, h2, h3⟩ := sd k hk h
  obtain ⟨u, h4, h5, h6⟩ := w t h3
  refine ⟨u, h1.trans h4, ?_, h6⟩
  rwa [seconds_eq_of_within (sw.negligible k hk) h1 h2] at h5

/-- The hazards for which the pump is slowed to the KVO rate.  (`StopPump.stopping`:  those that stop
it.)  Not here:  an inactive clinician (`lp`), for whom it is slowed only if it is pumping. -/
def slowing : List Trans := [.md, .lr, .btlo, .baso, .bolo, .sbo]

/-- **From a hazard that stops the pump to its `halt`:  at most the connections' delay.** -/
theorem stops_within (sw : Swift r) {i : ℕ} (hs : r.state i = .normal)
    {τ : Trans} (hτ : τ ∈ StopPump.stopping) {t : Time} (ht : birth (r.stateOcc i) ≤ t)
    (h : Reported e t τ)
    (hfirst : ∀ u ∈ Set.Ico (birth (r.stateOcc i)) t, ∀ τ', ¬ Reported e u τ')
    (b : Buffered r i τ) (hn : GoesOn r i τ)
    (sd : SendsDuring r StopPump.stopping e.stop_pumping_completely)
    {halt : Occurrence} {D : ℝ} (w : Within D e.stop_pumping_completely halt) :
    ∃ u, seconds t ≤ seconds u ∧ seconds u ≤ seconds t + D ∧ SFS.Arrives halt u := by
  have hh : τ ∈ hazards := by revert hτ; clear * -; revert τ; decide
  obtain ⟨j, -, -, hj, h1, h2⟩ := every_hazard_answered sw hs hh ht h hfirst b hn
  obtain ⟨u, h3, h4, h5⟩ := arrives_within sw sd w hj (h1 ▸ hτ)
  exact ⟨u, h2 ▸ seconds_le_of_le h3, h2 ▸ h4, h5⟩

/-- **From a hazard that slows the pump to Rate_Controller's `pump_at_KVO_rate`**, which it hears while it
infuses, primes or waits (`NetworkKVO.alarms_heard`):  the same. -/
theorem slows_within (sw : Swift r) {i : ℕ} (hs : r.state i = .normal)
    {τ : Trans} (hτ : τ ∈ slowing) {t : Time} (ht : birth (r.stateOcc i) ≤ t)
    (h : Reported e t τ)
    (hfirst : ∀ u ∈ Set.Ico (birth (r.stateOcc i)) t, ∀ τ', ¬ Reported e u τ')
    (b : Buffered r i τ) (hn : GoesOn r i τ)
    (sd : SendsDuring r slowing e.pump_at_KVO_rate)
    {kvo : Occurrence} {D : ℝ} (w : Within D e.pump_at_KVO_rate kvo) :
    ∃ u, seconds t ≤ seconds u ∧ seconds u ≤ seconds t + D ∧ SFS.Arrives kvo u := by
  have hh : τ ∈ hazards := by revert hτ; clear * -; revert τ; decide
  obtain ⟨j, -, -, hj, h1, h2⟩ := every_hazard_answered sw hs hh ht h hfirst b hn
  obtain ⟨u, h3, h4, h5⟩ := arrives_within sw sd w hj (h1 ▸ hτ)
  exact ⟨u, h2 ▸ seconds_le_of_le h3, h2 ▸ h4, h5⟩

end HazardsAnswered
