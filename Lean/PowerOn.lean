import PO
import PCA
import BT
import SYS
import StopButton
import NetworkKVO
import Flushing
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PowerOn:  from the power switch to infusing, and only that way

Boss_Thread (`BT.lean`) leads the clinician through use case UC1, and tells Rate_Controller
(`PCA.lean`) when to prime and when to infuse.  This file puts the two together:

- `only_way`:  in every run of Boss_Thread from the power switch, if it is infusing
  (`UC1_15_continue_basal`), it has done UC1's 16 steps (`way`), in that order, and at each what
  the use case waits for had come (`needs`):  the power-on self-test done, the clinician's, patient's and
  prescription's authentication passed, the prescription found okay, the door closed and then 20 s to
  attach the tube, 'start' to prime, 'stop', and 'start' to infuse;
- `never_resumes_after_alarm`, `never_resumes_after_max_dose`:  once told of an alarm or warning that holds the
  pump at the KVO rate or stops it, Boss_Thread is never again infusing, or where the start button would
  resume;
- `infuses_only_after`:  Rate_Controller, in every run from `powerOn`, infuses only if a prescription came
  first, both bolus rates were above 0, and it has since primed and been told to infuse;
- `begin_infusion_reaches` .. `end_flushing_reaches`:  what Boss_Thread sends on those steps, and on the
  stop, start and flush buttons after them, arrives at Rate_Controller, `begin_infusion` with
  `RxOKAY` true, as that port assumes;
- `start_up`:  Rate_Controller, told those things in that order with nothing else reported when it hears
  them, is infusing after six transitions, and the rate it sends is the basal rate's;
- `stop_button_acts`, `start_button_acts`, `flush_button_acts`:  each button, on Boss_Thread's part and
  then Rate_Controller's.

Until 2026-12-29 nothing was proved of Boss_Thread, and these stopped at Rate_Controller's ports.

## What this does not say

- That the clinician does as displayed, or that the parts Boss_Thread waits for answer:  `only_way` says
  what must have happened, not that it will.
- That an event that arrives waits in its port's buffer until heard:  assumed (`Queued`).
- How long it takes:  the model gives no latency.
-/

namespace PowerOn

/-! ## Boss_Thread -/

/-- UC1, normal operation, from the power switch to infusing. -/
def way : ℕ → BT.Trans
  | 0 => .UC1_1 | 1 => .EC4b | 2 => .UC1_2 | 3 => .UC1_3 | 4 => .UC1_3a | 5 => .UC1_4 | 6 => .UC1_5
  | 7 => .UC1_6 | 8 => .UC1_7 | 9 => .UC1_8 | 10 => .UC1_9c | 11 => .UC1_10 | 12 => .UC1_11
  | 13 => .UC1_12 | 14 => .UC1_13 | _ => .UC1_15

/-- How far along it a state is;  16, infusing, or stopped by the button since.  The clinician found
inactive (EC24), it is as far as the step that was waiting. -/
def stage : BT.State → Option ℕ
  | .UC1_1_press_power_switch => some 0
  | .EC4_POST => some 1
  | .UC1_2_make_sound => some 2
  | .UC1_3_display_scan_badge => some 3
  | .UC1_3_do_scan => some 4
  | .UC1_4_authenticate_clinician => some 5
  | .UC1_5_display_scan_wristband | .EC24_wristband => some 6
  | .UC1_6_authenticate_patient => some 7
  | .UC1_7_display_scan_Rx | .EC24_label => some 8
  | .UC1_8_authenticate_Rx => some 9
  | .UC1_9_drug_check | .EC24_check => some 10
  | .UC1_10_display_insert_vial | .EC24_vial => some 11
  | .UC1_11_display_attach_tube => some 12
  | .UC1_12_display_prime_pump | .EC24_prime => some 13
  | .UC1_12_prime_start => some 14
  | .UC1_13_display_insert_needle | .EC24_needle => some 15
  | .UC1_15_continue_basal | .UC1_16_stop_button_pressed => some 16
  | _ => none

/-- An event arrives at Boss_Thread's port `p`. -/
def Hears (e : BT.Env) (p : Occurrence) (t : Time) : Prop :=
  interpAt (Assert.DSLCond.toCond p) t ∧
    ∃ v : Item, Assert.DSLMem.mem v (GetIn p e.incomingBuffer e.elements t)

/-- What each step waits for. -/
def needs (e : BT.Env) (t : Time) : BT.Trans → Prop
  | .EC4b => Hears e e.post_done t
  | .UC1_2 => Hears e e.stop_button_pressed t
  | .UC1_3a | .UC1_5 | .UC1_7 => Hears e e.scan_done t
  | .UC1_4 | .UC1_6 | .UC1_8 => Hears e e.authentication_pass t
  | .UC1_9c | .EC24_check_okay => Hears e e.prescription_okay t
  | .UC1_10 => Hears e e.door_closed t
  | .UC1_11 => TimedOut {e.door_closed} (20.0 : ℝ) t
  | .UC1_12 | .UC1_15 | .UC7 | .UC5 | .EC13_start | .EC20_start | .KVO_start => Hears e e.start_button_pressed t
  | .UC1_13 | .UC1_16 | .UC8_5 | .EC13_stop | .EC20_stop | .KVO_stop => Hears e e.stop_button_pressed t
  | .UC8_4 => Hears e e.flush_button_pressed t
  | .UC1_3_rescan => TimedOut {e.do_scan} (60.0 : ℝ) t
  | .EC24_wristband_pause | .EC24_label_pause | .EC24_vial_pause | .EC24_prime_pause
  | .EC24_needle_pause => TimedOut {e.display_message} (180.0 : ℝ) t
  | .EC24_check_pause => TimedOut {e.check_prescription} (180.0 : ℝ) t
  | .EC24_wristband_resume | .EC24_label_resume | .EC24_check_resume | .EC24_vial_resume
  | .EC24_prime_resume | .EC24_needle_resume => Hears e e.authentication_pass t
  | .EC20 | .EC13_low | .KVO_low => Hears e e.low_reservoir t
  | .EC21 | .EC13_empty | .EC20_empty | .KVO_empty => Hears e e.empty_reservoir t
  | .KVO | .KVO_after_stop => Hears e e.pump_at_KVO_rate t
  | .Halt | .Halt_after_stop | .EC13_halt | .EC20_halt | .KVO_halt => Hears e e.stop_pumping_completely t
  | .EC13 | .EC13_after_stop => Hears e e.at_max_drug_per_hour t
  | _ => True

variable {e : BT.Env} {ep : PCA.Env}

theorem needs_of {τ : BT.Trans} {o : Occurrence} {t : Time} (h : BT.condition e τ o t) :
    needs e t τ := by
  cases τ <;> first | trivial | exact h.1

/-- What carries out UC1's `k`th step:  `way k`, or, for the prescription's approval, `EC24_check_okay`,
which hears it just as the clinician is found inactive. -/
def Does (k : ℕ) (τ : BT.Trans) : Prop := τ = way k ∨ (k = 10 ∧ τ = .EC24_check_okay)

theorem one_way_in (τ : BT.Trans) (m : ℕ) (h : stage (BT.target τ) = some m) :
    stage (BT.source τ) = some m ∨
      ∃ k, m = k + 1 ∧ stage (BT.source τ) = some k ∧ Does k τ ∧ k < 16 := by
  cases τ <;> cases h <;> first
    | exact .inl rfl
    | exact .inr ⟨_, rfl, rfl, .inl rfl, by decide⟩
    | exact .inr ⟨_, rfl, rfl, .inr ⟨rfl, rfl⟩, by decide⟩

/-- **The way.**  Wherever along it Boss_Thread is, it has done each of UC1's steps before, in order:
the `k`th at `f k`. -/
theorem so_far {n : ℕ} (r : Run (BT.machine e) n) (h0 : r.state 0 = .UC1_1_press_power_switch) :
    ∀ i ≤ n, ∀ m, stage (r.state i) = some m →
      ∃ f : ℕ → ℕ, (∀ k < m, f k < i ∧ Does k (r.step (f k))) ∧ ∀ j k, j < k → k < m → f j < f k := by
  intro i
  induction i with
  | zero =>
    intro _ m hm
    rw [h0] at hm
    obtain rfl : 0 = m := Option.some.inj hm
    exact ⟨id, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ k _ hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ i ih =>
    intro hi m hm
    have hi' : i < n := hi
    rw [← r.target_step i hi'] at hm
    have hs := r.source_step i hi'
    rcases one_way_in _ m hm with h | ⟨k, rfl, h, hw, -⟩
    · -- it stays where it was
      obtain ⟨f, h1, h2⟩ := ih hi'.le m (hs ▸ h)
      exact ⟨f, fun k hk => ⟨Nat.lt_succ_of_lt (h1 k hk).1, (h1 k hk).2⟩, h2⟩
    · obtain ⟨f, h1, h2⟩ := ih hi'.le k (hs ▸ h)
      refine ⟨Function.update f k i, fun l hl => ?_, fun j l hjl hl => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · rw [Function.update_of_ne hl.ne]
          exact ⟨Nat.lt_succ_of_lt (h1 l hl).1, (h1 l hl).2⟩
        · rw [Function.update_self]
          exact ⟨Nat.lt_succ_self i, hw⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · rw [Function.update_of_ne hl.ne, Function.update_of_ne (hjl.trans hl).ne]
          exact h2 j l hjl hl
        · rw [Function.update_self, Function.update_of_ne hjl.ne]
          exact (h1 j hjl).1

/-- **The only way to infusing.**  If Boss_Thread is infusing, it came by the whole of UC1:  it did each of
its 16 steps, in order, and each had what it waits for.  Between them it may have asked for the badge
again (`UC1_3_rescan`), or found the clinician inactive (EC24, `Inactivity.lean`). -/
theorem only_way {n : ℕ} (r : Run (BT.machine e) n) (h0 : r.state 0 = .UC1_1_press_power_switch)
    {i : ℕ} (hi : i ≤ n) (h : r.state i = .UC1_15_continue_basal) :
    ∃ f : ℕ → ℕ, (∀ k < 16, f k < i ∧ Does k (r.step (f k)) ∧
        needs e (birth (r.perf (f k))) (r.step (f k))) ∧
      ∀ j k, j < k → k < 16 → f j < f k := by
  obtain ⟨f, h1, h2⟩ := so_far r h0 i hi 16 (by rw [h]; rfl)
  exact ⟨f, fun k hk => ⟨(h1 k hk).1, (h1 k hk).2,
    needs_of (r.taken (f k) (lt_of_lt_of_le (h1 k hk).1 hi))⟩, h2⟩

/-! ## An alarm that holds the pump at the KVO rate, or stops it, ends the infusion -/

/-- Boss_Thread's states once the infusion is over, or, held at the KVO rate, will be when the stop button is
pressed (the maximum drug per hour, EC13, a low reservoir, EC20, or another alarm's or warning's). -/
def ending : BT.State → Prop
  | .EC13_KVO_until_stop | .EC20_KVO_until_stop | .KVO_until_stop
  | .UC1_17_display_remove_needle | .UC1_17_remove_needle
  | .UC8_2_display_replace_vial | .UC8_5_flushing | .UC1_18_display_remove_vial
  | .UC1_19_display_turn_off_pump | .Power_Down => True
  | _ => False

theorem ending_stays (τ : BT.Trans) (h : ending (BT.source τ)) : ending (BT.target τ) := by
  cases τ <;> first | trivial | exact h.elim

/-- Once in one of them, Boss_Thread is never again infusing, or stopped where the start button would
resume, for the rest of the run. -/
theorem never_resumes {n : ℕ} (r : Run (BT.machine e) n) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) (h : ending (r.state i)) :
    r.state j ≠ .UC1_15_continue_basal ∧ r.state j ≠ .UC1_16_stop_button_pressed := by
  have hk : ending (r.state j) := by
    induction j, hij using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      have hk : k < n := hj
      have hs : BT.source (r.step k) = r.state k := r.source_step k hk
      have ht : BT.target (r.step k) = r.state (k + 1) := r.target_step k hk
      rw [← ht]
      exact ending_stays _ (by rw [hs]; exact ih hk.le)
  constructor <;> intro hs <;> rw [hs] at hk <;> exact hk

/-- What Boss_Thread does on being told, infusing or stopped, of an alarm or warning that holds the pump at the
KVO rate or stops it. -/
def OfAlarm : BT.Trans → Prop
  | .EC13 | .EC20 | .EC21 | .KVO | .Halt | .EC13_after_stop | .KVO_after_stop | .Halt_after_stop => True
  | _ => False

/-- **No infusion after an alarm.**  Once told, infusing or stopped, of an alarm or warning that holds the pump
at the KVO rate or stops it, Boss_Thread is never again infusing, or where the start button would resume:
the start button, at the KVO rate or after the stop, resumes nothing. -/
theorem never_resumes_after_alarm {n : ℕ} (r : Run (BT.machine e) n) {i j : ℕ} (hij : i < j)
    (hj : j ≤ n) (h : OfAlarm (r.step i)) :
    r.state j ≠ .UC1_15_continue_basal ∧ r.state j ≠ .UC1_16_stop_button_pressed := by
  refine never_resumes r (Nat.succ_le_of_lt hij) hj ?_
  have ht : BT.target (r.step i) = r.state (i + 1) := r.target_step i (lt_of_lt_of_le hij hj)
  have key : ∀ τ : BT.Trans, OfAlarm τ → ending (BT.target τ) := by
    intro τ hτ
    cases τ <;> first | trivial | exact hτ.elim
  rw [← ht]
  exact key _ h

/-- The maximum drug per hour (EC13), in particular. -/
theorem never_resumes_after_max_dose {n : ℕ} (r : Run (BT.machine e) n) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) (h : r.state i = .EC13_KVO_until_stop) :
    r.state j ≠ .UC1_15_continue_basal ∧ r.state j ≠ .UC1_16_stop_button_pressed :=
  never_resumes r hij hj (by rw [h]; trivial)

/-! ## What it tells Rate_Controller -/

/-- Boss_Thread's event connections to Rate_Controller (`iPCA_Operation.sysml`'s `bi`, `hi`, `bpr`,
`epr`, `bfl` and `efl`). -/
structure Paths (e : BT.Env) (ep : PCA.Env) : Prop where
  bi : EventConnectionSemantics e.begin_infusion ep.begin_infusion
  hi : EventConnectionSemantics e.halt_infusion ep.halt_infusion
  bpr : EventConnectionSemantics e.begin_priming ep.begin_priming
  epr : EventConnectionSemantics e.end_priming ep.end_priming
  bfl : EventConnectionSemantics e.begin_flushing ep.begin_flushing
  efl : EventConnectionSemantics e.end_flushing ep.end_flushing

/-- `Operation_Thread_Group.i`'s `bi` reads Boss_Thread's ghost. -/
structure Wiring (e : BT.Env) (eg : SYS.Operation_Thread_Group_i.Env) : Prop where
  iPCA_Assertions : eg.iPCA_Assertions = e.iPCA_Assertions
  RxOKAY : eg.RxOKAY = e.RxOKAY

variable {n : ℕ} {r : Run (BT.machine e) n}

/-- A run from the power switch. -/
def FromSwitch (r : Run (BT.machine e) n) : Prop :=
  0 < n → r.state 0 = BT.State.UC1_1_press_power_switch ∧
    BT.assertion e .UC1_1_press_power_switch (birth (r.perf 0))

/-- `begin_infusion`:  for a prescription found okay, and on 'start'.  `RxOKAY` holds when it is
sent, as Rate_Controller's port assumes. -/
theorem begin_infusion_reaches (c : Paths e ep) {eg : SYS.Operation_Thread_Group_i.Env}
    (w : Wiring e eg) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC1_9c ∨ r.step i = BT.Trans.UC1_15 ∨ r.step i = BT.Trans.UC7 ∨
      r.step i = BT.Trans.UC5 ∨ r.step i = BT.Trans.EC24_check_okay) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .bi () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.begin_infusion u := by
  obtain ⟨snd, ho, hM⟩ : ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧
      BT.M_UC1_10_display_insert_vial e (birth snd) := by
    rcases h with h | h | h | h | h
    · exact BT.«sends:UC1_9c.4» e r h0 hi h
    · exact BT.«sends:UC1_15.2» e r h0 hi h
    · exact BT.«sends:UC7.2» e r h0 hi h
    · exact BT.«sends:UC5.2» e r h0 hi h
    · exact BT.«sends:EC24_check_okay.2» e r h0 hi h
  refine ⟨snd, ?_, c.bi _ ho⟩
  simp only [SYS.Operation_Thread_Group_i.target, w.iPCA_Assertions, w.RxOKAY]
  exact hM

theorem begin_priming_reaches (c : Paths e ep) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC1_12) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.begin_priming u :=
  let ⟨snd, ho⟩ := BT.«sends:UC1_12.4» e r h0 hi h
  ⟨snd, c.bpr _ ho⟩

/-- `end_priming`, on 'stop', or when priming fails. -/
theorem end_priming_reaches (c : Paths e ep) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC1_13 ∨ r.step i = BT.Trans.EC6) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.end_priming u := by
  obtain ⟨snd, ho⟩ : ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) := by
    rcases h with h | h
    · exact BT.«sends:UC1_13.4» e r h0 hi h
    · exact BT.«sends:EC6.3» e r h0 hi h
  exact ⟨snd, c.epr _ ho⟩

/-- `halt_infusion`, on 'stop' while infusing. -/
theorem halt_infusion_reaches (c : Paths e ep) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC1_16) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.halt_infusion u :=
  let ⟨snd, ho⟩ := BT.«sends:UC1_16.2» e r h0 hi h
  ⟨snd, c.hi _ ho⟩

theorem begin_flushing_reaches (c : Paths e ep) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC8_4) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.begin_flushing u :=
  let ⟨snd, ho⟩ := BT.«sends:UC8_4.4» e r h0 hi h
  ⟨snd, c.bfl _ ho⟩

theorem end_flushing_reaches (c : Paths e ep) (h0 : FromSwitch r) {i : ℕ} (hi : i < n)
    (h : r.step i = BT.Trans.UC8_5) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives ep.end_flushing u :=
  let ⟨snd, ho⟩ := BT.«sends:UC8_5.4» e r h0 hi h
  ⟨snd, c.efl _ ho⟩

/-! ## Rate_Controller -/

section RateController
open PCA StopButton

variable {n : ℕ} {r : Run (PCA.machine ep) n}

/-- How far a state is from `powerOn`;  6, infusing, or a clinician's bolus requested. -/
def level : PCA.State → Option ℕ
  | .powerOn => some 0
  | .WaitForRx => some 1
  | .CheckPBR => some 2
  | .RxApproved => some 3
  | .Priming => some 4
  | .WaitForStart => some 5
  | .PumpBasalRate | .PumpPatientButtonVTBI | .CheckDuration | .PumpCCBRate | .ButtonDuringSquare
  | .PumpKVORate | .PumpNetworkKVORate => some 6
  | _ => none

/-- What must have happened by transition `i` to be at each. -/
def past (r : Run (PCA.machine ep) n) (i : ℕ) : ℕ → Prop
  | 0 => i = 0
  | 1 => i = 1 ∧ r.step 0 = Trans.go
  | 2 => i = 2 ∧ r.step 0 = Trans.go ∧ r.step 1 = Trans.rxo
  | 3 => i = 3 ∧ r.step 0 = Trans.go ∧ r.step 1 = Trans.rxo ∧ r.step 2 = Trans.pbrok
  | 4 | 5 => 4 ≤ i ∧ r.step 0 = Trans.go ∧ r.step 1 = Trans.rxo ∧ r.step 2 = Trans.pbrok ∧
      r.step 3 = Trans.rxpri
  | _ => 4 ≤ i ∧ r.step 0 = Trans.go ∧ r.step 1 = Trans.rxo ∧ r.step 2 = Trans.pbrok ∧
      r.step 3 = Trans.rxpri ∧ ∃ j, 4 ≤ j ∧ j < i ∧ r.step j = Trans.sap

/-- Rate_Controller's ways in, by level. -/
theorem ways_in (τ : Trans) :
    level (target τ) = none ∨
    (level (source τ) = some 0 ∧ τ = .go ∧ level (target τ) = some 1) ∨
    (level (source τ) = some 1 ∧ τ = .rxo ∧ level (target τ) = some 2) ∨
    (level (source τ) = some 2 ∧ τ = .pbrok ∧ level (target τ) = some 3) ∨
    (level (source τ) = some 3 ∧ τ = .rxpri ∧ level (target τ) = some 4) ∨
    ((level (source τ) = some 4 ∨ level (source τ) = some 5 ∨ level (source τ) = some 6) ∧
      (level (target τ) = some 4 ∨ level (target τ) = some 5)) ∨
    (level (source τ) = some 5 ∧ τ = .sap ∧ level (target τ) = some 6) ∨
    (level (source τ) = some 6 ∧ level (target τ) = some 6) := by
  cases τ <;> simp [source, target, level]

theorem history (h0 : r.state 0 = State.powerOn) :
    ∀ i ≤ n, ∀ m, level (r.state i) = some m → past r i m := by
  intro i
  induction i with
  | zero =>
    intro _ m hm
    rw [h0] at hm
    obtain rfl : 0 = m := Option.some.inj hm
    exact rfl
  | succ i ih =>
    intro hi m hm
    have hi' : i < n := hi
    rw [← r.target_step i hi'] at hm
    have hs := r.source_step i hi'
    have ih := ih hi'.le
    rw [← hs] at ih
    change level (target (r.step i)) = some m at hm
    change ∀ m, level (source (r.step i)) = some m → past r i m at ih
    rcases ways_in (r.step i) with h | ⟨h, ht, h'⟩ | ⟨h, ht, h'⟩ | ⟨h, ht, h'⟩ | ⟨h, ht, h'⟩ |
        ⟨h, h'⟩ | ⟨h, ht, h'⟩ | ⟨h, h'⟩
    · rw [h] at hm; exact absurd hm (by simp)
    · obtain rfl : 1 = m := Option.some.inj (h'.symm.trans hm)
      obtain rfl : i = 0 := ih 0 h
      exact ⟨rfl, ht⟩
    · obtain rfl : 2 = m := Option.some.inj (h'.symm.trans hm)
      obtain ⟨rfl, a⟩ : i = 1 ∧ _ := ih 1 h
      exact ⟨rfl, a, ht⟩
    · obtain rfl : 3 = m := Option.some.inj (h'.symm.trans hm)
      obtain ⟨rfl, a, b⟩ : i = 2 ∧ _ := ih 2 h
      exact ⟨rfl, a, b, ht⟩
    · obtain rfl : 4 = m := Option.some.inj (h'.symm.trans hm)
      obtain ⟨rfl, a, b, c⟩ : i = 3 ∧ _ := ih 3 h
      exact ⟨le_rfl, a, b, c, ht⟩
    · have key : 4 ≤ i + 1 ∧ r.step 0 = Trans.go ∧ r.step 1 = Trans.rxo ∧ r.step 2 = Trans.pbrok ∧
          r.step 3 = Trans.rxpri := by
        rcases h with h | h | h
        · obtain ⟨a, b⟩ : 4 ≤ i ∧ _ := ih 4 h; exact ⟨by omega, b⟩
        · obtain ⟨a, b⟩ : 4 ≤ i ∧ _ := ih 5 h; exact ⟨by omega, b⟩
        · obtain ⟨a, b, c, d, f, -⟩ : 4 ≤ i ∧ _ := ih 6 h; exact ⟨by omega, b, c, d, f⟩
      rcases h' with h' | h' <;> (rw [h'] at hm; obtain rfl := Option.some.inj hm; exact key)
    · obtain rfl : 6 = m := Option.some.inj (h'.symm.trans hm)
      obtain ⟨a, b, c, d, f⟩ : 4 ≤ i ∧ _ := ih 5 h
      exact ⟨by omega, b, c, d, f, i, a, by omega, ht⟩
    · obtain rfl : 6 = m := Option.some.inj (h'.symm.trans hm)
      obtain ⟨a, b, c, d, f, j, h1, h2, h3⟩ : 4 ≤ i ∧ _ := ih 6 h
      exact ⟨by omega, b, c, d, f, j, h1, by omega, h3⟩

theorem zero_lt {x : ℝ} (h : Assert.DSLLt.lt (0 : ℕ) x) : 0 < x := by
  have h : ((0 : ℕ) : ℝ) < x := h
  rwa [Nat.cast_zero] at h

/-- **It infuses only after UC1.**  In every run from `powerOn`, if Rate_Controller infuses, a
prescription had come (`begin_infusion`), both bolus rates were above 0, it had primed
(`begin_priming`), and then been told to infuse. -/
theorem infuses_only_after (h0 : r.state 0 = State.powerOn) {i : ℕ} (hi : i ≤ n)
    (h : infusing (r.state i)) :
    Arrives ep ep.begin_infusion (birth (r.perf 1)) ∧
      0 < realOf (GetIn ep.patient_bolus_rate ep.itm ep.value (birth (r.perf 2))) ∧
      0 < realOf (GetIn ep.square_bolus_rate ep.itm ep.value (birth (r.perf 2))) ∧
      Arrives ep ep.begin_priming (birth (r.perf 3)) ∧
      ∃ j, 4 ≤ j ∧ j < i ∧ Arrives ep ep.begin_infusion (birth (r.perf j)) := by
  have hl : level (r.state i) = some 6 := by
    revert h; generalize r.state i = s; intro h; cases h <;> rfl
  obtain ⟨a, -, b, c, d, j, h1, h2, h3⟩ : 4 ≤ i ∧ _ := history h0 i hi 6 hl
  have t1 := r.taken 1 (by omega)
  have t2 := r.taken 2 (by omega)
  have t3 := r.taken 3 (by omega)
  have t4 := r.taken j (by omega)
  rw [b] at t1; rw [c] at t2; rw [d] at t3; rw [h3] at t4
  exact ⟨t1.1, zero_lt t2.1, zero_lt t2.2, t3.1, j, h1, h2, t4.1⟩

/-! ### What it hears it acts on -/

/-- The states that wait to be told something. -/
def waits : PCA.State → Prop
  | .powerOn | .CheckPBR | .Crash | .CheckDuration => False
  | _ => True

/-- What each waits for. -/
def Told (e : PCA.Env) (o : Occurrence) (t : Time) : PCA.State → Prop
  | .WaitForRx => Arrives e e.begin_infusion t
  | .RxApproved => Arrives e e.begin_priming t
  | s => Dispatches e o t s

theorem told_when {τ : Trans} (hw : waits (source τ)) {o : Occurrence} {t : Time}
    (h : condition ep τ o t) : Told ep o t (source τ) := by
  cases τ <;> first
    | exact hw.elim
    | exact h.1
    | exact .inl h.1
    | exact .inr (.inl h.1)
    | exact .inr (.inr (.inl h.1))
    | exact .inr (.inr (.inr (.inl h.1)))
    | exact .inr (.inr (.inr (.inr (.inl h.1))))
    | exact .inr (.inr (.inr (.inr (.inr (.inl h.1)))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h.1))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h.1))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr h.1)))))
    | exact .inr (.inr (.inr (.inr (.inr h.1))))
    | exact .inr (.inr (.inr (.inr h.1)))
    | exact .inr (.inr (.inr h.1))
    | exact .inr (.inr h.1)

theorem not_told_before {τ : Trans} (hw : waits (source τ)) {o : Occurrence} {t : Time}
    (h : condition ep τ o t) : ∀ u ∈ Set.Ico (birth o) t, ¬ Told ep o u (source τ) := by
  cases τ <;> first | exact hw.elim | exact h.2

/-- **What it hears, it acts on at once.**  When `τ` may be taken from the state it is in, entered by
then, and nothing else may, `τ` is what it takes, at that instant. -/
theorem acts {k : ℕ} (hk : k < n) {τ : Trans} (hs : r.state k = source τ) (hw : waits (source τ))
    (hent : birth (r.stateOcc k) ≤ birth (r.perf k)) {t : Time} (ht : birth (r.stateOcc k) ≤ t)
    (h : condition ep τ (r.stateOcc k) t)
    (halone : ∀ τ', source τ' = source τ → condition ep τ' (r.stateOcc k) t → τ' = τ) :
    r.step k = τ ∧ birth (r.perf k) = t := by
  have hsrc : source (r.step k) = source τ := (r.source_step k hk).trans hs
  have hc : condition ep (r.step k) (r.stateOcc k) (birth (r.perf k)) := r.taken k hk
  have hw' : waits (source (r.step k)) := hsrc ▸ hw
  have he : birth (r.perf k) = t := by
    rcases lt_trichotomy (birth (r.perf k)) t with hlt | he | hlt
    · exact absurd (hsrc ▸ told_when hw' hc) (not_told_before hw h _ ⟨hent, hlt⟩)
    · exact he
    · exact absurd (hsrc ▸ told_when hw h) (hsrc ▸ not_told_before hw' hc _ ⟨ht, hlt⟩)
  exact ⟨halone _ hsrc (he ▸ hc), he⟩

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable in
open PCA_2.Rate_Controller.i in
/-- **'Start' infuses at the basal rate:**  whenever `sap` is taken, the infusion flow rate is sent, and
the value sent is the basal rate's. -/
theorem start_sends_basal
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion ep .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.sap) :
    ∃ snd : Occurrence, «sem:sap.4» ep snd ∧
      realOf (GetIn ep.infusion_flow_rate ep.itm ep.value (birth snd)) =
        realOf (Get ep.Rate_Controller ep.BASAL_RATE (birth snd)) := by
  have hp := r.performs i hi
  have hP : (machine ep).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct ep r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine ep).pre Trans.sap (r.stateOcc i) t → («sap.1/Q» ep) t := fun t h => («sap.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ep.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:sap.1» ep a1 hs1 p1)
  have p3 := hc2 («tri:sap.2» ep a2 hs2 p2)
  have p4 := hc3 («tri:sap.3» ep a3 hs3 p3)
  exact ⟨a4, hs4, NetworkKVO.basal_of p4⟩

theorem from_one {τ : Trans} :
    (source τ = .powerOn → τ = .go) ∧ (source τ = .WaitForRx → τ = .rxo) ∧
      (source τ = .CheckPBR → τ = .pbr0 ∨ τ = .pbrok) ∧ (source τ = .RxApproved → τ = .rxpri) := by
  cases τ <;> simp [source]

/-- **Told what Boss_Thread tells it, it infuses.**  In a run of six transitions or more, if the bolus
rates are above 0 when it checks them, `end_priming` is heard at `t₄` before priming has taken its 6 s or
an alarm comes, then `begin_infusion` at `t₅`, each with nothing else at that instant, it is infusing
after the sixth, and sends the basal rate. -/
theorem start_up (hn : 6 ≤ n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion ep .powerOn (birth (r.perf 0)))
    (hent : ∀ k < n, birth (r.stateOcc k) ≤ birth (r.perf k))
    (hrates : ¬ condition ep .pbr0 (r.stateOcc 2) (birth (r.perf 2)))
    {t₄ t₅ : Time} (h4 : birth (r.stateOcc 4) ≤ t₄)
    (hstop : condition ep .prd_end_priming (r.stateOcc 4) t₄)
    (halone4 : ∀ τ', source τ' = .Priming → condition ep τ' (r.stateOcc 4) t₄ → τ' = .prd_end_priming)
    (h5 : birth (r.stateOcc 5) ≤ t₅) (hstart : condition ep .sap (r.stateOcc 5) t₅)
    (halone5 : ∀ τ', source τ' = .WaitForStart → condition ep τ' (r.stateOcc 5) t₅ → τ' = .sap) :
    r.state 6 = .PumpBasalRate ∧ birth (r.perf 5) = t₅ ∧
      ∃ snd : Occurrence, «sem:sap.4» ep snd ∧
        realOf (GetIn ep.infusion_flow_rate ep.itm ep.value (birth snd)) =
          realOf (Get ep.Rate_Controller ep.BASAL_RATE (birth snd)) := by
  have src : ∀ k < n, source (r.step k) = r.state k := r.source_step
  have tgt : ∀ k < n, target (r.step k) = r.state (k + 1) := r.target_step
  have s0 : r.step 0 = Trans.go := from_one.1 ((src 0 (by omega)).trans (hinit (by omega)).1)
  have e1 : r.state 1 = .WaitForRx := by rw [← tgt 0 (by omega), s0]; rfl
  have s1 : r.step 1 = Trans.rxo := from_one.2.1 ((src 1 (by omega)).trans e1)
  have e2 : r.state 2 = .CheckPBR := by rw [← tgt 1 (by omega), s1]; rfl
  have s2 : r.step 2 = Trans.pbrok := by
    rcases from_one.2.2.1 ((src 2 (by omega)).trans e2) with h | h
    · exact absurd (h ▸ r.taken 2 (by omega)) hrates
    · exact h
  have e3 : r.state 3 = .RxApproved := by rw [← tgt 2 (by omega), s2]; rfl
  have s3 : r.step 3 = Trans.rxpri := from_one.2.2.2 ((src 3 (by omega)).trans e3)
  have e4 : r.state 4 = .Priming := by rw [← tgt 3 (by omega), s3]; rfl
  have s4 := (acts (r := r) (k := 4) (by omega) (τ := .prd_end_priming) e4 trivial (hent 4 (by omega)) h4 hstop
    halone4).1
  have e5 : r.state 5 = .WaitForStart := by rw [← tgt 4 (by omega), s4]; rfl
  obtain ⟨s5, b5⟩ := acts (r := r) (k := 5) (by omega) (τ := .sap) e5 trivial (hent 5 (by omega)) h5 hstart
    halone5
  exact ⟨by rw [← tgt 5 (by omega), s5]; rfl, b5, start_sends_basal hinit (by omega) s5⟩

end RateController

/-! ## The buttons, from Boss_Thread to Rate_Controller -/

section Buttons
open PCA StopButton

/-- What arrives at `p` waits in its buffer until heard. -/
def Queued (e : PCA.Env) (p : Occurrence) : Prop :=
  ∀ u, SFS.Arrives p u → ∃ v : Item, Assert.DSLMem.mem v (GetIn p e.incomingBuffer e.elements u)

theorem heard {p : Occurrence} (q : Queued ep p) {u : Time} (h : SFS.Arrives p u) :
    StopButton.Arrives ep p u := ⟨arrives_portEvent h, q u h⟩

/-- Rate_Controller, listening in state `s` since before `u`, has been told nothing before `u`, and at
`u` may take only `τ`. -/
structure Listening {m : ℕ} (rp : Run (PCA.machine ep) m) (k : ℕ) (s : State) (τ : Trans) (u : Time) :
    Prop where
  hk : k < m
  state : rp.state k = s
  entered : birth (rp.stateOcc k) ≤ birth (rp.perf k)
  since : birth (rp.stateOcc k) ≤ u
  quiet : ∀ v ∈ Set.Ico (birth (rp.stateOcc k)) u, ¬ Dispatches ep (rp.stateOcc k) v s
  alone : ∀ τ', source τ' = s → condition ep τ' (rp.stateOcc k) u → τ' = τ

variable {n : ℕ} {r : Run (BT.machine e) n}

/-- **The stop button stops infusion.**  When Boss_Thread, infusing, takes the stop button, it reaches
Rate_Controller at some `u`;  and if that is infusing and listening then, it stops at `u`, and sends 0. -/
theorem stop_button_acts (c : Paths e ep) (q : Queued ep ep.halt_infusion) (h0 : FromSwitch r) {i : ℕ}
    (hi : i < n) (h : r.step i = BT.Trans.UC1_16) :
    ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧
      ∀ {m : ℕ} (rp : Run (PCA.machine ep) m),
        (0 < m → rp.state 0 = State.powerOn ∧ assertion ep .powerOn (birth (rp.perf 0))) →
        ∀ {k : ℕ} {s : State}, infusing s → Listening rp k s (stop s) u →
          rp.step k = stop s ∧ birth (rp.perf k) = u ∧
            ∃ snd : Occurrence, realOf (GetIn ep.infusion_flow_rate ep.itm ep.value (birth snd)) = 0 := by
  obtain ⟨snd, u, hu, ha⟩ := halt_infusion_reaches c h0 hi h
  refine ⟨snd, u, hu, fun rp hinit k s hs l => ?_⟩
  obtain ⟨h1, h2⟩ := stop_ready hs (heard q ha) l.quiet
  have hw : waits (source (stop s)) := by rw [h1]; cases hs <;> trivial
  obtain ⟨h3, h4⟩ := acts (r := rp) l.hk (l.state.trans h1.symm) hw l.entered l.since h2
    fun τ' h5 h6 => l.alone τ' (h5.trans h1) h6
  exact ⟨h3, h4, stop_commands_zero rp hinit l.hk hs h3⟩

/-- **The start button infuses at the basal rate**, from a stop, or from the network's KVO rate. -/
theorem start_button_acts (c : Paths e ep) (q : Queued ep ep.begin_infusion)
    {eg : SYS.Operation_Thread_Group_i.Env} (w : Wiring e eg) (h0 : FromSwitch r) {i : ℕ}
    (hi : i < n) (h : r.step i = BT.Trans.UC1_15 ∨ r.step i = BT.Trans.UC7 ∨ r.step i = BT.Trans.UC5) :
    ∃ snd : Occurrence, SYS.Operation_Thread_Group_i.target eg .bi () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧
      ∀ {m : ℕ} (rp : Run (PCA.machine ep) m),
        (0 < m → rp.state 0 = State.powerOn ∧ assertion ep .powerOn (birth (rp.perf 0))) →
        ∀ {k : ℕ}, (Listening rp k .WaitForStart .sap u ∨
            Listening rp k .PumpNetworkKVORate .resume_network_kvo u) →
          rp.state (k + 1) = .PumpBasalRate ∧ birth (rp.perf k) = u ∧
            ∃ snd : Occurrence, realOf (GetIn ep.infusion_flow_rate ep.itm ep.value (birth snd)) =
              realOf (Get ep.Rate_Controller ep.BASAL_RATE (birth snd)) := by
  obtain ⟨snd, hb, u, hu, ha⟩ := begin_infusion_reaches c w h0 hi (.inr (h.imp_right (Or.imp_right .inl)))
  refine ⟨snd, hb, u, hu, fun rp hinit k l => ?_⟩
  rcases l with l | l
  · obtain ⟨h3, h4⟩ := acts (r := rp) l.hk (τ := .sap) l.state trivial l.entered l.since
      ⟨heard q ha, l.quiet⟩ l.alone
    obtain ⟨a, -, h5⟩ := start_sends_basal hinit l.hk h3
    exact ⟨by rw [← rp.target_step k l.hk, h3]; rfl, h4, a, h5⟩
  · obtain ⟨h3, h4⟩ := acts (r := rp) l.hk (τ := .resume_network_kvo) l.state trivial l.entered l.since
      ⟨heard q ha, l.quiet⟩ l.alone
    obtain ⟨a, -, h5⟩ := NetworkKVO.resume_sends_basal rp hinit l.hk h3
    exact ⟨by rw [← rp.target_step k l.hk, h3]; rfl, h4, a, h5⟩

/-- **The flush button flushes** a stopped pump, and **'stop' ends it**. -/
theorem flush_button_acts (c : Paths e ep) (q : Queued ep ep.begin_flushing)
    (q' : Queued ep ep.end_flushing) (h0 : FromSwitch r) {i : ℕ} (hi : i < n) :
    (r.step i = BT.Trans.UC8_4 → ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧
      ∀ {m : ℕ} (rp : Run (PCA.machine ep) m) {k : ℕ} {s : State},
        (s = .WaitForStart ∨ s = .PumpingSuspended) → Listening rp k s (Flushing.flush s) u →
          rp.state (k + 1) = .Flushing ∧ birth (rp.perf k) = u) ∧
    (r.step i = BT.Trans.UC8_5 → ∃ snd : Occurrence, ∃ u : Time, effectiveEnd snd ≤ u ∧
      ∀ {m : ℕ} (rp : Run (PCA.machine ep) m) {k : ℕ}, Listening rp k .Flushing .end_flush u →
          rp.state (k + 1) = .PumpingSuspended ∧ birth (rp.perf k) = u) := by
  constructor
  · intro h
    obtain ⟨snd, u, hu, ha⟩ := begin_flushing_reaches c h0 hi h
    refine ⟨snd, u, hu, fun rp k s hs l => ?_⟩
    obtain ⟨h1, h2, h5⟩ := Flushing.flush_ready hs (heard q ha) l.quiet
    have hw : waits (source (Flushing.flush s)) := by rw [h1]; rcases hs with rfl | rfl <;> trivial
    obtain ⟨h3, h4⟩ := acts (r := rp) l.hk (l.state.trans h1.symm) hw l.entered l.since h2
      fun τ' h5 h6 => l.alone τ' (h5.trans h1) h6
    exact ⟨by rw [← rp.target_step k l.hk, h3]; exact h5, h4⟩
  · intro h
    obtain ⟨snd, u, hu, ha⟩ := end_flushing_reaches c h0 hi h
    refine ⟨snd, u, hu, fun rp k l => ?_⟩
    obtain ⟨h3, h4⟩ := acts (r := rp) l.hk (τ := .end_flush) l.state trivial l.entered l.since
      ⟨heard q' ha, l.quiet⟩ l.alone
    exact ⟨by rw [← rp.target_step k l.hk, h3]; rfl, h4⟩

end Buttons

end PowerOn
