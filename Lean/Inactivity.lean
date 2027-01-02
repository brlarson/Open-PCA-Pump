import PO
import BT
import CRA
import SYS
import PowerOn
import ReservoirVolume
open SFS PO
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# Inactivity:  a clinician inactive before infusion begins must be authenticated again

EC24, Inactivity Timeout (RA(4), 2026-12-30).  Six steps between the clinician's authentication and the
start of infusion wait for the clinician:  to scan the wristband and the drug's label, answer a soft
limit, insert the vial, prime, and insert the needle and press start.  After 3 minutes at one,
Boss_Thread (`BT.lean`) sends `long_pause` and is `Locked`, at the step still.

- `out_only_by_pass`:  it leaves `Locked` only when it hears `authentication_pass`.  What the step was
  waiting for, heard meanwhile, does not get it out:  no one presses start in the clinician's place.
- `locked_does_not_infuse`:  nor is it then infusing, or primed or begun by anything it hears.
- `pause_reaches`:  each time, what the ports there assume, `LONG_PAUSE`, holds, and the event arrives at
  Alarm_Thread, which warns (`AT.lean`, `lp`), and at Clinician_Reauthenticator (`CRA.lean`), which has the
  clinician authenticated.

That infusion then still comes only by every step of UC1 is `PowerOn.only_way`.

**Not here:**  that the `authentication_pass` it hears is for the badge Clinician_Reauthenticator asked
for.  Nothing else asks for an authentication then, by the threads' programs.
-/

namespace Inactivity

variable {e : BT.Env} {eg : SYS.Operation_Thread_Group_i.Env} {es : SYS.PCA_Function_i.Env}
  {n : ℕ} {r : Run (BT.machine e) n}

/-- Waiting for the clinician to be authenticated again. -/
def Locked : BT.State → Prop
  | .EC24_wristband | .EC24_label | .EC24_check | .EC24_vial | .EC24_prime | .EC24_needle => True
  | _ => False

/-- Boss_Thread finds the clinician inactive. -/
def Pauses : BT.Trans → Prop
  | .EC24_wristband_pause | .EC24_label_pause | .EC24_check_pause | .EC24_vial_pause
  | .EC24_prime_pause | .EC24_needle_pause => True
  | _ => False

/-- What it does while locked, it does by hearing `authentication_pass`, or stays locked. -/
theorem out (τ : BT.Trans) (h : Locked (BT.source τ)) (h' : ¬ Locked (BT.target τ)) (t : Time)
    (hn : PowerOn.needs e t τ) : PowerOn.Hears e e.authentication_pass t := by
  cases τ <;> first | exact h.elim | exact absurd trivial h' | exact hn

/-- **Only authentication gets it going again.** -/
theorem out_only_by_pass (r : Run (BT.machine e) n) {i : ℕ} (hi : i < n)
    (h : Locked (r.state i)) (h' : ¬ Locked (r.state (i + 1))) :
    PowerOn.Hears e e.authentication_pass (birth (r.perf i)) := by
  have hs := r.source_step i hi
  have ht := r.target_step i hi
  rw [← hs] at h
  rw [← ht] at h'
  exact out (r.step i) h h' _ (PowerOn.needs_of (r.taken i hi))

/-- While locked, no transition leads to priming, to infusing, or to a stopped infusion's resuming. -/
theorem locked_does_not_infuse (τ : BT.Trans) (h : Locked (BT.source τ)) :
    BT.target τ ≠ .UC1_12_prime_start ∧ BT.target τ ≠ .UC1_15_continue_basal := by
  cases τ <;> first | exact h.elim | exact ⟨by simp [BT.target], by simp [BT.target]⟩

/-- The ghosts the connections assert at their target ends are Boss_Thread's. -/
structure Wiring (e : BT.Env) (eg : SYS.Operation_Thread_Group_i.Env)
    (es : SYS.PCA_Function_i.Env) : Prop where
  group : eg.iPCA_Assertions = e.iPCA_Assertions
  groupPause : eg.LONG_PAUSE = e.LONG_PAUSE
  function : es.iPCA_Assertions = e.iPCA_Assertions
  functionPause : es.LONG_PAUSE = e.LONG_PAUSE

/-- **Alarm_Thread and Clinician_Reauthenticator hear of it.** -/
theorem pause_reaches (w : Wiring e eg es) {alarm reauth : Occurrence}
    (p : ReservoirVolume.Path e.long_pause alarm) (c : EventConnectionSemantics e.long_pause reauth)
    (h0 : PowerOn.FromSwitch r) {i : ℕ} (hi : i < n) (h : Pauses (r.step i)) :
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target es .o_s_36 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives alarm u) ∧
      (SYS.Operation_Thread_Group_i.target eg .relp () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives reauth u) := by
  obtain ⟨snd, ho, hM⟩ : ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧
      Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE (birth snd)) trueItem := by
    generalize hτ : r.step i = τ at h
    cases τ <;> first
      | exact h.elim
      | exact BT.«sends:EC24_wristband_pause.3» e r h0 hi hτ
      | exact BT.«sends:EC24_label_pause.3» e r h0 hi hτ
      | exact BT.«sends:EC24_check_pause.3» e r h0 hi hτ
      | exact BT.«sends:EC24_vial_pause.3» e r h0 hi hτ
      | exact BT.«sends:EC24_prime_pause.3» e r h0 hi hτ
      | exact BT.«sends:EC24_needle_pause.3» e r h0 hi hτ
  refine ⟨snd, ⟨?_, p.delivers ho⟩, ⟨?_, c _ ho⟩⟩
  · simp only [SYS.PCA_Function_i.target, w.function, w.functionPause]; exact hM
  · simp only [SYS.Operation_Thread_Group_i.target, w.group, w.groupPause]; exact hM

end Inactivity
