import PO
import PCA
import StopButton
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# NetworkKVO:  'start' resumes infusion after a network's KVO rate, and not after an alarm's

A Control Application may command the KVO rate over the network (R5.7.0(4), UC4), and the clinician
then resume infusion with the start button (R5.5.0(22), UC5).  Until 2026-12-28 the network's command
and an alarm's arrived at the same port, and nothing left the KVO rate but stop.  Now the network's
arrives at `network_KVO_rate`, and leads to a state of its own, `PumpNetworkKVORate`:

- `network_kvo_then`:  from each of the four states that infuse at more than the KVO rate, the
  network's command leads to `PumpNetworkKVORate`;
- `resume_ready`:  there, the first instant that `begin_infusion` arrives, nothing else having been
  dispatched first, `resume_network_kvo` may be taken;  it leads to `PumpBasalRate`;
- `resume_sends_basal`:  in every run that starts in `powerOn` with its assertion true, whenever it is
  taken, the infusion flow rate is sent, and the value sent is the basal rate's;
- `alarm_at_network_kvo`:  an alarm or warning at the network's KVO rate leads where it does from the
  states that infuse:  to `PumpKVORate`, or `PumpingSuspended`;
- `alarm_kvo_only_stops`:  every transition from `PumpKVORate` leads to `PumpingSuspended`, which
  none leaves (`StopButton.suspended_stays`):  'start' does not get round an alarm;
- `only_way_back`:  the transitions to `PumpBasalRate` are the ends of the two boluses, and those that
  leave `WaitForStart` or `PumpNetworkKVORate`.

What this does not say:  that Boss_Thread sends `begin_infusion` on the start button (its state machine
is not proved), that the network's hazard is over, which is the clinician's judgment, or that a run
takes these transitions.
-/

namespace NetworkKVO
open PCA StopButton

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

variable {e : Env}

/-- The network's command, from each state that infuses at more than the KVO rate. -/
theorem network_kvo_then :
    (source .network_kvo_PumpBasalRate = .PumpBasalRate ∧
      target .network_kvo_PumpBasalRate = .PumpNetworkKVORate) ∧
    (source .network_kvo_PumpPatientButtonVTBI = .PumpPatientButtonVTBI ∧
      target .network_kvo_PumpPatientButtonVTBI = .PumpNetworkKVORate) ∧
    (source .network_kvo_PumpCCBRate = .PumpCCBRate ∧
      target .network_kvo_PumpCCBRate = .PumpNetworkKVORate) ∧
    (source .network_kvo_ButtonDuringSquare = .ButtonDuringSquare ∧
      target .network_kvo_ButtonDuringSquare = .PumpNetworkKVORate) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **'Start' is acted on** at the network's KVO rate, entered by `o`, when `begin_infusion` arrives
with nothing dispatched since;  and it leads to the basal rate. -/
theorem resume_ready {o : Occurrence} {t : Time} (h : Arrives e e.begin_infusion t)
    (hq : ∀ u ∈ Set.Ico (birth o) t, ¬ Dispatches e u .PumpNetworkKVORate) :
    source .resume_network_kvo = .PumpNetworkKVORate ∧
      (machine e).condition .resume_network_kvo o t ∧ target .resume_network_kvo = .PumpBasalRate :=
  ⟨rfl, ⟨h, hq⟩, rfl⟩

/-- At the start button's rate, the rate put out is the basal rate's. -/
theorem basal_of {t : Time} (h : «sap.3/Q» e t) :
    realOf (GetIn e.infusion_flow_rate e.itm e.value t) =
      realOf (Get e.Rate_Controller e.BASAL_RATE t) := by
  simp only [«sap.3/Q», PO.dsl_and, PO.dsl_or, PO.dsl_eq] at h
  obtain ⟨hla, -, hr⟩ := h
  rw [hr]
  rcases hla with hla | hla | hla <;>
    simp only [hla, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, or_self]

open PCA_2.Rate_Controller.i in
/-- **'Start' resumes the prescribed basal infusion** after the network's KVO rate:  whenever it is
taken, the infusion flow rate is sent, and the value sent is the basal rate's. -/
theorem resume_sends_basal {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.resume_network_kvo) :
    ∃ snd : Occurrence, «sem:resume_network_kvo.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) =
        realOf (Get e.Rate_Controller e.BASAL_RATE (birth snd)) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.resume_network_kvo (r.stateOcc i) t → («resume_network_kvo.1/Q» e) t := fun t h => («resume_network_kvo.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:resume_network_kvo.1» e a1 hs1 p1)
  have p3 := hc2 («tri:resume_network_kvo.2» e a2 hs2 p2)
  have p4 := hc3 («tri:resume_network_kvo.3» e a3 hs3 p3)
  exact ⟨a4, hs4, basal_of p4⟩

/-- An alarm or warning, at the network's KVO rate. -/
theorem alarm_at_network_kvo :
    (source .alarm_kvo_PumpNetworkKVORate = .PumpNetworkKVORate ∧
      target .alarm_kvo_PumpNetworkKVORate = .PumpKVORate) ∧
    (source .alarm_halt_PumpNetworkKVORate_hw_detected_failure = .PumpNetworkKVORate ∧
      target .alarm_halt_PumpNetworkKVORate_hw_detected_failure = .PumpingSuspended) ∧
    (source .alarm_halt_PumpNetworkKVORate_stop_pumping_completely = .PumpNetworkKVORate ∧
      target .alarm_halt_PumpNetworkKVORate_stop_pumping_completely = .PumpingSuspended) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **'Start' does not get round an alarm:**  every transition from an alarm's KVO rate suspends the
pump. -/
theorem alarm_kvo_only_stops (τ : Trans) (h : source τ = .PumpKVORate) :
    target τ = .PumpingSuspended := by
  cases τ <;> simp_all [source, target]

/-- Every transition to the basal rate is the end of a bolus, or leaves `WaitForStart` or the
network's KVO rate. -/
theorem only_way_back (τ : Trans) (h : target τ = .PumpBasalRate) :
    source τ = .WaitForStart ∨ source τ = .PumpNetworkKVORate ∨ source τ = .PumpPatientButtonVTBI ∨
      source τ = .PumpCCBRate := by
  cases τ <;> simp_all [source, target]

end NetworkKVO
