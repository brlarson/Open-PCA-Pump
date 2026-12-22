import PCA
import PBC
import SYS
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# `PATIENT_REQUEST_NOT_TOO_SOON` is well defined

`iPCA_Assertions`' recursive labelled assertion

    << PATIENT_REQUEST_NOT_TOO_SOON : x~Instant :
       I[[PATIENT_BUTTON_REQUEST,x]] = true and not (exists t~Instant that
         seconds(x) - 60 * realOf(I[[MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and
         seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)) >>

-- a patient's request for a bolus is not too soon when no request accepted as not too soon came
within the minimum time between boluses before it -- is not defined in the proofs:  `PO.lean`'s
theorems take it as a predicate with its defining equation a hypothesis (`PO.Recursive`), a
conjunct of the assumptions of every part that reads it (Rate_Controller's `PCA.Env.assume`,
Patient_Bolus_Checker's `PBC.Env.assume`, the composites' in `SYS.lean`).  That is sound when the
equation has a solution, and owed once for the assertion.

`PATIENT_REQUEST_NOT_TOO_SOON_unique` discharges it:  for every button request `B` and minimum time
between boluses `m` that change only as an occurrence or a port's events do, the equation (`Equation B m`) has exactly one solution.  The parts state it
with their own `B` and `m` -- Rate_Controller and the composites read the request as
`I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true`, Patient_Bolus_Checker as an event at its
port, `patient_button_request@x`, and its own `MINIMUM_TIME_BETWEEN_BOLUS` -- and each part's
copy is read out of its assumptions below (`PCA_equation`, ...):  so each is an instance of this
one theorem, and each part's predicate is the unique solution (`PCA_determined`, ...).

Time is dense, so this is no recursion on the instant before (2026-12-22;  until then
`finitePartition` made `Time` finite, and `now = 0`).  It is one on earlier windows
(`SFS.existsUnique_window_rec`):  `m` has finitely many values, so its positive ones have a least,
and the predicate is determined a step of that length at a time, by the first request in it that no
earlier accepted one is too soon before.  There is a first because a request starts at an instant:
the ghost `PATIENT_BUTTON_REQUEST` is a feature, which changes only at ticks, and a port has events
at finitely many.  Were the button pressed at exactly the instants after some `s`, there would be
no first, and no solution.  Since the solution is unique, the hypothesis does not merely admit the
predicate, it determines it.
-/

namespace NotTooSoon

/-- `PATIENT_REQUEST_NOT_TOO_SOON`'s defining equation, in the very form `cond%` reads it into the
parts' assumptions, for a request `B` and a minimum time between boluses `m` (minutes):  `R` holds
at `x` when there is a request there and `R` held at no instant within `m x` minutes before it. -/
def Equation (B : Time → Prop) (m : Time → ℝ) (R : Time → Prop) : Prop :=
  ∀ (x : Time), Assert.DSLAnd.conj (R x → Assert.DSLAnd.conj (B x)
    (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - (60 : ℝ) *
    m x) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds x)) (R t)))))
    (Assert.DSLAnd.conj (B x) (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds x - (60 : ℝ) * m x) (seconds t)) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds x)) (R t)))) → R x)

/-- The equation's right-hand side, its recursive call `R`. -/
def Body (B : Time → Prop) (m : Time → ℝ) (R : Time → Prop) (x : Time) : Prop :=
  B x ∧ ¬ ∃ t : Time, seconds x - (60 : ℝ) * m x < seconds t ∧ seconds t < seconds x ∧ R t

/-- **`PATIENT_REQUEST_NOT_TOO_SOON` is well defined:**  for every minimum time between boluses
`m` that changes only at ticks, and request `B` that starts at an instant (`FromRight`), its
defining equation has exactly one solution. -/
theorem PATIENT_REQUEST_NOT_TOO_SOON_unique {B : Time → Prop} {m : Time → ℝ} (hm : Discrete m)
    (hB : FromRight B fun x => 60 * m x) : ∃! R : Time → Prop, Equation B m R := by
  obtain ⟨R, hR, huniq⟩ := existsUnique_window_rec (hm.map (60 * ·)).finite_range hB
  exact ⟨R, fun x => ⟨(hR x).1, (hR x).2⟩,
    fun R' hR' => huniq R' fun x => ⟨(hR' x).1, (hR' x).2⟩⟩

/-- For a request and a minimum time that are features' values. -/
theorem unique_of_features (d d' : Occurrence) (f f' : KerML.Root.Element) :
    ∃! R : Time → Prop, Equation (fun x => Assert.DSLEq.eq (Get d f x) trueItem)
      (fun x => realOf (Get d' f' x)) R :=
  have hm := (get_discrete d' f').map realOf
  PATIENT_REQUEST_NOT_TOO_SOON_unique hm
    (fromRight_of_discrete ((get_discrete d f).map (· = trueItem)) (hm.map (60 * ·)))

/-- For a request that is an event at a port, and a minimum time that is a feature's value. -/
theorem unique_of_events (p d' : Occurrence) (f' : KerML.Root.Element) :
    ∃! R : Time → Prop, Equation (fun x => interpAt (Assert.DSLCond.toCond p) x)
      (fun x => realOf (Get d' f' x)) R :=
  PATIENT_REQUEST_NOT_TOO_SOON_unique ((get_discrete d' f').map realOf)
    (fromRight_of_finite _ (portEvent_finite p))

/-! ## Each part's copy

Each is read out of the part's assumptions (at any instant:  the equation does not depend on it),
so it is the equation above, for the part's `B` and `m`; and the part's predicate is its unique
solution. -/

/-- Rate_Controller (`PCA.Env`). -/
theorem PCA_equation (e : PCA.Env) :
    Equation (fun x => Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST x) trueItem)
      (fun x => realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS x))
      e.PATIENT_REQUEST_NOT_TOO_SOON :=
  (e.assume start).1

/-- Patient_Bolus_Checker (`PBC.Env`):  the request is an event at its port. -/
theorem PBC_equation (e : PBC.Env) :
    Equation (fun x => interpAt (Assert.DSLCond.toCond e.patient_button_request) x)
      (fun x => realOf (Get e.Patient_Bolus_Checker e.MINIMUM_TIME_BETWEEN_BOLUS x))
      e.PATIENT_REQUEST_NOT_TOO_SOON :=
  (e.assume start).1

/-- `PCA_Function.i` (`SYS`). -/
theorem PCA_Function_i_equation (e : SYS.PCA_Function_i.Env) :
    Equation (fun x => Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST x) trueItem)
      (fun x => realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS x))
      e.PATIENT_REQUEST_NOT_TOO_SOON :=
  e.assume start

/-- `Operation_Thread_Group.i` (`SYS`). -/
theorem Operation_Thread_Group_i_equation (e : SYS.Operation_Thread_Group_i.Env) :
    Equation (fun x => Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST x) trueItem)
      (fun x => realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS x))
      e.PATIENT_REQUEST_NOT_TOO_SOON :=
  e.assume start

/-- Rate_Controller's predicate is the equation's unique solution:  any predicate satisfying it is
`e.PATIENT_REQUEST_NOT_TOO_SOON`. -/
theorem PCA_determined (e : PCA.Env) (R : Time → Prop)
    (hR : Equation (fun x => Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BUTTON_REQUEST x)
      trueItem) (fun x => realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS x)) R) :
    R = e.PATIENT_REQUEST_NOT_TOO_SOON :=
  (unique_of_features _ _ _ _).unique hR (PCA_equation e)

/-- Patient_Bolus_Checker's predicate is the equation's unique solution. -/
theorem PBC_determined (e : PBC.Env) (R : Time → Prop)
    (hR : Equation (fun x => interpAt (Assert.DSLCond.toCond e.patient_button_request) x)
      (fun x => realOf (Get e.Patient_Bolus_Checker e.MINIMUM_TIME_BETWEEN_BOLUS x)) R) :
    R = e.PATIENT_REQUEST_NOT_TOO_SOON :=
  (unique_of_events _ _ _).unique hR (PBC_equation e)

end NotTooSoon
