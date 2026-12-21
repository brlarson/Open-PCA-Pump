import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PBC_2:  PBC_1.po with atomic actions reduced

Generated from `PBC_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PBC_2.Patient_Bolus_Checker.i

/-- Patient_Bolus_Checker.i: <<M(run)>> -> <<I>> from invariant I when complete state run has Assertion <<M(run)>> in its definition.

`P implies Q` at every instant `now`.

```
P [1335] << LPB() >>
S [1334] ->
Q [1287] << (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
                implies
                (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
                and not (exists t~Instant that
                           seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
                               and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
                               and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
                               implies not (exists t~Instant that
                                              seconds(t) < seconds(now)
                                                  and PATIENT_REQUEST_NOT_TOO_SOON(t))) >>
``` -/
theorem run_invariant (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << run_invariant : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))))
    implies
    ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- M(run) is LPB() itself
  exact hP

/-- Patient_Bolus_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state check_last_bolus_time, <<M(check_last_bolus_time)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1337] << LPB() and patient_button_request@now >>
S [1336] ->
Q [1362] << ((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
            or ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
                and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]]))
                <= seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >>
``` -/
theorem check_last_bolus_time_serban (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << check_last_bolus_time_serban : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now)
    implies
    (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
      or (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
      or ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
      and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) <=
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))))) >>) := by
  simp only [holds, id]; intros
  -- the two guards are complementary:  either no bolus was allowed yet, or one was, and the
  -- minimum time since it has passed or not
  have key : ∀ (C : Prop) (a b : ℝ), (¬ C ∨ b < a) ∨ (C ∧ a ≤ b) := by
    intro C a b
    rcases lt_or_ge b a with h | h
    · exact Or.inl (Or.inr h)
    · by_cases hC : C
      · exact Or.inr ⟨hC, h⟩
      · exact Or.inl (Or.inl hC)
  exact key _ _ _

/-- Patient_Bolus_Checker.i: <<P>> -> <<Q[bolus_allowed := false]>> for assignment (Assignment, wp) in go.1

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::go.1
By: Assignment
P [1333] << now = start >>
S [1346] ->
Q [1335] << ((false = true
                implies
                (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
                and not (exists t~Instant that
                           seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
                               and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
                               and (false = false implies not (exists t~Instant that
                                     seconds(t) < seconds(now)
                                         and PATIENT_REQUEST_NOT_TOO_SOON(t)))) >>
``` -/
theorem «go.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << go_1_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((now = start)
    implies
    (((false = true implies (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (false = false implies not (exists t~Instant that seconds(t) < seconds(now)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- go sets bolus_allowed false at start:  no request before start, whose seconds are 0
  have hP' : _ = _ := hP
  refine ⟨fun h => absurd h (Ne.symm trueItem_ne_falseItem), fun _ => ?_⟩
  rintro ⟨t, h1, -⟩
  rw [hP', seconds_start] at h1
  exact absurd (seconds_nonneg t) (not_le.mpr h1)

/-- Patient_Bolus_Checker.i: <<P>> -> <<Q>> for input on port patient_button_request (Accept) in button.1

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::button.1
By: Accept
P [1335] << LPB()
            and (patient_button_request@now and (exists v~Item that
                  v in I[[patient_button_request::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((patient_button_request@u and (exists v~Item that
                         v in I[[patient_button_request::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1356] ->
Q [1357] << LPB() and patient_button_request@now >>
``` -/
theorem «button.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << button_1_1 : patient_button_request,quit,run~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (patient_button_request@now and (exists v~Item that v in
      I[[patient_button_request::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((patient_button_request@u
      and (exists v~Item that v in I[[patient_button_request::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition
  exact ⟨hP.1, hP.2.1.1⟩

/-- Patient_Bolus_Checker.i: <<P>> -> <<P1>> in sequential composition for nottoosoon

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon
By: reduce succession
P [1337] << (LPB() and patient_button_request@now)
            and ((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >>
S [1369] ->
Q [1370] << LPB() and patient_button_request@now and
                (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
                or seconds(now) - 60 *
                realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) >>
``` -/
theorem «nottoosoon.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now) and ((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
      or (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))))
    implies
    (((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      or seconds(now) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- not bolus_allowed is bolus_allowed = false (a Boolean's values);  MINIMUM_TIME_BETWEEN_BOLUS
  -- is the port's value (the ghost's binding)
  obtain ⟨-, -, -, hMV, -, hBool, -⟩ := hA
  obtain ⟨⟨hL, hp⟩, hg⟩ := hP
  have hMV' : _ = _ := hMV
  refine ⟨hL, hp, ?_⟩
  rcases hg with hn | hgt
  · exact Or.inl (hBool.resolve_left hn)
  · right; rw [hMV']; exact hgt

/-- Patient_Bolus_Checker.i: <<P>> -> <<M(patient_request_not_too_soon)>> for output on event port patient_request_not_too_soon (SendEventPort) in nottoosoon.2

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon.2
By: SendEventPort
P [1370] << LPB() and patient_button_request@now and
                (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
                or seconds(now) - 60 *
                realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) >>
S [1369] ->
Q [1307] << PATIENT_REQUEST_NOT_TOO_SOON(now) >>
``` -/
theorem «nottoosoon.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_2_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      or seconds(now) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- PATIENT_REQUEST_NOT_TOO_SOON's equation at now:  a request in the window would follow
  -- last_patient_bolus, or, with none allowed yet, precede now, which LPB() excludes
  obtain ⟨hEq, -, -, -, -, hBool, -⟩ := hA
  obtain ⟨⟨hT, hF⟩, hp, hg⟩ := hP
  apply (hEq _).2
  refine ⟨hp, ?_⟩
  rintro ⟨t, h1, h2, hRt⟩
  rcases hg with hf | hgt
  · exact hF hf ⟨t, h2, hRt⟩
  · rcases hBool with hb | hb
    · exact (hT hb).2 ⟨t, lt_trans hgt h1, h2, hRt⟩
    · exact hF hb ⟨t, h2, hRt⟩

/-- Patient_Bolus_Checker.i: <<P and patient_request_not_too_soon@now and Occurs(patient_request_not_too_soon,now)>> -> <<Q>> for output on event port patient_request_not_too_soon (SendEventPort) in nottoosoon.2

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon.2
By: SendEventPort
P [1370] << (LPB() and patient_button_request@now and
                (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
                or seconds(now) - 60 *
                realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
            and patient_request_not_too_soon@now
            and Occurs(patient_request_not_too_soon,now) >>
S [1369] ->
Q [1375] << PATIENT_REQUEST_NOT_TOO_SOON(now) >>
``` -/
theorem «nottoosoon.2.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_2_2 : patient_button_request,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      or seconds(now) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) and patient_request_not_too_soon@now
      and Occurs(patient_request_not_too_soon,now))
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- as nottoosoon.2.1
  obtain ⟨hEq, -, -, -, -, hBool, -⟩ := hA
  obtain ⟨⟨⟨hT, hF⟩, hp, hg⟩, -, -⟩ := hP
  apply (hEq _).2
  refine ⟨hp, ?_⟩
  rintro ⟨t, h1, h2, hRt⟩
  rcases hg with hf | hgt
  · exact hF hf ⟨t, h2, hRt⟩
  · rcases hBool with hb | hb
    · exact (hT hb).2 ⟨t, lt_trans hgt h1, h2, hRt⟩
    · exact hF hb ⟨t, h2, hRt⟩

/-- Patient_Bolus_Checker.i: <<P>> -> <<Q[last_patient_bolus := localClock.currentTime]>> for assignment (Assignment, wp) in nottoosoon.3

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon.3
By: Assignment
P [1375] << PATIENT_REQUEST_NOT_TOO_SOON(now) >>
S [1376] ->
Q [1377] << PATIENT_REQUEST_NOT_TOO_SOON(now) and now = now >>
``` -/
theorem «nottoosoon.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_3_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((PATIENT_REQUEST_NOT_TOO_SOON(now))
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now) and now = now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Patient_Bolus_Checker.i: <<P>> -> <<Q[bolus_allowed := true]>> for assignment (Assignment, wp) in nottoosoon.4

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon.4
By: Assignment
P [1377] << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]]
                = now >>
S [1379] ->
Q [1380] << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]]
                = now and true = true >>
``` -/
theorem «nottoosoon.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_4_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now)
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and true = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2, rfl⟩

/-- Patient_Bolus_Checker.i: <<Q3>> -> <<Q>> in sequential composition for nottoosoon

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::nottoosoon
By: reduce succession
P [1380] << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]]
                = now and I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >>
S [1383] ->
Q [1335] << LPB() >>
``` -/
theorem «nottoosoon.5» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << nottoosoon_5 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now
      and I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
    implies
    (((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- last_patient_bolus holds now's seconds, instant(seconds(now)):  the request is not too soon
  -- there, by its equation, as at now (p@ is observed in real time, and the minimum time is the
  -- same there);  the window between it and now is empty;  and bolus_allowed is true, not false
  rename_i now
  obtain ⟨hEq, -, -, -, -, -, hInst, -⟩ := hA
  obtain ⟨hR, hL, hB⟩ := hP
  have hL' : _ = _ := hL
  have hB' : _ = _ := hB
  have hInst' : _ = _ := hInst
  have hs : seconds (instant (seconds now)) = seconds now :=
    seconds_instant (seconds_nonneg now) (seconds_le_now now)
  obtain ⟨hp, hNo⟩ := (hEq now).1 hR
  refine ⟨fun _ => ?_, fun hf => absurd (hB'.symm.trans hf) trueItem_ne_falseItem⟩
  rw [hL', instantOf_ofTime]
  refine ⟨?_, ?_⟩
  · apply (hEq _).2
    refine ⟨(portEvent_seconds hs).2 hp, ?_⟩
    rintro ⟨t, h1, h2, hRt⟩
    rw [← hInst', hs] at h1
    rw [hs] at h2
    exact hNo ⟨t, h1, h2, hRt⟩
  · rintro ⟨t, h1, h2, -⟩
    rw [hs] at h1
    exact lt_asymm h1 h2

/-- Patient_Bolus_Checker.i: <<P>> -> <<M(patient_request_too_soon)>> for output on event port patient_request_too_soon (SendEventPort) in toosoon.1

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::toosoon.1
By: SendEventPort
P [1337] << (LPB() and patient_button_request@now)
            and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
                and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]]))
                <= seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >>
S [1394] ->
Q [1310] << PATIENT_REQUEST_TOO_SOON(now) >>
``` -/
theorem «toosoon.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << toosoon_1_1 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now) and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
      and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) <=
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))))
    implies
    ((patient_button_request@now and PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and seconds(now) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- toosoon's guard has bolus_allowed:  the last one was allowed;  MINIMUM_TIME_BETWEEN_BOLUS is
  -- the port's value
  obtain ⟨-, -, -, hMV, -, -, -⟩ := hA
  obtain ⟨⟨⟨hT, -⟩, hp⟩, hb, hle⟩ := hP
  have hMV' : _ = _ := hMV
  refine ⟨hp, (hT hb).1, ?_⟩
  rw [hMV']; exact hle

/-- Patient_Bolus_Checker.i: <<P and patient_request_too_soon@now and Occurs(patient_request_too_soon,now)>> -> <<Q>> for output on event port patient_request_too_soon (SendEventPort) in toosoon.1

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::toosoon.1
By: SendEventPort
P [1337] << ((LPB() and patient_button_request@now)
                and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
                and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]]))
                <= seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))))
            and patient_request_too_soon@now
            and Occurs(patient_request_too_soon,now) >>
S [1394] ->
Q [1335] << LPB() >>
``` -/
theorem «toosoon.1.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << toosoon_1_2 : patient_button_request,patient_request_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      implies (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now) and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
      and (seconds(now) - (60 * realOf(I[[minimum_time_between_bolus::itm::value,now]])) <=
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))) and patient_request_too_soon@now
      and Occurs(patient_request_too_soon,now))
    implies
    (((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition
  exact hP.1.1.1

/-- Patient_Bolus_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_run.1

`P implies Q` at every instant `now`.

```
From: Patient_Bolus_Checker.i::quit_run.1
By: Accept
P [1335] << LPB()
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((patient_button_request@u and (exists v~Item that
                         v in I[[patient_button_request::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1404] ->
Q [1405] << LPB() and quit@now >>
``` -/
theorem «quit_run.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << quit_run_1_1 : patient_button_request,quit,run~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) - 60 *
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]])
      < seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] <=
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((patient_button_request@u
      and (exists v~Item that v in I[[patient_button_request::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition
  exact ⟨hP.1, hP.2.1.1⟩

end PBC_2.Patient_Bolus_Checker.i
