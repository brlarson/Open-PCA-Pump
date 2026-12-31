import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PWC_2:  PWC_1.po with atomic actions reduced

Generated from `PWC_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PWC_2.Power_Control.i

/-- Power_Control.i: <<P>> -> <<M(Defective_Battery)>> for output on event port Defective_Battery (SendEventPort) in bbc1.1.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.1.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5) >>
S [267] ->
Q [166] << BTTY_FAIL() >>
``` -/
theorem «bbc1.1.1.1.1» : holds (cond% << bbc1_1_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5))
    implies
    ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the battery voltage, the port's (its value assumption), is below the defective level, 0.5:
  -- BTTY_FAIL()
  obtain ⟨-, hBV, -, -, hD, -⟩ := hA
  have hBV' : _ = _ := hBV
  have hD' : _ = _ := hD
  show _ < _
  rw [← hBV', hD']
  exact hP.2

/-- Power_Control.i: <<P>> -> <<M(low_battery_warning)>> for output on event port low_battery_warning (SendEventPort) in bbc1.2.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.2.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 1.5)
               and (realOf(I[[Battery_Voltage::itm::value,now]]) >= 0.5)) >>
S [275] ->
Q [161] << LOW_BATTERY() >>
``` -/
theorem «bbc1.2.1.1.1» : holds (cond% << bbc1_2_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 1.5)
      and (realOf(I[[Battery_Voltage::itm::value,now]]) >= 0.5)))
    implies
    ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the battery voltage is below the low level, 1.5:  LOW_BATTERY() (and not below
  -- the defective level)
  obtain ⟨-, hBV, -, -, -, hL, -⟩ := hA
  have hBV' : _ = _ := hBV
  have hL' : _ = _ := hL
  show _ < _
  rw [← hBV', hL']
  exact hP.2.1

/-- Power_Control.i: <<P>> -> <<M(voltage_oor)>> for output on event port voltage_oor (SendEventPort) in bbc1.3.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.3.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0)
               or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0)) >>
S [283] ->
Q [171] << VOLTAGE_OOR() >>
``` -/
theorem «bbc1.3.1.1.1» : holds (cond% << bbc1_3_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0) or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0)))
    implies
    ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the power voltage is out of range, below 4.0 or above 6.0:  VOLTAGE_OOR()
  obtain ⟨-, -, -, hPV, -, -, hMin, hMax, -⟩ := hA
  have hPV' : _ = _ := hPV
  have hMin' : _ = _ := hMin
  have hMax' : _ = _ := hMax
  rcases hP.2 with h | h
  · left; show _ < _; rw [← hPV', hMin']; exact h
  · right; show _ < _; rw [← hPV', hMax']; exact h

/-- Power_Control.i: <<P>> -> <<M(supply_failure)>> for output on event port supply_failure (SendEventPort) in bbc1.4.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.4.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Power_Voltage::itm::value,now]]) < 1.0) >>
S [290] ->
Q [175] << PS_FAIL() >>
``` -/
theorem «bbc1.4.1.1.1» : holds (cond% << bbc1_4_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and (realOf(I[[Power_Voltage::itm::value,now]]) < 1.0))
    implies
    ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the power voltage is below the failure level, 1.0:  PS_FAIL()
  obtain ⟨-, -, -, hPV, -, -, -, -, hF⟩ := hA
  have hPV' : _ = _ := hPV
  have hF' : _ = _ := hF
  show _ < _
  rw [← hPV', hF']
  exact hP.2

/-- Power_Control.i: <<P>> -> <<M(no_power)>> for output on event port no_power (SendEventPort) in bbc1.5.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.5.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5)
               and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0)
               or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0))) >>
S [299] ->
Q [184] << BTTY_FAIL() and VOLTAGE_OOR() >>
``` -/
theorem «bbc1.5.1.1.1» : holds (cond% << bbc1_5_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5)
      and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0) or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0))))
    implies
    ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
      and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- as Defective_Battery's and voltage_oor's:  BTTY_FAIL() and VOLTAGE_OOR()
  obtain ⟨-, hBV, -, hPV, hD, -, hMin, hMax, -⟩ := hA
  have hBV' : _ = _ := hBV
  have hD' : _ = _ := hD
  have hPV' : _ = _ := hPV
  have hMin' : _ = _ := hMin
  have hMax' : _ = _ := hMax
  refine ⟨?_, ?_⟩
  · show _ < _; rw [← hBV', hD']; exact hP.2.1
  · rcases hP.2.2 with h | h
    · left; show _ < _; rw [← hPV', hMin']; exact h
    · right; show _ < _; rw [← hPV', hMax']; exact h

/-- Power_Control.i: <<P>> -> <<M(battery_backup)>> for output on event port battery_backup (SendEventPort) in bbc1.6.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.6.1.1
By: SendEventPort
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0) >>
S [306] ->
Q [179] << BTTY_BACKUP() >>
``` -/
theorem «bbc1.6.1.1.1» : holds (cond% << bbc1_6_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0))
    implies
    ((realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the battery's current is positive:  BTTY_BACKUP()
  obtain ⟨-, -, hBC, -⟩ := hA
  have hBC' : _ = _ := hBC
  have h : _ < _ := hP.2
  show _ < _
  rw [← hBC']
  norm_num at h ⊢
  exact h

/-- Power_Control.i: <<P>> -> <<Q[Using_Battery_Power.itm.value := true]>> for assignment (Assignment, wp) in bbc1.7.1.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.7.1.1
By: Assignment
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0) >>
S [313] ->
Q [318] << (true = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies true = true) >>
``` -/
theorem «bbc1.7.1.1.1» : holds (cond% << bbc1_7_1_1_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0))
    implies
    ((true = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
      and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies true = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the current is positive:  Using_Battery_Power true, and so its guaranty, true iff the
  -- current, the port's (its value assumption), is positive
  obtain ⟨-, -, hBC, -⟩ := hA
  have hBC' : _ = _ := hBC
  have h : _ < _ := hP.2
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  show _ < _
  rw [← hBC']
  norm_num at h ⊢
  exact h

/-- Power_Control.i: <<P>> -> <<Q[Using_Battery_Power.itm.value := false]>> for assignment (Assignment, wp) in bbc1.7.1.2

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.7.1.2
By: Assignment
P [250] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (not (realOf(I[[Battery_Current::itm::value,now]]) > 0.0)) >>
S [315] ->
Q [318] << (false = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies false = true) >>
``` -/
theorem «bbc1.7.1.2.1» : holds (cond% << bbc1_7_1_2_1 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
      and (not (realOf(I[[Battery_Current::itm::value,now]]) > 0.0)))
    implies
    ((false = true implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
      and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0 implies false = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the current is not positive:  Using_Battery_Power false, and so its guaranty
  obtain ⟨-, -, hBC, -⟩ := hA
  have hBC' : _ = _ := hBC
  refine ⟨fun h => absurd (Eq.symm h) trueItem_ne_falseItem, fun h => ?_⟩
  exfalso
  apply hP.2
  have h' : _ < _ := h
  show _ < _
  rw [hBC']
  norm_num at h' ⊢
  exact h'

/-- Power_Control.i: <<P>> -> <<Premaining>> for fork (ForkJoin) in bbc1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1
By: reduce fork
P [250] << ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
           and (forall u~Instant in birth(run) ., now are
                  not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)) >>
S [324] ->
Q [325] << AXIOM_RBT() >>
``` -/
theorem «bbc1.8» : holds (cond% << bbc1_8 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    ((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
    implies
    ((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- BLESS's axiom, assumed
  exact hA.1

/-- Power_Control.i: <<P>> -> <<Q[Remaining_Battery_Time.itm.value := remaining_btty_time]>> for assignment (Assignment, wp) in bbc1.9.1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1.9.1
By: Assignment
P [325] << AXIOM_RBT() >>
S [327] ->
Q [328] << realOf(I[[Power_Control::remaining_btty_time,now]]) =
               realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>
``` -/
theorem «bbc1.9.1.1» : holds (cond% << bbc1_9_1_1 :  :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
    implies
    (realOf(I[[Power_Control::remaining_btty_time,now]]) = realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- Remaining_Battery_Time is remaining_btty_time, the ghost's (BLESS's axiom AXIOM_RBT)
  show realOf _ = realOf _
  rw [show _ = _ from hP]

end PWC_2.Power_Control.i
