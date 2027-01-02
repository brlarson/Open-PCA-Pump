# Findings

Errors found in the pump's design, requirements and use case maps while its artifacts were being
linked to each other, in the last days of December 2026, and since: what was wrong, how it was found, and what
was done. None had contradicted a proof. Each thread that had a specification met it; the errors lay
between the specifications, or in what nothing specified.

This is not a complete list of the pump's defects. It has those found, and nothing here was found by
testing, as nothing has been built.

| | Found | While | Fixed |
|---|---|---|---|
| 1 | [The pump never began to infuse](#1-the-pump-never-began-to-infuse) | following events from thread to thread | `9534e0d` |
| 2 | [The stop button did not stop infusion](#2-the-stop-button-did-not-stop-infusion) | following events from thread to thread | `9534e0d` |
| 3 | [A clinician's bolus could be cut short, or not end](#3-a-clinicians-bolus-could-be-cut-short-or-not-end) | following time, with interruptions | `f52722c` |
| 4 | [A second hazard might not be announced](#4-a-second-hazard-might-not-be-announced) | listing what each state hears | `a7cf754` |
| 5 | [Three design values failed their requirements](#5-three-design-values-failed-their-requirements) | writing verification cases | `c1356a6` |
| 6 | [The maps could never reach the maximum dose](#6-the-maps-could-never-reach-the-maximum-dose) | comparing their timers with the use cases' | `043a740` |
| 7 | [Start, after an alarm, was logged as resuming](#7-start-after-an-alarm-was-logged-as-resuming) | drawing EC13's map | `7d32be2`, `6f121e4` |
| 8 | [Nothing compares the vial with the label scanned](#8-nothing-compares-the-vial-with-the-label-scanned) | writing the error model | **not fixed** |
| 9 | [A requirement contradicted the design](#9-a-requirement-contradicted-the-design) | citing a new theorem | `6f121e4` |
| 10 | [An alarm stopped the pump, but not its controller](#10-an-alarm-stopped-the-pump-but-not-its-controller) | looking for endless loops | 2027-01-01 |
| 11 | [The failure LED was never lit](#11-the-failure-led-was-never-lit) | looking for endless loops | 2027-01-01 |
| 12 | [Nobody guaranteed what the alarms assume](#12-nobody-guaranteed-what-the-alarms-assume) | correcting a check | 2027-01-01 |
| 13 | [The pump had no rate until it was primed](#13-the-pump-had-no-rate-until-it-was-primed) | executing `Rate_Controller` | 2027-01-02 |

## 1. The pump never began to infuse

**Wrong.** `Rate_Controller` waits for a first `begin_infusion` (`WaitForRx`) before it will prime, and
for a second before it infuses. `Boss_Thread` sent only one, on the start button, after priming. So
`Rate_Controller` was never ready to prime. Before that, `Boss_Thread` authenticated the patient but
never told the scanner to scan the prescription.

**Found** by following each event from the thread that sends it to one that waits for it.

**Fixed.** `Boss_Thread` sends `begin_infusion` when the prescription is approved (`UC1_9c`), and
`do_scan` after the patient is authenticated (`UC1_6`). UC1 has the step `uc1_9_ready`.

**Now proved.** `PowerOn.only_way` and `PowerOn.start_up`: the pump infuses only by way of UC1's 16
steps, and that way does infuse.

## 2. The stop button did not stop infusion

**Wrong.** On the stop button `Boss_Thread` sent `halt_infusion`, and went on as if infusion had stopped.
No transition of `Rate_Controller` read it. R5.5.0(6) says that the stop button stops infusion.

**Found** with the first, by listing the ports that no transition reads.

**Fixed.** `Rate_Controller` has a transition on `halt_infusion` from each state that infuses.

**Now proved.** `StopButton.stop_ready` and `StopButton.stop_commands_zero`.

## 3. A clinician's bolus could be cut short, or not end

**Wrong.** Its end was timed from the clinician's request (`Timeout(cp_clinician_request_bolus, ...)`), so
time spent on a patient's bolus in the middle of it counted as time infusing it. The patient's bolus
took that much from the clinician's. If the clinician's time ran out during the patient's bolus, the
timeout was missed, and the clinician's bolus had no end but an alarm, a network command, or another
request.

**Found** by working through a run in which the patient presses the button during a clinician's bolus. A
bolus of 1 ml delivered 0.5 ml.

**Fixed.** `Rate_Controller` keeps what is left of the duration (`square_remaining`), counting only the time
spent infusing it.

**Now proved.** `VolumeDelivered.delivers_vtbi`: it delivers the prescribed volume, interrupted or not, or
less if the pump's maximum rate caps it.

## 4. A second hazard might not be announced

**Wrong.** `Alarm_Thread` had a state for each thing it had announced, 12 that listened, and not every one
heard everything. A low reservoir was heard in `normal` only, so not after any other alarm or warning. A
bubble or an occlusion was heard in 8 of them.

**Found** by listing what each state hears.

**Fixed.** One listening state, `normal`, hears all of them. What is announced is a variable.

**Now proved.** `HazardsAnswered.every_hazard_answered`: each of the 27 hazards it hears is answered in the
second it is reported, on the assumptions stated in `Lean/HazardsAnswered.lean`.

## 5. Three design values failed their requirements

**Wrong.**

| | Required | Design |
|---|---|---|
| commanded flow tolerance (ml/hr) | 0.5 | 1.0 |
| measured flow tolerance (ml/hr) | 0.1 | 1.0 |
| fault log entries | 1000 | 150 |

**Found** by writing the verification cases, whose criterion is the requirement's number, not the design's.

**Fixed.** The design has the requirements' values. (The measured flow's tolerance, and its requirement, were
changed again to 1 percent of the flow, `0fbfdef`.) All seven cases judged by analysis pass.

## 6. The maps could never reach the maximum dose

**Wrong.** In the use case maps UC2 and UC3, the timer that infuses a bolus had the two paths reversed: the
maximum dose (EC13) on its timeout, and the bolus infused on its first path, whose condition was `true`.
jUCMNav takes a timer's timeout only when the first path's condition is false, so no scenario could take
it. UC3's end for EC13 was not bound to its stub either.

**Found** by comparing the maps' timers with the use cases', when those became SysML states. Running a
scenario with the maximum dose reached confirmed it: infusion went on at the basal rate.

**Fixed.** The maximum dose is the first path, and the bolus infused is the timeout.

## 7. Start, after an alarm, was logged as resuming

**Wrong.** Once an alarm or warning has dropped the pump to its KVO rate, or stopped it, `Rate_Controller`
deliberately does not heed the start button. `Boss_Thread` was not told of the alarm. After stop, then
start, it took itself to be infusing, and logged `Infusion_Resumed`, while the pump stayed stopped. The
use case went back to normal operation too.

**Found** by checking what the design does before drawing the map of EC13, the maximum drug per hour.

**Fixed.** `Boss_Thread` hears what `Alarm_Thread` tells `Rate_Controller`, and the infusion ends at the stop
button, or at once if the pump is stopped. EC13 and EC20 say so, in the use cases and the maps.

**Now proved.** `PowerOn.never_resumes_after_alarm`.

## 8. Nothing compares the vial with the label scanned

**Wrong.** The label scanned (UC1.7) and the vial inserted (UC1.10) may not be the same drug. The pump would
infuse the wrong one, by the right prescription. One mistake suffices.

**Found** by writing the error model, which asks of each failure where the pump would find it. This one,
`another_vial_inserted`, is found nowhere.

**Not fixed.** It is among the single failures in [`Hazards/README.md`](Hazards/README.md).

## 9. A requirement contradicted the design

**Wrong.** R5.5.0(22) said that the pump shall resume infusion when the start button is pressed, without
exception. After an alarm it deliberately does not (finding 7).

**Found** by looking for the requirement that the theorem of finding 7 bears on.

**Fixed.** The requirement has the exception. This departs from the original Requirements, as a comment there
says.

## 10. An alarm stopped the pump, but not its controller

**Wrong.** `Alarm_Thread`'s `stop_pumping_completely` was connected to the mechanical pump's `halt`, and to
nothing else. `Rate_Controller` and `Boss_Thread` have transitions for it, but on their port came only the
network's stop. So the pump halted while `Rate_Controller` still commanded the rate it had, and
`Boss_Thread` still thought it was infusing.

**Found** by following each event from thread to thread, to see whether any could go round for ever. None
can.

**Fixed.** `PCA_Alarm_Process.i` has the connection `spo`, to the operation subsystem. The rest of the way was
there already.

**Now proved.** `StopPump.alarm_thread_tells_operation`: whatever stops the pump by an alarm arrives at both.

## 11. The failure LED was never lit

**Wrong.** `Failure_LED` waits for an event at `illuminate`, as its BLESS does (`on dispatch illuminate`), but
`illuminate` was a data port, as in the AADL, and no event arrives at a data port. So the one transition that
lights the LED was never taken. It was proved correct: whenever it was taken, the light was right.

**Found** by the same check, which also lists transitions that can never be taken, and confirmed by executing
the LED.

**Fixed.** `illuminate` is an event port, by which the error detector says that hardware has failed. The LED is
dark at first. When it hears the event it lights, and stays lit.

**Now proved.** `FL.FL_correct`: in the state `lit`, which hearing the event leads to, the LED is lit and
hardware has failed. Its port `light` now guarantees that it is lit only if hardware has failed. Before, it
also said that it is lit whenever hardware has failed, which an event, that takes time to arrive, cannot give.

## 12. Nobody guaranteed what the alarms assume

**Wrong.** What a thread assumes of an event must follow from what the sender guarantees. For 20 events that
other parts send `Alarm_Thread`, no obligation had been written to prove it. VCgen stopped following a connection
where a feature group was passed on whole. With that corrected, nine of them could not be proved:

- maximum dose, hard limit and drug not in library: the sender guaranteed a formula, and `Alarm_Thread`
  assumed a ghost that nothing said was the same;
- priming failure: `Boss_Thread` guaranteed nothing;
- air in line, the upstream and downstream occlusions, and an overheated pump: the devices guaranteed nothing;
- reset: `Alarm_Thread` assumed that there was no alarm and no warning. The clinician resets an alarm because there is one.

Nor could what the patient assumes of the flow from the board's tube connector, of which the connector said nothing.

**Found** by sorting out which of `Alarm_Thread`'s assumptions no obligation covered, after the loop check.

**Fixed.** Each of the first four senders says what its ghost means, as others did for `LONG_PAUSE` and
`DRUG_IN_LAST_HOUR`. `Boss_Thread` guarantees `PRIME_FAIL`. The four devices and the connector have contracts,
which are relied on, not proved. The assumption about reset is gone; no proof needed it.

**Now proved.** All 88 obligations of the whole system (`SYS`), 24 more than before. VCgen warns when a thread assumes
something of a port that no connection leads to.

## 13. The pump had no rate until it was primed

**Wrong.** `Rate_Controller` first put out a rate and a mode when priming began, as its BLESS does. Until then nothing said
what they were, though other parts read them:

- the mechanical pump, which pumps at that rate;
- `Flow_Rate_Checker`, which compares them with the last ones every 5 ms from power on, and supposed that the
  mode was `Off` and the rate 0 then;
- `Alarm_Thread`, which reads the mode when the reservoir door is opened, as it is to insert the vial, before priming.

**Found** by executing `Rate_Controller` alone, then looking for who reads its ports before it is primed.

**Fixed.** From power on it puts out rate 0 and mode `Off`. Its last action is then `PowerOn`, a new one, for none of the
others had been done. `Flow_Rate_Checker`'s two ports start with those values, as its first sample is at power on.

**Now proved.** `PCA.PCA_correct`: in each state before priming, and in the one a bad prescription ends in, `HALT()`
holds, for which the rate is 0 and the mode `Off`. What `Flow_Rate_Checker`'s ports hold at the first instant is
written in the model, not proved of it.

## Smaller ones

- The duration a clinician chose for a bolus was never read, and its limits not checked (`f52722c`).
- The hourly limit was noticed only once reached. A patient's bolus that would pass it is now withheld
  (`62ccb7e`).
- Priming still going at 6 seconds was done to `Rate_Controller`, and failed to `Boss_Thread` (`c1356a6`).
- The map `operate` read a variable, `infusing`, that did not exist (`043a740`).
- UC1.2's end Sound Failure was not bound to its stub (`043a740`).

What the design still lacks is noted as a gap in the cases it belongs to, in `PCAVerification.sysml`.
