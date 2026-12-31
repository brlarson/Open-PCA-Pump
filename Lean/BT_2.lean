import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# BT_2:  BT_1.po with atomic actions reduced

Generated from `BT_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace BT_2.Boss_Thread.i

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::No_Message]>> for assignment (Assignment, wp) in UC1_1.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.1
By: Assignment
P [245] << true >>
S [249] ->
Q [250] << (Message::No_Message) = Message::No_Message >>
``` -/
theorem «UC1_1.1.1» :
    holds (cond% << UC1_1_1_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((Message::No_Message) = Message::No_Message) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_1.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.2
By: SendEventPort
P [250] << (I[[display_message::itm::value,now]] = Message::No_Message)
           and display_message@now
           and Occurs(display_message,now) >>
S [251] ->
Q [252] << I[[display_message::itm::value,now]] = Message::No_Message >>
``` -/
theorem «UC1_1.2.1» :
    holds (cond% << UC1_1_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::No_Message) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::No_Message)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Silence]>> for assignment (Assignment, wp) in UC1_1.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.3
By: Assignment
P [252] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [253] ->
Q [254] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_1.3.1» :
    holds (cond% << UC1_1_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::No_Message)
    implies
    ((PcaSound::Silence) = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and sound_type@now and Occurs(sound_type,now)>> -> <<Q>> for output on event port sound_type (SendEventPort) in UC1_1.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.4
By: SendEventPort
P [254] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [255] ->
Q [256] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «UC1_1.4.1» :
    holds (cond% << UC1_1_4_1 : display_message,sound_type,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Silence) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[vial_loaded.itm.value := false]>> for assignment (Assignment, wp) in UC1_1.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.5
By: Assignment
P [256] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [257] ->
Q [258] << false = false >>
``` -/
theorem «UC1_1.5.1» :
    holds (cond% << UC1_1_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Silence)
    implies
    (false = false)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)]>> for assignment (Assignment, wp) in UC1_1.7

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.7
By: Assignment
P [260] << I[[vial_loaded::itm::value,now]] = false >>
S [261] ->
Q [263] << (LoggedEvent::Power_On) = LoggedEvent::Power_On >>
``` -/
theorem «UC1_1.7.1» :
    holds (cond% << UC1_1_7_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[vial_loaded::itm::value,now]] = false)
    implies
    ((LoggedEvent::Power_On) = LoggedEvent::Power_On)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port post_fail (Accept) in EC4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.1
By: Accept
P [269] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [274] ->
Q [275] << post_fail@now >>
``` -/
theorem «EC4.1.1» :
    holds (cond% << EC4_1_1 : post_done,post_fail,display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC4_POST~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((post_fail@now and (exists v~Item that v in I[[post_fail::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC4_POST) ., now are not ((post_fail@u
      and (exists v~Item that v in I[[post_fail::incomingBuffer::elements,u]]))
      or (post_done@u and (exists v~Item that v in I[[post_done::incomingBuffer::elements,u]])))))
    implies
    (post_fail@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::POST_failure]>> for assignment (Assignment, wp) in EC4.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.2
By: Assignment
P [275] << post_fail@now >>
S [276] ->
Q [277] << (Message::POST_failure) = Message::POST_failure >>
``` -/
theorem «EC4.2.1» :
    holds (cond% << EC4_2_1 : post_fail,display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((post_fail@now)
    implies
    ((Message::POST_failure) = Message::POST_failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC4.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.3
By: SendEventPort
P [277] << (I[[display_message::itm::value,now]] = Message::POST_failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [278] ->
Q [279] << I[[display_message::itm::value,now]] = Message::POST_failure >>
``` -/
theorem «EC4.3.1» :
    holds (cond% << EC4_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::POST_failure) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::POST_failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Beep]>> for assignment (Assignment, wp) in EC4.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.4
By: Assignment
P [279] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [280] ->
Q [281] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4.4.1» :
    holds (cond% << EC4_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::POST_failure)
    implies
    ((PcaSound::Beep) = PcaSound::Beep)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and sound_type@now and Occurs(sound_type,now)>> -> <<Q>> for output on event port sound_type (SendEventPort) in EC4.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.5
By: SendEventPort
P [281] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [282] ->
Q [283] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4.5.1» :
    holds (cond% << EC4_5_1 : display_message,sound_type,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Beep) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Beep)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)]>> for assignment (Assignment, wp) in EC4.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.6
By: Assignment
P [283] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [284] ->
Q [286] << (LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed >>
``` -/
theorem «EC4.6.1» :
    holds (cond% << EC4_6_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Beep)
    implies
    ((LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Silence]>> for assignment (Assignment, wp) in EC4a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4a.1
By: Assignment
P [292] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [297] ->
Q [298] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC4a.1.1» :
    holds (cond% << EC4a_1_1 : post_fail,display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC4_POST_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({post_fail},2.0,now) and (forall u~Instant in birth(EC4_POST_fail) ., now are not
      TimedOut({post_fail},2.0,u)))
    implies
    ((PcaSound::Silence) = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and sound_type@now and Occurs(sound_type,now)>> -> <<Q>> for output on event port sound_type (SendEventPort) in EC4a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4a.2
By: SendEventPort
P [298] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [299] ->
Q [300] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC4a.2.1» :
    holds (cond% << EC4a_2_1 : display_message,sound_type,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Silence) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC4a.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4a.3
By: Assignment
P [300] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [301] ->
Q [303] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC4a.3.1» :
    holds (cond% << EC4a_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Silence)
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port post_done (Accept) in EC4b.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.1
By: Accept
P [309] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [314] ->
Q [315] << post_done@now >>
``` -/
theorem «EC4b.1.1» :
    holds (cond% << EC4b_1_1 : post_done,post_fail,display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC4_POST~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((post_done@now and (exists v~Item that v in I[[post_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC4_POST) ., now are not ((post_fail@u
      and (exists v~Item that v in I[[post_fail::incomingBuffer::elements,u]]))
      or (post_done@u and (exists v~Item that v in I[[post_done::incomingBuffer::elements,u]])))))
    implies
    (post_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button]>> for assignment (Assignment, wp) in EC4b.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.2
By: Assignment
P [315] << post_done@now >>
S [316] ->
Q [317] << (Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.2.1» :
    holds (cond% << EC4b_2_1 : post_done,display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((post_done@now)
    implies
    ((Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC4b.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.3
By: SendEventPort
P [317] << (I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)
           and display_message@now
           and Occurs(display_message,now) >>
S [318] ->
Q [319] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.3.1» :
    holds (cond% << EC4b_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Beep]>> for assignment (Assignment, wp) in EC4b.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.4
By: Assignment
P [319] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [320] ->
Q [321] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4b.4.1» :
    holds (cond% << EC4b_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)
    implies
    ((PcaSound::Beep) = PcaSound::Beep)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and sound_type@now and Occurs(sound_type,now)>> -> <<Q>> for output on event port sound_type (SendEventPort) in EC4b.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.5
By: SendEventPort
P [321] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [322] ->
Q [323] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4b.5.1» :
    holds (cond% << EC4b_5_1 : display_message,sound_type,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Beep) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Beep)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)]>> for assignment (Assignment, wp) in EC4b.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4b.6
By: Assignment
P [323] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [324] ->
Q [326] << (LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed >>
``` -/
theorem «EC4b.6.1» :
    holds (cond% << EC4b_6_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Beep)
    implies
    ((LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_2.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_2.1
By: Accept
P [332] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [337] ->
Q [338] << stop_button_pressed@now >>
``` -/
theorem «UC1_2.1.1» :
    holds (cond% << UC1_2_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_2_make_sound~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_2_make_sound) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({post_done},10.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)]>> for assignment (Assignment, wp) in UC1_2.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_2.2
By: Assignment
P [338] << stop_button_pressed@now >>
S [339] ->
Q [341] << (LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed >>
``` -/
theorem «UC1_2.2.1» :
    holds (cond% << UC1_2_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Sound_Failure]>> for assignment (Assignment, wp) in EC17.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17.1
By: Assignment
P [347] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [352] ->
Q [353] << (Message::Sound_Failure) = Message::Sound_Failure >>
``` -/
theorem «EC17.1.1» :
    holds (cond% << EC17_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_2_make_sound~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({post_done},10.0,now) and (forall u~Instant in birth(UC1_2_make_sound) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({post_done},10.0,u))))
    implies
    ((Message::Sound_Failure) = Message::Sound_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC17.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17.2
By: SendEventPort
P [353] << (I[[display_message::itm::value,now]] = Message::Sound_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [354] ->
Q [355] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
``` -/
theorem «EC17.2.1» :
    holds (cond% << EC17_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Sound_Failure) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Sound_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Silence]>> for assignment (Assignment, wp) in EC17.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17.3
By: Assignment
P [355] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [356] ->
Q [357] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC17.3.1» :
    holds (cond% << EC17_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Sound_Failure)
    implies
    ((PcaSound::Silence) = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and sound_type@now and Occurs(sound_type,now)>> -> <<Q>> for output on event port sound_type (SendEventPort) in EC17.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17.4
By: SendEventPort
P [357] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [358] ->
Q [359] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC17.4.1» :
    holds (cond% << EC17_4_1 : display_message,sound_type,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Silence) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)]>> for assignment (Assignment, wp) in EC17.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17.5
By: Assignment
P [359] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [360] ->
Q [362] << (LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed >>
``` -/
theorem «EC17.5.1» :
    holds (cond% << EC17_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Silence)
    implies
    ((LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC17a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17a_stop_button_pressed.1
By: Accept
P [368] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [373] ->
Q [374] << stop_button_pressed@now >>
``` -/
theorem «EC17a_stop_button_pressed.1.1» :
    holds (cond% << EC17a_stop_button_pressed_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC17_audio_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC17_audio_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({post_done},15.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC17a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17a_stop_button_pressed.2
By: Assignment
P [374] << stop_button_pressed@now >>
S [375] ->
Q [377] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC17a_stop_button_pressed.2.1» :
    holds (cond% << EC17a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC17a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC17a_timeout.1
By: Assignment
P [383] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [388] ->
Q [390] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC17a_timeout.1.1» :
    holds (cond% << EC17a_timeout_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC17_audio_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({post_done},15.0,now) and (forall u~Instant in birth(EC17_audio_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({post_done},15.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge]>> for assignment (Assignment, wp) in UC1_3.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3.1
By: Assignment
P [396] << true >>
S [400] ->
Q [401] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «UC1_3.1.1» :
    holds (cond% << UC1_3_1_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((Message::Scan_Badge) = Message::Scan_Badge) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_3.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3.2
By: SendEventPort
P [401] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
           and display_message@now
           and Occurs(display_message,now) >>
S [402] ->
Q [403] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «UC1_3.2.1» :
    holds (cond% << UC1_3_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port scan_done (Accept) in UC1_3a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3a.1
By: Accept
P [409] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [414] ->
Q [415] << scan_done@now >>
``` -/
theorem «UC1_3a.1.1» :
    holds (cond% << UC1_3a_1_1 : display_message,do_scan,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_3_do_scan~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_3_do_scan) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({do_scan},60.0,u))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_clinician@now and Occurs(authenticate_clinician,now)>> -> <<Q>> for output on event port authenticate_clinician (SendEventPort) in UC1_3a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3a.2
By: SendEventPort
P [415] << scan_done@now
           and authenticate_clinician@now
           and Occurs(authenticate_clinician,now) >>
S [416] ->
Q [417] << scan_done@now >>
``` -/
theorem «UC1_3a.2.1» :
    holds (cond% << UC1_3a_2_1 : display_message,scan_done,authenticate_clinician,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now and authenticate_clinician@now and Occurs(authenticate_clinician,now))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)]>> for assignment (Assignment, wp) in UC1_3a.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3a.3
By: Assignment
P [417] << scan_done@now >>
S [418] ->
Q [420] << (LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned >>
``` -/
theorem «UC1_3a.3.1» :
    holds (cond% << UC1_3a_3_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now)
    implies
    ((LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner]>> for assignment (Assignment, wp) in UC1_3_rescan.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3_rescan.1
By: Assignment
P [426] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [431] ->
Q [432] << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «UC1_3_rescan.1.1» :
    holds (cond% << UC1_3_rescan_1_1 : display_message,do_scan,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_3_do_scan~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({do_scan},60.0,now) and (forall u~Instant in birth(UC1_3_do_scan) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({do_scan},60.0,u))))
    implies
    ((Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_3_rescan.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3_rescan.2
By: SendEventPort
P [432] << (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)
           and display_message@now
           and Occurs(display_message,now) >>
S [434] ->
Q [435] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «UC1_3_rescan.2.1» :
    holds (cond% << UC1_3_rescan_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in UC1_4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.1
By: Accept
P [442] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [447] ->
Q [448] << authentication_pass@now >>
``` -/
theorem «UC1_4.1.1» :
    holds (cond% << UC1_4_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_4_authenticate_clinician~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Wristband]>> for assignment (Assignment, wp) in UC1_4.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.2
By: Assignment
P [448] << authentication_pass@now >>
S [449] ->
Q [450] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.2.1» :
    holds (cond% << UC1_4_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((Message::Scan_Wristband) = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_4.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.3
By: SendEventPort
P [450] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and display_message@now
           and Occurs(display_message,now) >>
S [451] ->
Q [452] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.3.1» :
    holds (cond% << UC1_4_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Wristband) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and do_scan@now and Occurs(do_scan,now)>> -> <<Q>> for output on event port do_scan (SendEventPort) in UC1_4.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.4
By: SendEventPort
P [452] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [453] ->
Q [454] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.4.1» :
    holds (cond% << UC1_4_4_1 : display_message,do_scan,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Wristband) and do_scan@now and Occurs(do_scan,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)]>> for assignment (Assignment, wp) in UC1_4.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.5
By: Assignment
P [454] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [455] ->
Q [457] << (LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated >>
``` -/
theorem «UC1_4.5.1» :
    holds (cond% << UC1_4_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Scan_Wristband)
    implies
    ((LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_fail (Accept) in EC14.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14.1
By: Accept
P [463] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [468] ->
Q [469] << authentication_fail@now >>
``` -/
theorem «EC14.1.1» :
    holds (cond% << EC14_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_4_authenticate_clinician~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_fail@now and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_fail@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated]>> for assignment (Assignment, wp) in EC14.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14.2
By: Assignment
P [469] << authentication_fail@now >>
S [470] ->
Q [471] << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.2.1» :
    holds (cond% << EC14_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_fail@now)
    implies
    ((Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC14.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14.3
By: SendEventPort
P [471] << (I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [472] ->
Q [473] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.3.1» :
    holds (cond% << EC14_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)]>> for assignment (Assignment, wp) in EC14.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14.4
By: Assignment
P [473] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [474] ->
Q [476] << (LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.4.1» :
    holds (cond% << EC14_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)
    implies
    ((LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC14a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14a_stop_button_pressed.1
By: Accept
P [482] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [487] ->
Q [488] << stop_button_pressed@now >>
``` -/
theorem «EC14a_stop_button_pressed.1.1» :
    holds (cond% << EC14a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_clinician,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC14_clinician_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({authenticate_clinician},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC14a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14a_stop_button_pressed.2
By: Assignment
P [488] << stop_button_pressed@now >>
S [489] ->
Q [491] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC14a_stop_button_pressed.2.1» :
    holds (cond% << EC14a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC14a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC14a_timeout.1
By: Assignment
P [497] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [502] ->
Q [504] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC14a_timeout.1.1» :
    holds (cond% << EC14a_timeout_1_1 : display_message,stop_button_pressed,authenticate_clinician,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC14_clinician_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({authenticate_clinician},90.0,now) and (forall u~Instant in birth(EC14_clinician_authentication_fail) .,
      now are not ((stop_button_pressed@u and (exists v~Item that v in
      I[[stop_button_pressed::incomingBuffer::elements,u]])) or TimedOut({authenticate_clinician},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port scan_done (Accept) in UC1_5.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_5.1
By: Accept
P [510] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [515] ->
Q [516] << scan_done@now >>
``` -/
theorem «UC1_5.1.1» :
    holds (cond% << UC1_5_1_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_5_display_scan_wristband~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_patient@now and Occurs(authenticate_patient,now)>> -> <<Q>> for output on event port authenticate_patient (SendEventPort) in UC1_5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_5.2
By: SendEventPort
P [516] << scan_done@now
           and authenticate_patient@now
           and Occurs(authenticate_patient,now) >>
S [517] ->
Q [518] << scan_done@now >>
``` -/
theorem «UC1_5.2.1» :
    holds (cond% << UC1_5_2_1 : display_message,scan_done,authenticate_patient,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now and authenticate_patient@now and Occurs(authenticate_patient,now))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)]>> for assignment (Assignment, wp) in UC1_5.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_5.3
By: Assignment
P [518] << scan_done@now >>
S [519] ->
Q [521] << (LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned >>
``` -/
theorem «UC1_5.3.1» :
    holds (cond% << UC1_5_3_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now)
    implies
    ((LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in UC1_6.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_6.1
By: Accept
P [527] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [532] ->
Q [533] << authentication_pass@now >>
``` -/
theorem «UC1_6.1.1» :
    holds (cond% << UC1_6_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_6_authenticate_patient~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Rx]>> for assignment (Assignment, wp) in UC1_6.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_6.2
By: Assignment
P [533] << authentication_pass@now >>
S [534] ->
Q [535] << (Message::Scan_Rx) = Message::Scan_Rx >>
``` -/
theorem «UC1_6.2.1» :
    holds (cond% << UC1_6_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((Message::Scan_Rx) = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_6.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_6.3
By: SendEventPort
P [535] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and display_message@now
           and Occurs(display_message,now) >>
S [536] ->
Q [537] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.3.1» :
    holds (cond% << UC1_6_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Rx) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and do_scan@now and Occurs(do_scan,now)>> -> <<Q>> for output on event port do_scan (SendEventPort) in UC1_6.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_6.4
By: SendEventPort
P [537] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [538] ->
Q [539] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.4.1» :
    holds (cond% << UC1_6_4_1 : display_message,do_scan,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Rx) and do_scan@now and Occurs(do_scan,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)]>> for assignment (Assignment, wp) in UC1_6.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_6.5
By: Assignment
P [539] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [540] ->
Q [542] << (LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated >>
``` -/
theorem «UC1_6.5.1» :
    holds (cond% << UC1_6_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Scan_Rx)
    implies
    ((LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_fail (Accept) in EC15.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15.1
By: Accept
P [548] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [553] ->
Q [554] << authentication_fail@now >>
``` -/
theorem «EC15.1.1» :
    holds (cond% << EC15_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_6_authenticate_patient~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_fail@now and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_fail@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated]>> for assignment (Assignment, wp) in EC15.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15.2
By: Assignment
P [554] << authentication_fail@now >>
S [555] ->
Q [556] << (Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.2.1» :
    holds (cond% << EC15_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_fail@now)
    implies
    ((Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC15.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15.3
By: SendEventPort
P [556] << (I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [557] ->
Q [558] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.3.1» :
    holds (cond% << EC15_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)]>> for assignment (Assignment, wp) in EC15.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15.4
By: Assignment
P [558] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [559] ->
Q [561] << (LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated >>
``` -/
theorem «EC15.4.1» :
    holds (cond% << EC15_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)
    implies
    ((LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC15a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15a_stop_button_pressed.1
By: Accept
P [567] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [572] ->
Q [573] << stop_button_pressed@now >>
``` -/
theorem «EC15a_stop_button_pressed.1.1» :
    holds (cond% << EC15a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_patient,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC15_patient_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({authenticate_patient},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC15a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15a_stop_button_pressed.2
By: Assignment
P [573] << stop_button_pressed@now >>
S [574] ->
Q [576] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC15a_stop_button_pressed.2.1» :
    holds (cond% << EC15a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC15a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC15a_timeout.1
By: Assignment
P [582] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [587] ->
Q [589] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC15a_timeout.1.1» :
    holds (cond% << EC15a_timeout_1_1 : display_message,stop_button_pressed,authenticate_patient,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC15_patient_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({authenticate_patient},90.0,now) and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now
      are not ((stop_button_pressed@u and (exists v~Item that v in
      I[[stop_button_pressed::incomingBuffer::elements,u]])) or TimedOut({authenticate_patient},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port scan_done (Accept) in UC1_7.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_7.1
By: Accept
P [595] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [600] ->
Q [601] << scan_done@now >>
``` -/
theorem «UC1_7.1.1» :
    holds (cond% << UC1_7_1_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_7_display_scan_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_prescription@now and Occurs(authenticate_prescription,now)>> -> <<Q>> for output on event port authenticate_prescription (SendEventPort) in UC1_7.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_7.2
By: SendEventPort
P [601] << scan_done@now
           and authenticate_prescription@now
           and Occurs(authenticate_prescription,now) >>
S [602] ->
Q [603] << scan_done@now >>
``` -/
theorem «UC1_7.2.1» :
    holds (cond% << UC1_7_2_1 : display_message,scan_done,authenticate_prescription,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now and authenticate_prescription@now and Occurs(authenticate_prescription,now))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)]>> for assignment (Assignment, wp) in UC1_7.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_7.3
By: Assignment
P [603] << scan_done@now >>
S [604] ->
Q [606] << (LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned >>
``` -/
theorem «UC1_7.3.1» :
    holds (cond% << UC1_7_3_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((scan_done@now)
    implies
    ((LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in UC1_8.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_8.1
By: Accept
P [612] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [617] ->
Q [618] << authentication_pass@now >>
``` -/
theorem «UC1_8.1.1» :
    holds (cond% << UC1_8_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_8_authenticate_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and check_prescription@now and Occurs(check_prescription,now)>> -> <<Q>> for output on event port check_prescription (SendEventPort) in UC1_8.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_8.2
By: SendEventPort
P [618] << authentication_pass@now
           and check_prescription@now
           and Occurs(check_prescription,now) >>
S [619] ->
Q [620] << authentication_pass@now >>
``` -/
theorem «UC1_8.2.1» :
    holds (cond% << UC1_8_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now and check_prescription@now and Occurs(check_prescription,now))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)]>> for assignment (Assignment, wp) in UC1_8.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_8.3
By: Assignment
P [620] << authentication_pass@now >>
S [621] ->
Q [623] << (LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated >>
``` -/
theorem «UC1_8.3.1» :
    holds (cond% << UC1_8_3_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_fail (Accept) in EC16.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16.1
By: Accept
P [629] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [634] ->
Q [635] << authentication_fail@now >>
``` -/
theorem «EC16.1.1» :
    holds (cond% << EC16_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_8_authenticate_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_fail@now and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_fail@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated]>> for assignment (Assignment, wp) in EC16.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16.2
By: Assignment
P [635] << authentication_fail@now >>
S [636] ->
Q [637] << (Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.2.1» :
    holds (cond% << EC16_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_fail@now)
    implies
    ((Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC16.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16.3
By: SendEventPort
P [637] << (I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [638] ->
Q [639] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.3.1» :
    holds (cond% << EC16_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)]>> for assignment (Assignment, wp) in EC16.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16.4
By: Assignment
P [639] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [640] ->
Q [642] << (LoggedEvent::Prescription_Not_Authenticated) =
               LoggedEvent::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.4.1» :
    holds (cond% << EC16_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)
    implies
    ((LoggedEvent::Prescription_Not_Authenticated) = LoggedEvent::Prescription_Not_Authenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC16a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16a_stop_button_pressed.1
By: Accept
P [648] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [653] ->
Q [654] << stop_button_pressed@now >>
``` -/
theorem «EC16a_stop_button_pressed.1.1» :
    holds (cond% << EC16a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_prescription,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC16_Rx_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({authenticate_prescription},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC16a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16a_stop_button_pressed.2
By: Assignment
P [654] << stop_button_pressed@now >>
S [655] ->
Q [657] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC16a_stop_button_pressed.2.1» :
    holds (cond% << EC16a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC16a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC16a_timeout.1
By: Assignment
P [663] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [668] ->
Q [670] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC16a_timeout.1.1» :
    holds (cond% << EC16a_timeout_1_1 : display_message,stop_button_pressed,authenticate_prescription,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC16_Rx_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({authenticate_prescription},90.0,now) and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now
      are not ((stop_button_pressed@u and (exists v~Item that v in
      I[[stop_button_pressed::incomingBuffer::elements,u]])) or TimedOut({authenticate_prescription},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port drug_not_in_library (Accept) in UC1_9a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9a.1
By: Accept
P [676] << (drug_not_in_library@now and (exists v~Item that
                                           v in
                                            I[[drug_not_in_library::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [681] ->
Q [682] << drug_not_in_library@now >>
``` -/
theorem «UC1_9a.1.1» :
    holds (cond% << UC1_9a_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((drug_not_in_library@now and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},180.0,u))))
    implies
    (drug_not_in_library@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::drug_not_in_library]>> for assignment (Assignment, wp) in UC1_9a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9a.2
By: Assignment
P [682] << drug_not_in_library@now >>
S [683] ->
Q [684] << (Message::drug_not_in_library) = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.2.1» :
    holds (cond% << UC1_9a_2_1 : display_message,check_prescription,drug_not_in_library,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((drug_not_in_library@now)
    implies
    ((Message::drug_not_in_library) = Message::drug_not_in_library)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_9a.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9a.3
By: SendEventPort
P [684] << (I[[display_message::itm::value,now]] = Message::drug_not_in_library)
           and display_message@now
           and Occurs(display_message,now) >>
S [685] ->
Q [686] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.3.1» :
    holds (cond% << UC1_9a_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::drug_not_in_library) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::drug_not_in_library)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)]>> for assignment (Assignment, wp) in UC1_9a.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9a.4
By: Assignment
P [686] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [687] ->
Q [689] << (LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library >>
``` -/
theorem «UC1_9a.4.1» :
    holds (cond% << UC1_9a_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::drug_not_in_library)
    implies
    ((LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_9b_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9b_stop_button_pressed.1
By: Accept
P [695] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [700] ->
Q [701] << stop_button_pressed@now >>
``` -/
theorem «UC1_9b_stop_button_pressed.1.1» :
    holds (cond% << UC1_9b_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_not_in_library~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in UC1_9b_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9b_stop_button_pressed.2
By: Assignment
P [701] << stop_button_pressed@now >>
S [702] ->
Q [704] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «UC1_9b_stop_button_pressed.2.1» :
    holds (cond% << UC1_9b_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in UC1_9b_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9b_timeout.1
By: Assignment
P [710] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [715] ->
Q [717] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «UC1_9b_timeout.1.1» :
    holds (cond% << UC1_9b_timeout_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_not_in_library~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({check_prescription},90.0,now) and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port hard_limit_violated (Accept) in EC3.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3.1
By: Accept
P [723] << (hard_limit_violated@now and (exists v~Item that
                                           v in
                                            I[[hard_limit_violated::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [728] ->
Q [729] << hard_limit_violated@now >>
``` -/
theorem «EC3.1.1» :
    holds (cond% << EC3_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((hard_limit_violated@now and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},180.0,u))))
    implies
    (hard_limit_violated@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::hard_limit_violated]>> for assignment (Assignment, wp) in EC3.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3.2
By: Assignment
P [729] << hard_limit_violated@now >>
S [730] ->
Q [731] << (Message::hard_limit_violated) = Message::hard_limit_violated >>
``` -/
theorem «EC3.2.1» :
    holds (cond% << EC3_2_1 : display_message,check_prescription,hard_limit_violated,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((hard_limit_violated@now)
    implies
    ((Message::hard_limit_violated) = Message::hard_limit_violated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC3.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3.3
By: SendEventPort
P [731] << (I[[display_message::itm::value,now]] = Message::hard_limit_violated)
           and display_message@now
           and Occurs(display_message,now) >>
S [732] ->
Q [733] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
``` -/
theorem «EC3.3.1» :
    holds (cond% << EC3_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::hard_limit_violated) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::hard_limit_violated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)]>> for assignment (Assignment, wp) in EC3.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3.4
By: Assignment
P [733] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [734] ->
Q [736] << (LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated >>
``` -/
theorem «EC3.4.1» :
    holds (cond% << EC3_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::hard_limit_violated)
    implies
    ((LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC3a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3a_stop_button_pressed.1
By: Accept
P [742] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [747] ->
Q [748] << stop_button_pressed@now >>
``` -/
theorem «EC3a_stop_button_pressed.1.1» :
    holds (cond% << EC3a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,hard_limit_violated,prescription_okay,low_reservoir,empty_reservoir,EC3_hard_limit_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({hard_limit_violated},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC3a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3a_stop_button_pressed.2
By: Assignment
P [748] << stop_button_pressed@now >>
S [749] ->
Q [751] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC3a_stop_button_pressed.2.1» :
    holds (cond% << EC3a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC3a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3a_timeout.1
By: Assignment
P [757] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [762] ->
Q [764] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC3a_timeout.1.1» :
    holds (cond% << EC3a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,hard_limit_violated,prescription_okay,low_reservoir,empty_reservoir,EC3_hard_limit_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({hard_limit_violated},90.0,now) and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({hard_limit_violated},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port reject_soft_limit_exception (Accept) in EC2.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2.1
By: Accept
P [770] << (reject_soft_limit_exception@now and (exists v~Item that
                 v in I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [775] ->
Q [776] << reject_soft_limit_exception@now >>
``` -/
theorem «EC2.1.1» :
    holds (cond% << EC2_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((reject_soft_limit_exception@now and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},180.0,u))))
    implies
    (reject_soft_limit_exception@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected]>> for assignment (Assignment, wp) in EC2.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2.2
By: Assignment
P [776] << reject_soft_limit_exception@now >>
S [777] ->
Q [778] << (Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.2.1» :
    holds (cond% << EC2_2_1 : display_message,check_prescription,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((reject_soft_limit_exception@now)
    implies
    ((Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC2.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2.3
By: SendEventPort
P [778] << (I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)
           and display_message@now
           and Occurs(display_message,now) >>
S [779] ->
Q [780] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.3.1» :
    holds (cond% << EC2_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)]>> for assignment (Assignment, wp) in EC2.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2.4
By: Assignment
P [780] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [781] ->
Q [783] << (LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected >>
``` -/
theorem «EC2.4.1» :
    holds (cond% << EC2_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)
    implies
    ((LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC2a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2a_stop_button_pressed.1
By: Accept
P [789] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [794] ->
Q [795] << stop_button_pressed@now >>
``` -/
theorem «EC2a_stop_button_pressed.1.1» :
    holds (cond% << EC2a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,EC2_soft_limit_rejected~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({reject_soft_limit_exception},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC2a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2a_stop_button_pressed.2
By: Assignment
P [795] << stop_button_pressed@now >>
S [796] ->
Q [798] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC2a_stop_button_pressed.2.1» :
    holds (cond% << EC2a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC2a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2a_timeout.1
By: Assignment
P [804] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [809] ->
Q [811] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC2a_timeout.1.1» :
    holds (cond% << EC2a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,EC2_soft_limit_rejected~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({reject_soft_limit_exception},90.0,now) and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now
      are not ((stop_button_pressed@u and (exists v~Item that v in
      I[[stop_button_pressed::incomingBuffer::elements,u]])) or TimedOut({reject_soft_limit_exception},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port prescription_okay (Accept) in UC1_9c.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.1
By: Accept
P [817] << (prescription_okay@now and (exists v~Item that
                                         v in I[[prescription_okay::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [822] ->
Q [823] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.1.1» :
    holds (cond% << UC1_9c_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((prescription_okay@now and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},180.0,u))))
    implies
    (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door]>> for assignment (Assignment, wp) in UC1_9c.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.2
By: Assignment
P [823] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [825] ->
Q [826] << (Message::Insert_Vial_and_Close_Door) = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.2.1» :
    holds (cond% << UC1_9c_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Insert_Vial_and_Close_Door) = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_9c.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.3
By: SendEventPort
P [826] << (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [828] ->
Q [829] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.3.1» :
    holds (cond% << UC1_9c_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC1_9c.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.4
By: SendEventPort
P [829] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [831] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.1» :
    holds (cond% << UC1_9c_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in UC1_9c.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.4
By: SendEventPort
P [829] << (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [831] ->
Q [832] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.2» :
    holds (cond% << UC1_9c_4_2 : display_message,check_prescription,prescription_okay,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now and Occurs(begin_infusion,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)]>> for assignment (Assignment, wp) in UC1_9c.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.5
By: Assignment
P [832] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [834] ->
Q [836] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.5.1» :
    holds (cond% << UC1_9c_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_9c.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.6
By: SendEventPort
P [836] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [838] ->
Q [212] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.6.1» :
    holds (cond% << UC1_9c_6_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port door_closed (Accept) in UC1_10.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.1
By: Accept
P [212] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [848] ->
Q [849] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.1.1» :
    holds (cond% << UC1_10_1_1 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir,UC1_10_display_insert_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (door_closed@now
      and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are not
      ((door_closed@u and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    (door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Attach_Tube]>> for assignment (Assignment, wp) in UC1_10.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.2
By: Assignment
P [849] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [851] ->
Q [852] << (Message::Attach_Tube) = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.2.1» :
    holds (cond% << UC1_10_2_1 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Attach_Tube) = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_10.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.3
By: SendEventPort
P [852] << (I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [854] ->
Q [855] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.3.1» :
    holds (cond% << UC1_10_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[vial_loaded.itm.value := true]>> for assignment (Assignment, wp) in UC1_10.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.4
By: Assignment
P [855] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [857] ->
Q [858] << true = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.4.1» :
    holds (cond% << UC1_10_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (true = true and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)]>> for assignment (Assignment, wp) in UC1_10.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.6
By: Assignment
P [861] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [863] ->
Q [865] << (LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.6.1» :
    holds (cond% << UC1_10_6_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_10.7

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.7
By: SendEventPort
P [865] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [867] ->
Q [214] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.7.1» :
    holds (cond% << UC1_10_7_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming]>> for assignment (Assignment, wp) in UC1_11.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_11.1
By: Assignment
P [214] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [877] ->
Q [878] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.1.1» :
    holds (cond% << UC1_11_1_1 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir,UC1_11_display_attach_tube~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and TimedOut({door_closed},20.0,now)
      and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are not TimedOut({door_closed},20.0,u)))
    implies
    ((Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_11.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_11.2
By: SendEventPort
P [878] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [880] ->
Q [881] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.2.1» :
    holds (cond% << UC1_11_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)]>> for assignment (Assignment, wp) in UC1_11.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_11.3
By: Assignment
P [881] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [883] ->
Q [885] << (LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.3.1» :
    holds (cond% << UC1_11_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_11.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_11.4
By: SendEventPort
P [885] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [887] ->
Q [216] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.4.1» :
    holds (cond% << UC1_11_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in UC1_12.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.1
By: Accept
P [216] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [897] ->
Q [898] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.1.1» :
    holds (cond% << UC1_12_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_12_display_prime_pump~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming]>> for assignment (Assignment, wp) in UC1_12.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.2
By: Assignment
P [898] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [900] ->
Q [901] << (Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.2.1» :
    holds (cond% << UC1_12_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_12.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.3
By: SendEventPort
P [901] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [903] ->
Q [904] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.3.1» :
    holds (cond% << UC1_12_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_priming@now and Occurs(begin_priming,now)>> -> <<Q>> for output on event port begin_priming (SendEventPort) in UC1_12.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.4
By: SendEventPort
P [904] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_priming@now
           and Occurs(begin_priming,now) >>
S [906] ->
Q [907] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.4.1» :
    holds (cond% << UC1_12_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_priming@now and Occurs(begin_priming,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)]>> for assignment (Assignment, wp) in UC1_12.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.5
By: Assignment
P [907] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [909] ->
Q [911] << (LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.5.1» :
    holds (cond% << UC1_12_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_12.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.6
By: SendEventPort
P [911] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [913] ->
Q [218] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.6.1» :
    holds (cond% << UC1_12_6_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_13.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.1
By: Accept
P [218] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [923] ->
Q [924] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.1.1» :
    holds (cond% << UC1_13_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_prime_start~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_button_pressed@now
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_12_prime_start) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({begin_priming},6.0,u))))
    implies
    (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start]>> for assignment (Assignment, wp) in UC1_13.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.2
By: Assignment
P [924] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [926] ->
Q [927] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.2.1» :
    holds (cond% << UC1_13_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_13.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.3
By: SendEventPort
P [927] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [929] ->
Q [930] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.3.1» :
    holds (cond% << UC1_13_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and end_priming@now and Occurs(end_priming,now)>> -> <<Q>> for output on event port end_priming (SendEventPort) in UC1_13.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.4
By: SendEventPort
P [930] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [932] ->
Q [933] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.4.1» :
    holds (cond% << UC1_13_4_1 : display_message,check_prescription,prescription_okay,end_priming,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and end_priming@now and Occurs(end_priming,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)]>> for assignment (Assignment, wp) in UC1_13.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.5
By: Assignment
P [933] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [935] ->
Q [937] << (LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.5.1» :
    holds (cond% << UC1_13_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_13.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_13.6
By: SendEventPort
P [937] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [939] ->
Q [221] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.6.1» :
    holds (cond% << UC1_13_6_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Priming_Failure]>> for assignment (Assignment, wp) in EC6.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.1
By: Assignment
P [218] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [949] ->
Q [950] << (Message::Priming_Failure) = Message::Priming_Failure >>
``` -/
theorem «EC6.1.1» :
    holds (cond% << EC6_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_prime_start~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and TimedOut({begin_priming},6.0,now)
      and (forall u~Instant in birth(UC1_12_prime_start) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({begin_priming},6.0,u))))
    implies
    ((Message::Priming_Failure) = Message::Priming_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC6.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.2
By: SendEventPort
P [950] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [951] ->
Q [952] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.2.1» :
    holds (cond% << EC6_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and end_priming@now and Occurs(end_priming,now)>> -> <<Q>> for output on event port end_priming (SendEventPort) in EC6.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.3
By: SendEventPort
P [952] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [953] ->
Q [954] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.3.1» :
    holds (cond% << EC6_3_1 : display_message,check_prescription,prescription_okay,end_priming,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure) and end_priming@now and Occurs(end_priming,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and priming_failure@now and Occurs(priming_failure,now)>> -> <<Q>> for output on event port priming_failure (SendEventPort) in EC6.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.4
By: SendEventPort
P [954] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and priming_failure@now
           and Occurs(priming_failure,now) >>
S [955] ->
Q [956] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.4.1» :
    holds (cond% << EC6_4_1 : display_message,check_prescription,prescription_okay,priming_failure,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure) and priming_failure@now
      and Occurs(priming_failure,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)]>> for assignment (Assignment, wp) in EC6.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.5
By: Assignment
P [956] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [957] ->
Q [959] << (LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed >>
``` -/
theorem «EC6.5.1» :
    holds (cond% << EC6_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Priming_Failure)
    implies
    ((LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC6a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6a_stop_button_pressed.1
By: Accept
P [965] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [970] ->
Q [971] << stop_button_pressed@now >>
``` -/
theorem «EC6a_stop_button_pressed.1.1» :
    holds (cond% << EC6a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC6_display_priming_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC6_display_priming_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({begin_priming},90.0,u))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)]>> for assignment (Assignment, wp) in EC6a_stop_button_pressed.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6a_stop_button_pressed.2
By: Assignment
P [971] << stop_button_pressed@now >>
S [972] ->
Q [974] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC6a_stop_button_pressed.2.1» :
    holds (cond% << EC6a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)]>> for assignment (Assignment, wp) in EC6a_timeout.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6a_timeout.1
By: Assignment
P [980] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [985] ->
Q [987] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC6a_timeout.1.1» :
    holds (cond% << EC6a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC6_display_priming_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({begin_priming},90.0,now) and (forall u~Instant in birth(EC6_display_priming_fail) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({begin_priming},90.0,u))))
    implies
    ((LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in UC1_15.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.1
By: Accept
P [221] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [998] ->
Q [999] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.1.1» :
    holds (cond% << UC1_15_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_13_display_insert_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC1_15.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.2
By: SendEventPort
P [999] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1001] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.1» :
    holds (cond% << UC1_15_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in UC1_15.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.2
By: SendEventPort
P [999] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [1001] ->
Q [1002] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.2» :
    holds (cond% << UC1_15_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now
      and Occurs(begin_infusion,now))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)]>> for assignment (Assignment, wp) in UC1_15.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.3
By: Assignment
P [1002] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1004] ->
Q [1006] << (LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.3.1» :
    holds (cond% << UC1_15_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_15.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.4
By: SendEventPort
P [1006] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1008] ->
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.4.1» :
    holds (cond% << UC1_15_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_wristband_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_pause.1
By: Assignment
P [1013] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1018] ->
Q [1020] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.1.1» :
    holds (cond% << EC24_wristband_pause_1_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_5_display_scan_wristband~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({display_message},180.0,now) and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_wristband_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_pause.2
By: SendEventPort
P [1020] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1022] ->
Q [1023] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.2.1» :
    holds (cond% << EC24_wristband_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_wristband_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_pause.3
By: SendEventPort
P [1023] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1025] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.3.1» :
    holds (cond% << EC24_wristband_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_wristband_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_resume.1
By: Accept
P [1030] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1035] ->
Q [1036] << authentication_pass@now >>
``` -/
theorem «EC24_wristband_resume.1.1» :
    holds (cond% << EC24_wristband_resume_1_1 : display_message,scan_done,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_wristband~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_wristband) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Wristband]>> for assignment (Assignment, wp) in EC24_wristband_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_resume.2
By: Assignment
P [1036] << authentication_pass@now >>
S [1037] ->
Q [1038] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.2.1» :
    holds (cond% << EC24_wristband_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((Message::Scan_Wristband) = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_wristband_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_resume.3
By: SendEventPort
P [1038] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and display_message@now
            and Occurs(display_message,now) >>
S [1039] ->
Q [1040] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.3.1» :
    holds (cond% << EC24_wristband_resume_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Wristband) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and do_scan@now and Occurs(do_scan,now)>> -> <<Q>> for output on event port do_scan (SendEventPort) in EC24_wristband_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_resume.4
By: SendEventPort
P [1040] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1041] ->
Q [1042] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.4.1» :
    holds (cond% << EC24_wristband_resume_4_1 : display_message,do_scan,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Wristband) and do_scan@now and Occurs(do_scan,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Wristband)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_wristband_resume.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_wristband_resume.5
By: Assignment
P [1042] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1043] ->
Q [1045] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_wristband_resume.5.1» :
    holds (cond% << EC24_wristband_resume_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Scan_Wristband)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_label_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_pause.1
By: Assignment
P [1071] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1076] ->
Q [1078] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.1.1» :
    holds (cond% << EC24_label_pause_1_1 : display_message,scan_done,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_7_display_scan_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({display_message},180.0,now) and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_label_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_pause.2
By: SendEventPort
P [1078] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1080] ->
Q [1081] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.2.1» :
    holds (cond% << EC24_label_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_label_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_pause.3
By: SendEventPort
P [1081] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1083] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.3.1» :
    holds (cond% << EC24_label_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_label_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_resume.1
By: Accept
P [1088] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1093] ->
Q [1094] << authentication_pass@now >>
``` -/
theorem «EC24_label_resume.1.1» :
    holds (cond% << EC24_label_resume_1_1 : display_message,scan_done,authentication_fail,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_label~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_label) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Rx]>> for assignment (Assignment, wp) in EC24_label_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_resume.2
By: Assignment
P [1094] << authentication_pass@now >>
S [1095] ->
Q [1096] << (Message::Scan_Rx) = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.2.1» :
    holds (cond% << EC24_label_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((Message::Scan_Rx) = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_label_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_resume.3
By: SendEventPort
P [1096] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and display_message@now
            and Occurs(display_message,now) >>
S [1097] ->
Q [1098] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.3.1» :
    holds (cond% << EC24_label_resume_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Rx) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and do_scan@now and Occurs(do_scan,now)>> -> <<Q>> for output on event port do_scan (SendEventPort) in EC24_label_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_resume.4
By: SendEventPort
P [1098] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1099] ->
Q [1100] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.4.1» :
    holds (cond% << EC24_label_resume_4_1 : display_message,do_scan,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Rx) and do_scan@now and Occurs(do_scan,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Rx)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_label_resume.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_label_resume.5
By: Assignment
P [1100] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1101] ->
Q [1103] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_label_resume.5.1» :
    holds (cond% << EC24_label_resume_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Scan_Rx)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_check_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_pause.1
By: Assignment
P [1129] << TimedOut({check_prescription},180.0,now)
            and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                   not ((drug_not_in_library@u and (exists v~Item that
                         v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                             or (hard_limit_violated@u and (exists v~Item that
                                   v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                       or (reject_soft_limit_exception@u and (exists v~Item that
                                             v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                 or (prescription_okay@u and (exists v~Item that
                                                       v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                           or
                                                           TimedOut({check_prescription},180.0,u)))
                                                           >>
S [1134] ->
Q [1136] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.1.1» :
    holds (cond% << EC24_check_pause_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((TimedOut({check_prescription},180.0,now) and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]]))
      or TimedOut({check_prescription},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_check_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_pause.2
By: SendEventPort
P [1136] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1138] ->
Q [1139] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.2.1» :
    holds (cond% << EC24_check_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_check_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_pause.3
By: SendEventPort
P [1139] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1141] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.3.1» :
    holds (cond% << EC24_check_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_check_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_resume.1
By: Accept
P [1146] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1151] ->
Q [1152] << authentication_pass@now >>
``` -/
theorem «EC24_check_resume.1.1» :
    holds (cond% << EC24_check_resume_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((authentication_pass@now and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_check) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and check_prescription@now and Occurs(check_prescription,now)>> -> <<Q>> for output on event port check_prescription (SendEventPort) in EC24_check_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_resume.2
By: SendEventPort
P [1152] << authentication_pass@now
            and check_prescription@now
            and Occurs(check_prescription,now) >>
S [1153] ->
Q [1154] << authentication_pass@now >>
``` -/
theorem «EC24_check_resume.2.1» :
    holds (cond% << EC24_check_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now and check_prescription@now and Occurs(check_prescription,now))
    implies
    (authentication_pass@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_check_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_resume.3
By: Assignment
P [1154] << authentication_pass@now >>
S [1155] ->
Q [1157] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_check_resume.3.1» :
    holds (cond% << EC24_check_resume_3_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_vial_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_pause.1
By: Assignment
P [212] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1168] ->
Q [1170] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.1.1» :
    holds (cond% << EC24_vial_pause_1_1 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir,UC1_10_display_insert_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and TimedOut({display_message},180.0,now)
      and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are not
      ((door_closed@u and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_vial_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_pause.2
By: SendEventPort
P [1170] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1173] ->
Q [1174] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.2.1» :
    holds (cond% << EC24_vial_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now
      and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_vial_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_pause.3
By: SendEventPort
P [1174] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1176] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_vial_pause.3.1» :
    holds (cond% << EC24_vial_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and long_pause@now and Occurs(long_pause,now)>> -> <<Q>> for output on event port long_pause (SendEventPort) in EC24_vial_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_pause.3
By: SendEventPort
P [1174] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1176] ->
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.3.2» :
    holds (cond% << EC24_vial_pause_3_2 : display_message,check_prescription,prescription_okay,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and long_pause@now
      and Occurs(long_pause,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_vial_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.1
By: Accept
P [226] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1186] ->
Q [1187] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.1.1» :
    holds (cond% << EC24_vial_resume_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir,EC24_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (authentication_pass@now
      and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_vial) ., now are not ((authentication_pass@u
      and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (door_closed@u and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door]>> for assignment (Assignment, wp) in EC24_vial_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.2
By: Assignment
P [1187] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1189] ->
Q [1190] << (Message::Insert_Vial_and_Close_Door) = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.2.1» :
    holds (cond% << EC24_vial_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Insert_Vial_and_Close_Door) = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_vial_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.3
By: SendEventPort
P [1190] << (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1192] ->
Q [1193] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.3.1» :
    holds (cond% << EC24_vial_resume_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_vial_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.4
By: Assignment
P [1193] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1195] ->
Q [1197] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.4.1» :
    holds (cond% << EC24_vial_resume_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_vial_resume.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.5
By: SendEventPort
P [1197] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1199] ->
Q [212] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.5.1» :
    holds (cond% << EC24_vial_resume_5_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port door_closed (Accept) in EC24_vial_door.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_door.1
By: Accept
P [226] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1209] ->
Q [1210] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_door.1.1» :
    holds (cond% << EC24_vial_door_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir,EC24_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (door_closed@now
      and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_vial) ., now are not ((authentication_pass@u
      and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (door_closed@u and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,u]])))))
    implies
    (door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_vial_door

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_door
By: reduce succession
P [1210] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1212] ->
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_door.2» :
    holds (cond% << EC24_vial_door_2 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_prime_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_pause.1
By: Assignment
P [216] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1221] ->
Q [1223] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.1.1» :
    holds (cond% << EC24_prime_pause_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_12_display_prime_pump~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and TimedOut({display_message},180.0,now)
      and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_prime_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_pause.2
By: SendEventPort
P [1223] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1226] ->
Q [1227] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.2.1» :
    holds (cond% << EC24_prime_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now
      and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_prime_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_pause.3
By: SendEventPort
P [1227] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1229] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_prime_pause.3.1» :
    holds (cond% << EC24_prime_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and long_pause@now and Occurs(long_pause,now)>> -> <<Q>> for output on event port long_pause (SendEventPort) in EC24_prime_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_pause.3
By: SendEventPort
P [1227] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1229] ->
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.3.2» :
    holds (cond% << EC24_prime_pause_3_2 : display_message,check_prescription,prescription_okay,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and long_pause@now
      and Occurs(long_pause,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_prime_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_resume.1
By: Accept
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1239] ->
Q [1240] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.1.1» :
    holds (cond% << EC24_prime_resume_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_prime~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (authentication_pass@now
      and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_prime) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming]>> for assignment (Assignment, wp) in EC24_prime_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_resume.2
By: Assignment
P [1240] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1242] ->
Q [1243] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.2.1» :
    holds (cond% << EC24_prime_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_prime_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_resume.3
By: SendEventPort
P [1243] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1245] ->
Q [1246] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.3.1» :
    holds (cond% << EC24_prime_resume_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_prime_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_resume.4
By: Assignment
P [1246] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1248] ->
Q [1250] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.4.1» :
    holds (cond% << EC24_prime_resume_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_prime_resume.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_resume.5
By: SendEventPort
P [1250] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1252] ->
Q [216] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.5.1» :
    holds (cond% << EC24_prime_resume_5_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in EC24_prime_start.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_start.1
By: Accept
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1262] ->
Q [1263] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_start.1.1» :
    holds (cond% << EC24_prime_start_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_prime~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_prime) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_prime_start

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_start
By: reduce succession
P [1263] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1265] ->
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_start.2» :
    holds (cond% << EC24_prime_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)]>> for assignment (Assignment, wp) in EC24_needle_pause.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_pause.1
By: Assignment
P [221] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1274] ->
Q [1276] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.1.1» :
    holds (cond% << EC24_needle_pause_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_13_display_insert_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and TimedOut({display_message},180.0,now)
      and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or TimedOut({display_message},180.0,u))))
    implies
    ((LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_needle_pause.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_pause.2
By: SendEventPort
P [1276] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1279] ->
Q [1280] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.2.1» :
    holds (cond% << EC24_needle_pause_2_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
      and I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now
      and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(long_pause)>> for output on event port long_pause (SendEventPort) in EC24_needle_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_pause.3
By: SendEventPort
P [1280] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1282] ->
Q [88] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_needle_pause.3.1» :
    holds (cond% << EC24_needle_pause_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and long_pause@now and Occurs(long_pause,now)>> -> <<Q>> for output on event port long_pause (SendEventPort) in EC24_needle_pause.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_pause.3
By: SendEventPort
P [1280] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1282] ->
Q [230] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.3.2» :
    holds (cond% << EC24_needle_pause_3_2 : display_message,check_prescription,prescription_okay,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true) and long_pause@now
      and Occurs(long_pause,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in EC24_needle_resume.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_resume.1
By: Accept
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1292] ->
Q [1293] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.1.1» :
    holds (cond% << EC24_needle_resume_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (authentication_pass@now
      and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_needle) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start]>> for assignment (Assignment, wp) in EC24_needle_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_resume.2
By: Assignment
P [1293] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1295] ->
Q [1296] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.2.1» :
    holds (cond% << EC24_needle_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_needle_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_resume.3
By: SendEventPort
P [1296] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1298] ->
Q [1299] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.3.1» :
    holds (cond% << EC24_needle_resume_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_needle_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_resume.4
By: Assignment
P [1299] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1301] ->
Q [1303] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.4.1» :
    holds (cond% << EC24_needle_resume_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_needle_resume.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_resume.5
By: SendEventPort
P [1303] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1305] ->
Q [221] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.5.1» :
    holds (cond% << EC24_needle_resume_5_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in EC24_needle_start.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_start.1
By: Accept
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1315] ->
Q [1316] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_start.1.1» :
    holds (cond% << EC24_needle_start_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_needle) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_needle_start

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_start
By: reduce succession
P [1316] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1318] ->
Q [230] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_start.2» :
    holds (cond% << EC24_needle_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port prescription_okay (Accept) in EC24_check_okay.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_okay.1
By: Accept
P [1322] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1327] ->
Q [1328] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.1.1» :
    holds (cond% << EC24_check_okay_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,low_reservoir,empty_reservoir,EC24_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((prescription_okay@now and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC24_check) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in EC24_check_okay.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_okay.2
By: SendEventPort
P [1328] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1330] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.2.1» :
    holds (cond% << EC24_check_okay_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in EC24_check_okay.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_okay.2
By: SendEventPort
P [1328] << (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1330] ->
Q [1331] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.2.2» :
    holds (cond% << EC24_check_okay_2_2 : display_message,check_prescription,prescription_okay,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now
      and Occurs(begin_infusion,now))
    implies
    (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)]>> for assignment (Assignment, wp) in EC24_check_okay.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_okay.3
By: Assignment
P [1331] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1333] ->
Q [1335] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.3.1» :
    holds (cond% << EC24_check_okay_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC24_check_okay.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_check_okay.4
By: SendEventPort
P [1335] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1337] ->
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.4.1» :
    holds (cond% << EC24_check_okay_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_16.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.1
By: Accept
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1347] ->
Q [1348] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.1.1» :
    holds (cond% << UC1_16_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_button_pressed@now
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in UC1_16.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.2
By: SendEventPort
P [1348] << (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1350] ->
Q [1351] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.2.1» :
    holds (cond% << UC1_16_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true) and halt_infusion@now
      and Occurs(halt_infusion,now))
    implies
    (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)]>> for assignment (Assignment, wp) in UC1_16.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.3
By: Assignment
P [1351] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1353] ->
Q [1355] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.3.1» :
    holds (cond% << UC1_16_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_16.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.4
By: SendEventPort
P [1355] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1357] ->
Q [234] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.4.1» :
    holds (cond% << UC1_16_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in UC7.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.1
By: Accept
P [234] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1367] ->
Q [1368] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.1.1» :
    holds (cond% << UC7_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC7.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.2
By: SendEventPort
P [1368] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1370] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.1» :
    holds (cond% << UC7_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in UC7.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.2
By: SendEventPort
P [1368] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1370] ->
Q [1371] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.2» :
    holds (cond% << UC7_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now
      and Occurs(begin_infusion,now))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)]>> for assignment (Assignment, wp) in UC7.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.3
By: Assignment
P [1371] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1373] ->
Q [1375] << (LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.3.1» :
    holds (cond% << UC7_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC7.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.4
By: SendEventPort
P [1375] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1377] ->
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.4.1» :
    holds (cond% << UC7_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in UC5.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.1
By: Accept
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1387] ->
Q [1388] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.1.1» :
    holds (cond% << UC5_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.2
By: SendEventPort
P [1388] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1390] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.1» :
    holds (cond% << UC5_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in UC5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.2
By: SendEventPort
P [1388] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1390] ->
Q [1391] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.2» :
    holds (cond% << UC5_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now
      and Occurs(begin_infusion,now))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)]>> for assignment (Assignment, wp) in UC5.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.3
By: Assignment
P [1391] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1393] ->
Q [1395] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.3.1» :
    holds (cond% << UC5_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC5.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.4
By: SendEventPort
P [1395] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1397] ->
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.4.1» :
    holds (cond% << UC5_4_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port low_reservoir (Accept) in EC20.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20.1
By: Accept
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (low_reservoir@now and (exists v~Item that
                                         v in I[[low_reservoir::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1407] ->
Q [1408] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC20.1.1» :
    holds (cond% << EC20_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (low_reservoir@now
      and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]])))))
    implies
    (low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)]>> for assignment (Assignment, wp) in EC20.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20.2
By: Assignment
P [1408] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1410] ->
Q [1412] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC20.2.1» :
    holds (cond% << EC20_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in EC20.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20.3
By: SendEventPort
P [1412] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1414] ->
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC20.3.1» :
    holds (cond% << EC20_3_1 : display_message,check_prescription,prescription_okay,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port empty_reservoir (Accept) in EC21.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC21.1
By: Accept
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (empty_reservoir@now and (exists v~Item that
                                           v in I[[empty_reservoir::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1424] ->
Q [1425] << empty_reservoir@now >>
``` -/
theorem «EC21.1.1» :
    holds (cond% << EC21_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (empty_reservoir@now
      and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]])))))
    implies
    (empty_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)]>> for assignment (Assignment, wp) in EC21.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC21.2
By: Assignment
P [1425] << empty_reservoir@now >>
S [1426] ->
Q [1428] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC21.2.1» :
    holds (cond% << EC21_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((empty_reservoir@now)
    implies
    ((LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_17a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17a.1
By: Accept
P [234] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1439] ->
Q [1440] << stop_button_pressed@now >>
``` -/
theorem «UC1_17a.1.1» :
    holds (cond% << UC1_17a_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_button_pressed@now
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)]>> for assignment (Assignment, wp) in UC1_17a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17a.2
By: Assignment
P [1440] << stop_button_pressed@now >>
S [1441] ->
Q [1443] << (LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended >>
``` -/
theorem «UC1_17a.2.1» :
    holds (cond% << UC1_17a_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop]>> for assignment (Assignment, wp) in UC1_17.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17.1
By: Assignment
P [1449] << true >>
S [1453] ->
Q [1454] << (Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.1.1» :
    holds (cond% << UC1_17_1_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_17.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17.2
By: SendEventPort
P [1454] << (I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1455] ->
Q [1456] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.2.1» :
    holds (cond% << UC1_17_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[sound_type.itm.value := iPCA_Types::PcaSound::Silence]>> for assignment (Assignment, wp) in UC1_17.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17.3
By: Assignment
P [1456] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1457] ->
Q [1458] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_17.3.1» :
    holds (cond% << UC1_17_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)
    implies
    ((PcaSound::Silence) = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_18.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.1
By: Accept
P [1464] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1469] ->
Q [1470] << stop_button_pressed@now >>
``` -/
theorem «UC1_18.1.1» :
    holds (cond% << UC1_18_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_17_remove_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_17_remove_needle) ., now are not
      (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush]>> for assignment (Assignment, wp) in UC1_18.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.2
By: Assignment
P [1470] << stop_button_pressed@now >>
S [1471] ->
Q [1473] << (Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.2.1» :
    holds (cond% << UC1_18_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) =
      Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_18.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.3
By: SendEventPort
P [1473] << (I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
            and display_message@now
            and Occurs(display_message,now) >>
S [1474] ->
Q [1475] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.3.1» :
    holds (cond% << UC1_18_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
      and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[vial_loaded.itm.value := false]>> for assignment (Assignment, wp) in UC1_18.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.4
By: Assignment
P [1475] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1476] ->
Q [1477] << false = false >>
``` -/
theorem «UC1_18.4.1» :
    holds (cond% << UC1_18_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
    implies
    (false = false)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)]>> for assignment (Assignment, wp) in UC1_18.6

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.6
By: Assignment
P [1479] << I[[vial_loaded::itm::value,now]] = false >>
S [1480] ->
Q [1482] << (LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed >>
``` -/
theorem «UC1_18.6.1» :
    holds (cond% << UC1_18_6_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[vial_loaded::itm::value,now]] = false)
    implies
    ((LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port flush_button_pressed (Accept) in UC8_4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.1
By: Accept
P [1488] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1493] ->
Q [1494] << flush_button_pressed@now >>
``` -/
theorem «UC8_4.1.1» :
    holds (cond% << UC8_4_1_1 : display_message,flush_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC8_2_display_replace_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((flush_button_pressed@now and (exists v~Item that v in I[[flush_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are not
      (flush_button_pressed@u and (exists v~Item that v in I[[flush_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (flush_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Flushing_Press_Stop_To_End]>> for assignment (Assignment, wp) in UC8_4.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.2
By: Assignment
P [1494] << flush_button_pressed@now >>
S [1495] ->
Q [1497] << (Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.2.1» :
    holds (cond% << UC8_4_2_1 : display_message,flush_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((flush_button_pressed@now)
    implies
    ((Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC8_4.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.3
By: SendEventPort
P [1497] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and display_message@now
            and Occurs(display_message,now) >>
S [1498] ->
Q [1499] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.3.1» :
    holds (cond% << UC8_4_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_flushing@now and Occurs(begin_flushing,now)>> -> <<Q>> for output on event port begin_flushing (SendEventPort) in UC8_4.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.4
By: SendEventPort
P [1499] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and begin_flushing@now
            and Occurs(begin_flushing,now) >>
S [1500] ->
Q [1501] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.4.1» :
    holds (cond% << UC8_4_4_1 : display_message,check_prescription,prescription_okay,begin_flushing,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End) and begin_flushing@now
      and Occurs(begin_flushing,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)]>> for assignment (Assignment, wp) in UC8_4.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.5
By: Assignment
P [1501] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1502] ->
Q [1504] << (LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started >>
``` -/
theorem «UC8_4.5.1» :
    holds (cond% << UC8_4_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
    implies
    ((LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC8_5.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_5.1
By: Accept
P [1510] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1515] ->
Q [1516] << stop_button_pressed@now >>
``` -/
theorem «UC8_5.1.1» :
    holds (cond% << UC8_5_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC8_5_flushing~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC8_5_flushing) ., now are not
      (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop]>> for assignment (Assignment, wp) in UC8_5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_5.2
By: Assignment
P [1516] << stop_button_pressed@now >>
S [1517] ->
Q [1519] << (Message::Remove_Flushing_Liquid_Then_Press_Stop) =
                Message::Remove_Flushing_Liquid_Then_Press_Stop >>
``` -/
theorem «UC8_5.2.1» :
    holds (cond% << UC8_5_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((Message::Remove_Flushing_Liquid_Then_Press_Stop) = Message::Remove_Flushing_Liquid_Then_Press_Stop)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC8_5.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_5.3
By: SendEventPort
P [1519] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1520] ->
Q [1521] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.3.1» :
    holds (cond% << UC8_5_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and end_flushing@now and Occurs(end_flushing,now)>> -> <<Q>> for output on event port end_flushing (SendEventPort) in UC8_5.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_5.4
By: SendEventPort
P [1521] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and end_flushing@now
            and Occurs(end_flushing,now) >>
S [1522] ->
Q [1523] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.4.1» :
    holds (cond% << UC8_5_4_1 : display_message,check_prescription,prescription_okay,end_flushing,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop) and end_flushing@now
      and Occurs(end_flushing,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)]>> for assignment (Assignment, wp) in UC8_5.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_5.5
By: Assignment
P [1523] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1524] ->
Q [1526] << (LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped >>
``` -/
theorem «UC8_5.5.1» :
    holds (cond% << UC8_5_5_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
    implies
    ((LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_19.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19.1
By: Accept
P [1532] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1537] ->
Q [1538] << stop_button_pressed@now >>
``` -/
theorem «UC1_19.1.1» :
    holds (cond% << UC1_19_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,UC1_18_display_remove_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are not
      (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::turn_off]>> for assignment (Assignment, wp) in UC1_19.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19.2
By: Assignment
P [1538] << stop_button_pressed@now >>
S [1539] ->
Q [1540] << (Message::turn_off) = Message::turn_off >>
``` -/
theorem «UC1_19.2.1» :
    holds (cond% << UC1_19_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((Message::turn_off) = Message::turn_off)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_19.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19.3
By: SendEventPort
P [1540] << (I[[display_message::itm::value,now]] = Message::turn_off)
            and display_message@now
            and Occurs(display_message,now) >>
S [1541] ->
Q [1542] << I[[display_message::itm::value,now]] = Message::turn_off >>
``` -/
theorem «UC1_19.3.1» :
    holds (cond% << UC1_19_3_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::turn_off) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::turn_off)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)]>> for assignment (Assignment, wp) in UC1_19.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19.4
By: Assignment
P [1542] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1543] ->
Q [1545] << (LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed >>
``` -/
theorem «UC1_19.4.1» :
    holds (cond% << UC1_19_4_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::turn_off)
    implies
    ((LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port turn_off (Accept) in UC1_19a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19a.1
By: Accept
P [1551] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1556] ->
Q [1557] << turn_off@now >>
``` -/
theorem «UC1_19a.1.1» :
    holds (cond% << UC1_19a_1_1 : display_message,check_prescription,prescription_okay,turn_off,low_reservoir,empty_reservoir,UC1_19_display_turn_off_pump~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((turn_off@now and (exists v~Item that v in I[[turn_off::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are not
      (turn_off@u and (exists v~Item that v in I[[turn_off::incomingBuffer::elements,u]]))))
    implies
    (turn_off@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)]>> for assignment (Assignment, wp) in UC1_19a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_19a.2
By: Assignment
P [1557] << turn_off@now >>
S [1558] ->
Q [1560] << (LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off >>
``` -/
theorem «UC1_19a.2.1» :
    holds (cond% << UC1_19a_2_1 : display_message,check_prescription,prescription_okay,turn_off,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((turn_off@now)
    implies
    ((LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off)) >>) := by
  po_tauto

end BT_2.Boss_Thread.i
