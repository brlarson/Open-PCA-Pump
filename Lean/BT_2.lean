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
P [271] << true >>
S [275] ->
Q [276] << (Message::No_Message) = Message::No_Message >>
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
P [276] << (I[[display_message::itm::value,now]] = Message::No_Message)
           and display_message@now
           and Occurs(display_message,now) >>
S [277] ->
Q [278] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [278] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [279] ->
Q [280] << (PcaSound::Silence) = PcaSound::Silence >>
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
P [280] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [281] ->
Q [282] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [282] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [283] ->
Q [284] << false = false >>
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
P [286] << I[[vial_loaded::itm::value,now]] = false >>
S [287] ->
Q [289] << (LoggedEvent::Power_On) = LoggedEvent::Power_On >>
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
P [295] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [300] ->
Q [301] << post_fail@now >>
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
P [301] << post_fail@now >>
S [302] ->
Q [303] << (Message::POST_failure) = Message::POST_failure >>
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
P [303] << (I[[display_message::itm::value,now]] = Message::POST_failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [304] ->
Q [305] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [305] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [306] ->
Q [307] << (PcaSound::Beep) = PcaSound::Beep >>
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
P [307] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [308] ->
Q [309] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [309] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [310] ->
Q [312] << (LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed >>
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
P [318] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [323] ->
Q [324] << (PcaSound::Silence) = PcaSound::Silence >>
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
P [324] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [325] ->
Q [326] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [326] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [327] ->
Q [329] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [335] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [340] ->
Q [341] << post_done@now >>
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
P [341] << post_done@now >>
S [342] ->
Q [343] << (Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button >>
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
P [343] << (I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)
           and display_message@now
           and Occurs(display_message,now) >>
S [344] ->
Q [345] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [345] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [346] ->
Q [347] << (PcaSound::Beep) = PcaSound::Beep >>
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
P [347] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [348] ->
Q [349] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [349] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [350] ->
Q [352] << (LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed >>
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
P [358] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [363] ->
Q [364] << stop_button_pressed@now >>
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
P [364] << stop_button_pressed@now >>
S [365] ->
Q [367] << (LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed >>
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
P [373] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [378] ->
Q [379] << (Message::Sound_Failure) = Message::Sound_Failure >>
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
P [379] << (I[[display_message::itm::value,now]] = Message::Sound_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [380] ->
Q [381] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [381] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [382] ->
Q [383] << (PcaSound::Silence) = PcaSound::Silence >>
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
P [383] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [384] ->
Q [385] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [385] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [386] ->
Q [388] << (LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed >>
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
P [394] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [399] ->
Q [400] << stop_button_pressed@now >>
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
P [400] << stop_button_pressed@now >>
S [401] ->
Q [403] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [409] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [414] ->
Q [416] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [422] << true >>
S [426] ->
Q [427] << (Message::Scan_Badge) = Message::Scan_Badge >>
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
P [427] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
           and display_message@now
           and Occurs(display_message,now) >>
S [428] ->
Q [429] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [435] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [440] ->
Q [441] << scan_done@now >>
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
P [441] << scan_done@now
           and authenticate_clinician@now
           and Occurs(authenticate_clinician,now) >>
S [442] ->
Q [443] << scan_done@now >>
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
P [443] << scan_done@now >>
S [444] ->
Q [446] << (LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned >>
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
P [452] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [457] ->
Q [458] << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >>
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
P [458] << (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)
           and display_message@now
           and Occurs(display_message,now) >>
S [460] ->
Q [461] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [468] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [473] ->
Q [474] << authentication_pass@now >>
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
P [474] << authentication_pass@now >>
S [475] ->
Q [476] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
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
P [476] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and display_message@now
           and Occurs(display_message,now) >>
S [477] ->
Q [478] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [478] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [479] ->
Q [480] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [480] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [481] ->
Q [483] << (LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated >>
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
P [489] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [494] ->
Q [495] << authentication_fail@now >>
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
P [495] << authentication_fail@now >>
S [496] ->
Q [497] << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >>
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
P [497] << (I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [498] ->
Q [499] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [499] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [500] ->
Q [502] << (LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated >>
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
P [508] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [513] ->
Q [514] << stop_button_pressed@now >>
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
P [514] << stop_button_pressed@now >>
S [515] ->
Q [517] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [523] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [528] ->
Q [530] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [536] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [541] ->
Q [542] << scan_done@now >>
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
P [542] << scan_done@now
           and authenticate_patient@now
           and Occurs(authenticate_patient,now) >>
S [543] ->
Q [544] << scan_done@now >>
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
P [544] << scan_done@now >>
S [545] ->
Q [547] << (LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned >>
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
P [553] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [558] ->
Q [559] << authentication_pass@now >>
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
P [559] << authentication_pass@now >>
S [560] ->
Q [561] << (Message::Scan_Rx) = Message::Scan_Rx >>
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
P [561] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and display_message@now
           and Occurs(display_message,now) >>
S [562] ->
Q [563] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [563] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [564] ->
Q [565] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [565] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [566] ->
Q [568] << (LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated >>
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
P [574] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [579] ->
Q [580] << authentication_fail@now >>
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
P [580] << authentication_fail@now >>
S [581] ->
Q [582] << (Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated >>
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
P [582] << (I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [583] ->
Q [584] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [584] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [585] ->
Q [587] << (LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated >>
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
P [593] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [598] ->
Q [599] << stop_button_pressed@now >>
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
P [599] << stop_button_pressed@now >>
S [600] ->
Q [602] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [608] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [613] ->
Q [615] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [621] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [626] ->
Q [627] << scan_done@now >>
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
P [627] << scan_done@now
           and authenticate_prescription@now
           and Occurs(authenticate_prescription,now) >>
S [628] ->
Q [629] << scan_done@now >>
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
P [629] << scan_done@now >>
S [630] ->
Q [632] << (LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned >>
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
P [638] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [643] ->
Q [644] << authentication_pass@now >>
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
P [644] << authentication_pass@now
           and check_prescription@now
           and Occurs(check_prescription,now) >>
S [645] ->
Q [646] << authentication_pass@now >>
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
P [646] << authentication_pass@now >>
S [647] ->
Q [649] << (LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated >>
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
P [655] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [660] ->
Q [661] << authentication_fail@now >>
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
P [661] << authentication_fail@now >>
S [662] ->
Q [663] << (Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated >>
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
P [663] << (I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [664] ->
Q [665] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [665] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [666] ->
Q [668] << (LoggedEvent::Prescription_Not_Authenticated) =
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
P [674] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [679] ->
Q [680] << stop_button_pressed@now >>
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
P [680] << stop_button_pressed@now >>
S [681] ->
Q [683] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [689] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [694] ->
Q [696] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [702] << (drug_not_in_library@now and (exists v~Item that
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
S [707] ->
Q [708] << drug_not_in_library@now >>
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
P [708] << drug_not_in_library@now >>
S [709] ->
Q [710] << (Message::drug_not_in_library) = Message::drug_not_in_library >>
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
P [710] << (I[[display_message::itm::value,now]] = Message::drug_not_in_library)
           and display_message@now
           and Occurs(display_message,now) >>
S [711] ->
Q [712] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [712] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [713] ->
Q [715] << (LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library >>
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
P [721] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [726] ->
Q [727] << stop_button_pressed@now >>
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
P [727] << stop_button_pressed@now >>
S [728] ->
Q [730] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [736] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [741] ->
Q [743] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [749] << (hard_limit_violated@now and (exists v~Item that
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
S [754] ->
Q [755] << hard_limit_violated@now >>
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
P [755] << hard_limit_violated@now >>
S [756] ->
Q [757] << (Message::hard_limit_violated) = Message::hard_limit_violated >>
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
P [757] << (I[[display_message::itm::value,now]] = Message::hard_limit_violated)
           and display_message@now
           and Occurs(display_message,now) >>
S [758] ->
Q [759] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [759] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [760] ->
Q [762] << (LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated >>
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
P [768] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [773] ->
Q [774] << stop_button_pressed@now >>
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
P [774] << stop_button_pressed@now >>
S [775] ->
Q [777] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [783] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [788] ->
Q [790] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [796] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [801] ->
Q [802] << reject_soft_limit_exception@now >>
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
P [802] << reject_soft_limit_exception@now >>
S [803] ->
Q [804] << (Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected >>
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
P [804] << (I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)
           and display_message@now
           and Occurs(display_message,now) >>
S [805] ->
Q [806] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [806] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [807] ->
Q [809] << (LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected >>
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
P [815] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [820] ->
Q [821] << stop_button_pressed@now >>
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
P [821] << stop_button_pressed@now >>
S [822] ->
Q [824] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [830] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [835] ->
Q [837] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [843] << (prescription_okay@now and (exists v~Item that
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
S [848] ->
Q [849] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set]>> for assignment (Assignment, wp) in UC1_9c.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.2
By: Assignment
P [849] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [851] ->
Q [852] << (Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
    ((Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_9c.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.3
By: SendEventPort
P [852] << (I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [855] ->
Q [856] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC1_9c.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.4
By: SendEventPort
P [856] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [859] ->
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
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and begin_infusion@now and Occurs(begin_infusion,now)>> -> <<Q>> for output on event port begin_infusion (SendEventPort) in UC1_9c.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.4
By: SendEventPort
P [856] << (I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [859] ->
Q [860] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and begin_infusion@now and Occurs(begin_infusion,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)]>> for assignment (Assignment, wp) in UC1_9c.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.5
By: Assignment
P [860] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [863] ->
Q [865] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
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
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
P [865] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [867] ->
Q [235] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [235] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [877] ->
Q [878] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [878] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [880] ->
Q [881] << (Message::Attach_Tube) = Message::Attach_Tube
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
P [881] << (I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [883] ->
Q [884] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [884] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [886] ->
Q [887] << true = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [890] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [892] ->
Q [894] << (LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed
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
P [894] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [896] ->
Q [237] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [237] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [906] ->
Q [907] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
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
P [907] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [909] ->
Q [910] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [910] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [912] ->
Q [914] << (LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime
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
P [914] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [916] ->
Q [239] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [239] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [926] ->
Q [927] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [927] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [929] ->
Q [930] << (Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming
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
P [930] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [932] ->
Q [933] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [933] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_priming@now
           and Occurs(begin_priming,now) >>
S [935] ->
Q [936] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [936] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [938] ->
Q [940] << (LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started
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
P [940] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [942] ->
Q [241] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [241] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [952] ->
Q [953] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [953] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [955] ->
Q [956] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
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
P [956] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [958] ->
Q [959] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [959] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [961] ->
Q [962] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [962] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [964] ->
Q [966] << (LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped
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
P [966] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [968] ->
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [241] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [978] ->
Q [979] << (Message::Priming_Failure) = Message::Priming_Failure >>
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
P [979] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [980] ->
Q [981] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [981] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [982] ->
Q [983] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [983] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and priming_failure@now
           and Occurs(priming_failure,now) >>
S [984] ->
Q [985] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [985] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [986] ->
Q [988] << (LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed >>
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
P [994] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [999] ->
Q [1000] << stop_button_pressed@now >>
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
P [1000] << stop_button_pressed@now >>
S [1001] ->
Q [1003] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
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
P [1009] << TimedOut({begin_priming},90.0,now)
            and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({begin_priming},90.0,u))) >>
S [1014] ->
Q [1016] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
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
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1027] ->
Q [1028] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1028] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1030] ->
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
P [1028] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1030] ->
Q [1031] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1031] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1033] ->
Q [1035] << (LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started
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
P [1035] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1037] ->
Q [255] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1042] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1047] ->
Q [1049] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1049] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1051] ->
Q [1052] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1052] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1054] ->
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
P [1059] << (authentication_pass@now and (exists v~Item that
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
S [1064] ->
Q [1065] << authentication_pass@now >>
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
P [1065] << authentication_pass@now >>
S [1066] ->
Q [1067] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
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
P [1067] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and display_message@now
            and Occurs(display_message,now) >>
S [1068] ->
Q [1069] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1069] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1070] ->
Q [1071] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1071] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1072] ->
Q [1074] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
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
P [1100] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1105] ->
Q [1107] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1107] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1109] ->
Q [1110] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1110] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1112] ->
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
P [1117] << (authentication_pass@now and (exists v~Item that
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
S [1122] ->
Q [1123] << authentication_pass@now >>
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
P [1123] << authentication_pass@now >>
S [1124] ->
Q [1125] << (Message::Scan_Rx) = Message::Scan_Rx >>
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
P [1125] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and display_message@now
            and Occurs(display_message,now) >>
S [1126] ->
Q [1127] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1127] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1128] ->
Q [1129] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1129] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1130] ->
Q [1132] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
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
P [1158] << TimedOut({check_prescription},180.0,now)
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
S [1163] ->
Q [1165] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1165] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1167] ->
Q [1168] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1168] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1170] ->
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
P [1175] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1180] ->
Q [1181] << authentication_pass@now >>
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
P [1181] << authentication_pass@now
            and check_prescription@now
            and Occurs(check_prescription,now) >>
S [1182] ->
Q [1183] << authentication_pass@now >>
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
P [1183] << authentication_pass@now >>
S [1184] ->
Q [1186] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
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
P [235] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1197] ->
Q [1199] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1199] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1202] ->
Q [1203] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1203] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1205] ->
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
P [1203] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1205] ->
Q [249] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [249] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1215] ->
Q [1216] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set]>> for assignment (Assignment, wp) in EC24_vial_resume.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.2
By: Assignment
P [1216] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1218] ->
Q [1219] << (Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
    ((Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC24_vial_resume.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.3
By: SendEventPort
P [1219] << (I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1222] ->
Q [1223] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
    (((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true) and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
      and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)]>> for assignment (Assignment, wp) in EC24_vial_resume.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_resume.4
By: Assignment
P [1223] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1226] ->
Q [1228] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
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
    ((I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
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
P [1228] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1230] ->
Q [235] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [249] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1240] ->
Q [1241] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1241] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1243] ->
Q [249] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [239] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1252] ->
Q [1254] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1254] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1257] ->
Q [1258] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1258] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1260] ->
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
P [1258] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1260] ->
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1270] ->
Q [1271] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1271] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1273] ->
Q [1274] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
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
P [1274] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1276] ->
Q [1277] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [1277] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1279] ->
Q [1281] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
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
P [1281] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1283] ->
Q [239] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1293] ->
Q [1294] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1294] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1296] ->
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1305] ->
Q [1307] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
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
P [1307] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1310] ->
Q [1311] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1311] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1313] ->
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
P [1311] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1313] ->
Q [253] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [253] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1323] ->
Q [1324] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1324] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1326] ->
Q [1327] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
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
P [1327] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1329] ->
Q [1330] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [1330] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1332] ->
Q [1334] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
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
P [1334] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1336] ->
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [253] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1346] ->
Q [1347] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1347] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1349] ->
Q [253] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1353] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1358] ->
Q [1359] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1359] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1361] ->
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
P [1359] << (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1361] ->
Q [1362] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1362] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1364] ->
Q [1366] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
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
P [1366] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1368] ->
Q [249] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1378] ->
Q [1379] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.1.1» :
    holds (cond% << UC1_16_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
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
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in UC1_16.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.2
By: SendEventPort
P [1379] << (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1381] ->
Q [1382] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1382] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1384] ->
Q [1386] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped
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
P [1386] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1388] ->
Q [257] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [257] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (pump_at_KVO_rate@u and (exists v~Item that
                                            v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_button_pressed@u
                                                          and (exists v~Item that
                                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                                    >>
S [1398] ->
Q [1399] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.1.1» :
    holds (cond% << UC7_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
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
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC7.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC7.2
By: SendEventPort
P [1399] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1401] ->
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
P [1399] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1401] ->
Q [1402] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1402] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1404] ->
Q [1406] << (LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed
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
P [1406] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1408] ->
Q [255] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1418] ->
Q [1419] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.1.1» :
    holds (cond% << UC5_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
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
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.2
By: SendEventPort
P [1419] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1421] ->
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
P [1419] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1421] ->
Q [1422] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1422] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1424] ->
Q [1426] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed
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
P [1426] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1428] ->
Q [255] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1438] ->
Q [1439] << low_reservoir@now >>
``` -/
theorem «EC20.1.1» :
    holds (cond% << EC20_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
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
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (low_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)]>> for assignment (Assignment, wp) in EC20.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20.2
By: Assignment
P [1439] << low_reservoir@now >>
S [1440] ->
Q [1442] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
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
    ((low_reservoir@now)
    implies
    ((LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port empty_reservoir (Accept) in EC21.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC21.1
By: Accept
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1453] ->
Q [1454] << empty_reservoir@now >>
``` -/
theorem «EC21.1.1» :
    holds (cond% << EC21_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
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
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (empty_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)]>> for assignment (Assignment, wp) in EC21.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC21.2
By: Assignment
P [1454] << empty_reservoir@now >>
S [1455] ->
Q [1457] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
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

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port at_max_drug_per_hour (Accept) in EC13.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13.1
By: Accept
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (at_max_drug_per_hour@now and (exists v~Item that
                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1468] ->
Q [1469] << at_max_drug_per_hour@now >>
``` -/
theorem «EC13.1.1» :
    holds (cond% << EC13_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (at_max_drug_per_hour@now
      and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (at_max_drug_per_hour@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached)]>> for assignment (Assignment, wp) in EC13.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13.2
By: Assignment
P [1469] << at_max_drug_per_hour@now >>
S [1470] ->
Q [1472] << (LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached >>
``` -/
theorem «EC13.2.1» :
    holds (cond% << EC13_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((at_max_drug_per_hour@now)
    implies
    ((LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC13_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_stop.1
By: Accept
P [1478] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1483] ->
Q [1484] << stop_button_pressed@now >>
``` -/
theorem «EC13_stop.1.1» :
    holds (cond% << EC13_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in EC13_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_stop.2
By: SendEventPort
P [1484] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1485] ->
Q [1486] << stop_button_pressed@now >>
``` -/
theorem «EC13_stop.2.1» :
    holds (cond% << EC13_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now and halt_infusion@now and Occurs(halt_infusion,now))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)]>> for assignment (Assignment, wp) in EC13_stop.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_stop.3
By: Assignment
P [1486] << stop_button_pressed@now >>
S [1487] ->
Q [1489] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «EC13_stop.3.1» :
    holds (cond% << EC13_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in EC13_start.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_start.1
By: Accept
P [1495] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1500] ->
Q [1501] << start_button_pressed@now >>
``` -/
theorem «EC13_start.1.1» :
    holds (cond% << EC13_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)]>> for assignment (Assignment, wp) in EC13_start.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_start.2
By: Assignment
P [1501] << start_button_pressed@now >>
S [1502] ->
Q [1504] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «EC13_start.2.1» :
    holds (cond% << EC13_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now)
    implies
    ((LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port low_reservoir (Accept) in EC13_low.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_low.1
By: Accept
P [1510] << (low_reservoir@now and (exists v~Item that
                                      v in I[[low_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1515] ->
Q [1516] << low_reservoir@now >>
``` -/
theorem «EC13_low.1.1» :
    holds (cond% << EC13_low_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((low_reservoir@now and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (low_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)]>> for assignment (Assignment, wp) in EC13_low.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_low.2
By: Assignment
P [1516] << low_reservoir@now >>
S [1517] ->
Q [1519] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
``` -/
theorem «EC13_low.2.1» :
    holds (cond% << EC13_low_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((low_reservoir@now)
    implies
    ((LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port empty_reservoir (Accept) in EC13_empty.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_empty.1
By: Accept
P [1525] << (empty_reservoir@now and (exists v~Item that
                                        v in I[[empty_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1530] ->
Q [1531] << empty_reservoir@now >>
``` -/
theorem «EC13_empty.1.1» :
    holds (cond% << EC13_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((empty_reservoir@now and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (empty_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)]>> for assignment (Assignment, wp) in EC13_empty.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_empty.2
By: Assignment
P [1531] << empty_reservoir@now >>
S [1532] ->
Q [1534] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC13_empty.2.1» :
    holds (cond% << EC13_empty_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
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

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port at_max_drug_per_hour (Accept) in EC13_after_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_after_stop.1
By: Accept
P [257] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (at_max_drug_per_hour@now and (exists v~Item that
                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (pump_at_KVO_rate@u and (exists v~Item that
                                            v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_button_pressed@u
                                                          and (exists v~Item that
                                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                                    >>
S [1545] ->
Q [1546] << at_max_drug_per_hour@now >>
``` -/
theorem «EC13_after_stop.1.1» :
    holds (cond% << EC13_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (at_max_drug_per_hour@now
      and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (at_max_drug_per_hour@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached)]>> for assignment (Assignment, wp) in EC13_after_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_after_stop.2
By: Assignment
P [1546] << at_max_drug_per_hour@now >>
S [1547] ->
Q [1549] << (LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached >>
``` -/
theorem «EC13_after_stop.2.1» :
    holds (cond% << EC13_after_stop_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((at_max_drug_per_hour@now)
    implies
    ((LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in EC13_halt.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_halt.1
By: Accept
P [1555] << (stop_pumping_completely@now and (exists v~Item that
                                                v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1560] ->
Q [1561] << stop_pumping_completely@now >>
``` -/
theorem «EC13_halt.1.1» :
    holds (cond% << EC13_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_pumping_completely@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm)]>> for assignment (Assignment, wp) in EC13_halt.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC13_halt.2
By: Assignment
P [1561] << stop_pumping_completely@now >>
S [1562] ->
Q [1564] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «EC13_halt.2.1» :
    holds (cond% << EC13_halt_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_pumping_completely@now)
    implies
    ((LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC20_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_stop.1
By: Accept
P [1570] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (empty_reservoir@u and (exists v~Item that
                                             v in I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                 or
                                                 (stop_pumping_completely@u and (exists v~Item that
                                                       v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                           >>
S [1575] ->
Q [1576] << stop_button_pressed@now >>
``` -/
theorem «EC20_stop.1.1» :
    holds (cond% << EC20_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in EC20_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_stop.2
By: SendEventPort
P [1576] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1577] ->
Q [1578] << stop_button_pressed@now >>
``` -/
theorem «EC20_stop.2.1» :
    holds (cond% << EC20_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now and halt_infusion@now and Occurs(halt_infusion,now))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)]>> for assignment (Assignment, wp) in EC20_stop.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_stop.3
By: Assignment
P [1578] << stop_button_pressed@now >>
S [1579] ->
Q [1581] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «EC20_stop.3.1» :
    holds (cond% << EC20_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in EC20_start.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_start.1
By: Accept
P [1587] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (empty_reservoir@u and (exists v~Item that
                                             v in I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                 or
                                                 (stop_pumping_completely@u and (exists v~Item that
                                                       v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                           >>
S [1592] ->
Q [1593] << start_button_pressed@now >>
``` -/
theorem «EC20_start.1.1» :
    holds (cond% << EC20_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)]>> for assignment (Assignment, wp) in EC20_start.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_start.2
By: Assignment
P [1593] << start_button_pressed@now >>
S [1594] ->
Q [1596] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «EC20_start.2.1» :
    holds (cond% << EC20_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now)
    implies
    ((LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port empty_reservoir (Accept) in EC20_empty.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_empty.1
By: Accept
P [1602] << (empty_reservoir@now and (exists v~Item that
                                        v in I[[empty_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (empty_reservoir@u and (exists v~Item that
                                             v in I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                 or
                                                 (stop_pumping_completely@u and (exists v~Item that
                                                       v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                           >>
S [1607] ->
Q [1608] << empty_reservoir@now >>
``` -/
theorem «EC20_empty.1.1» :
    holds (cond% << EC20_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((empty_reservoir@now and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (empty_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)]>> for assignment (Assignment, wp) in EC20_empty.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_empty.2
By: Assignment
P [1608] << empty_reservoir@now >>
S [1609] ->
Q [1611] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC20_empty.2.1» :
    holds (cond% << EC20_empty_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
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

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in EC20_halt.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_halt.1
By: Accept
P [1617] << (stop_pumping_completely@now and (exists v~Item that
                                                v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (empty_reservoir@u and (exists v~Item that
                                             v in I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                 or
                                                 (stop_pumping_completely@u and (exists v~Item that
                                                       v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                           >>
S [1622] ->
Q [1623] << stop_pumping_completely@now >>
``` -/
theorem «EC20_halt.1.1» :
    holds (cond% << EC20_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(EC20_KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_pumping_completely@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm)]>> for assignment (Assignment, wp) in EC20_halt.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC20_halt.2
By: Assignment
P [1623] << stop_pumping_completely@now >>
S [1624] ->
Q [1626] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «EC20_halt.2.1» :
    holds (cond% << EC20_halt_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_pumping_completely@now)
    implies
    ((LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in KVO.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO.1
By: Accept
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1637] ->
Q [1638] << pump_at_KVO_rate@now >>
``` -/
theorem «KVO.1.1» :
    holds (cond% << KVO_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (pump_at_KVO_rate@now
      and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (pump_at_KVO_rate@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO)]>> for assignment (Assignment, wp) in KVO.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO.2
By: Assignment
P [1638] << pump_at_KVO_rate@now >>
S [1639] ->
Q [1641] << (LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO >>
``` -/
theorem «KVO.2.1» :
    holds (cond% << KVO_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,pump_at_KVO_rate~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((pump_at_KVO_rate@now)
    implies
    ((LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in KVO_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_stop.1
By: Accept
P [1647] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1652] ->
Q [1653] << stop_button_pressed@now >>
``` -/
theorem «KVO_stop.1.1» :
    holds (cond% << KVO_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in KVO_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_stop.2
By: SendEventPort
P [1653] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1654] ->
Q [1655] << stop_button_pressed@now >>
``` -/
theorem «KVO_stop.2.1» :
    holds (cond% << KVO_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now and halt_infusion@now and Occurs(halt_infusion,now))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)]>> for assignment (Assignment, wp) in KVO_stop.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_stop.3
By: Assignment
P [1655] << stop_button_pressed@now >>
S [1656] ->
Q [1658] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «KVO_stop.3.1» :
    holds (cond% << KVO_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_button_pressed@now)
    implies
    ((LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port start_button_pressed (Accept) in KVO_start.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_start.1
By: Accept
P [1664] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1669] ->
Q [1670] << start_button_pressed@now >>
``` -/
theorem «KVO_start.1.1» :
    holds (cond% << KVO_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((start_button_pressed@now and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)]>> for assignment (Assignment, wp) in KVO_start.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_start.2
By: Assignment
P [1670] << start_button_pressed@now >>
S [1671] ->
Q [1673] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «KVO_start.2.1» :
    holds (cond% << KVO_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now)
    implies
    ((LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port low_reservoir (Accept) in KVO_low.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_low.1
By: Accept
P [1679] << (low_reservoir@now and (exists v~Item that
                                      v in I[[low_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1684] ->
Q [1685] << low_reservoir@now >>
``` -/
theorem «KVO_low.1.1» :
    holds (cond% << KVO_low_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((low_reservoir@now and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (low_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)]>> for assignment (Assignment, wp) in KVO_low.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_low.2
By: Assignment
P [1685] << low_reservoir@now >>
S [1686] ->
Q [1688] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
``` -/
theorem «KVO_low.2.1» :
    holds (cond% << KVO_low_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((low_reservoir@now)
    implies
    ((LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port empty_reservoir (Accept) in KVO_empty.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_empty.1
By: Accept
P [1694] << (empty_reservoir@now and (exists v~Item that
                                        v in I[[empty_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1699] ->
Q [1700] << empty_reservoir@now >>
``` -/
theorem «KVO_empty.1.1» :
    holds (cond% << KVO_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((empty_reservoir@now and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (empty_reservoir@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)]>> for assignment (Assignment, wp) in KVO_empty.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_empty.2
By: Assignment
P [1700] << empty_reservoir@now >>
S [1701] ->
Q [1703] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «KVO_empty.2.1» :
    holds (cond% << KVO_empty_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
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

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in KVO_halt.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_halt.1
By: Accept
P [1709] << (stop_pumping_completely@now and (exists v~Item that
                                                v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                     >>
S [1714] ->
Q [1715] << stop_pumping_completely@now >>
``` -/
theorem «KVO_halt.1.1» :
    holds (cond% << KVO_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(KVO_until_stop) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_pumping_completely@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm)]>> for assignment (Assignment, wp) in KVO_halt.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_halt.2
By: Assignment
P [1715] << stop_pumping_completely@now >>
S [1716] ->
Q [1718] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «KVO_halt.2.1» :
    holds (cond% << KVO_halt_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_pumping_completely@now)
    implies
    ((LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in KVO_after_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_after_stop.1
By: Accept
P [257] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (pump_at_KVO_rate@u and (exists v~Item that
                                            v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_button_pressed@u
                                                          and (exists v~Item that
                                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                                    >>
S [1729] ->
Q [1730] << pump_at_KVO_rate@now >>
``` -/
theorem «KVO_after_stop.1.1» :
    holds (cond% << KVO_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (pump_at_KVO_rate@now
      and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (pump_at_KVO_rate@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO)]>> for assignment (Assignment, wp) in KVO_after_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::KVO_after_stop.2
By: Assignment
P [1730] << pump_at_KVO_rate@now >>
S [1731] ->
Q [1733] << (LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO >>
``` -/
theorem «KVO_after_stop.2.1» :
    holds (cond% << KVO_after_stop_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,pump_at_KVO_rate~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((pump_at_KVO_rate@now)
    implies
    ((LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in Halt.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::Halt.1
By: Accept
P [255] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                             I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                          (stop_pumping_completely@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1744] ->
Q [1745] << stop_pumping_completely@now >>
``` -/
theorem «Halt.1.1» :
    holds (cond% << Halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_pumping_completely@now
      and (exists v~Item that v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (low_reservoir@u and (exists v~Item that v in I[[low_reservoir::incomingBuffer::elements,u]]))
      or (empty_reservoir@u and (exists v~Item that v in I[[empty_reservoir::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]])))))
    implies
    (stop_pumping_completely@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm)]>> for assignment (Assignment, wp) in Halt.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::Halt.2
By: Assignment
P [1745] << stop_pumping_completely@now >>
S [1746] ->
Q [1748] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «Halt.2.1» :
    holds (cond% << Halt_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_pumping_completely@now)
    implies
    ((LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in Halt_after_stop.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::Halt_after_stop.1
By: Accept
P [257] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (pump_at_KVO_rate@u and (exists v~Item that
                                            v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_button_pressed@u
                                                          and (exists v~Item that
                                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                                    >>
S [1759] ->
Q [1760] << stop_pumping_completely@now >>
``` -/
theorem «Halt_after_stop.1.1» :
    holds (cond% << Halt_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_pumping_completely@now
      and (exists v~Item that v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are not
      ((start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (stop_pumping_completely@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm)]>> for assignment (Assignment, wp) in Halt_after_stop.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::Halt_after_stop.2
By: Assignment
P [1760] << stop_pumping_completely@now >>
S [1761] ->
Q [1763] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «Halt_after_stop.2.1» :
    holds (cond% << Halt_after_stop_2_1 : display_message,check_prescription,prescription_okay,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((stop_pumping_completely@now)
    implies
    ((LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_17a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17a.1
By: Accept
P [257] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (pump_at_KVO_rate@u and (exists v~Item that
                                            v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_button_pressed@u
                                                          and (exists v~Item that
                                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                                    >>
S [1774] ->
Q [1775] << stop_button_pressed@now >>
``` -/
theorem «UC1_17a.1.1» :
    holds (cond% << UC1_17a_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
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
      or (at_max_drug_per_hour@u and (exists v~Item that v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)]>> for assignment (Assignment, wp) in UC1_17a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17a.2
By: Assignment
P [1775] << stop_button_pressed@now >>
S [1776] ->
Q [1778] << (LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended >>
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
P [1784] << true >>
S [1788] ->
Q [1789] << (Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop >>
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
P [1789] << (I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1790] ->
Q [1791] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1791] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1792] ->
Q [1793] << (PcaSound::Silence) = PcaSound::Silence >>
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
P [1799] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1804] ->
Q [1805] << stop_button_pressed@now >>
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
P [1805] << stop_button_pressed@now >>
S [1806] ->
Q [1808] << (Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) =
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
P [1808] << (I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
            and display_message@now
            and Occurs(display_message,now) >>
S [1809] ->
Q [1810] << I[[display_message::itm::value,now]] =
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
P [1810] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1811] ->
Q [1812] << false = false >>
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
P [1814] << I[[vial_loaded::itm::value,now]] = false >>
S [1815] ->
Q [1817] << (LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed >>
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
P [1823] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1828] ->
Q [1829] << flush_button_pressed@now >>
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
P [1829] << flush_button_pressed@now >>
S [1830] ->
Q [1832] << (Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End >>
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
P [1832] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and display_message@now
            and Occurs(display_message,now) >>
S [1833] ->
Q [1834] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1834] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and begin_flushing@now
            and Occurs(begin_flushing,now) >>
S [1835] ->
Q [1836] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1836] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1837] ->
Q [1839] << (LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started >>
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
P [1845] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1850] ->
Q [1851] << stop_button_pressed@now >>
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
P [1851] << stop_button_pressed@now >>
S [1852] ->
Q [1854] << (Message::Remove_Flushing_Liquid_Then_Press_Stop) =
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
P [1854] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1855] ->
Q [1856] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1856] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and end_flushing@now
            and Occurs(end_flushing,now) >>
S [1857] ->
Q [1858] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1858] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1859] ->
Q [1861] << (LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped >>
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
P [1867] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1872] ->
Q [1873] << stop_button_pressed@now >>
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
P [1873] << stop_button_pressed@now >>
S [1874] ->
Q [1875] << (Message::turn_off) = Message::turn_off >>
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
P [1875] << (I[[display_message::itm::value,now]] = Message::turn_off)
            and display_message@now
            and Occurs(display_message,now) >>
S [1876] ->
Q [1877] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1877] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1878] ->
Q [1880] << (LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed >>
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
P [1886] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1891] ->
Q [1892] << turn_off@now >>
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
P [1892] << turn_off@now >>
S [1893] ->
Q [1895] << (LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off >>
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
