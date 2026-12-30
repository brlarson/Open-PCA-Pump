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
P [195] << true >>
S [199] ->
Q [200] << (Message::No_Message) = Message::No_Message >>
``` -/
theorem «UC1_1.1.1» : holds (cond% << UC1_1_1_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((Message::No_Message) = Message::No_Message) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_1.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.2
By: SendEventPort
P [200] << (I[[display_message::itm::value,now]] = Message::No_Message)
           and display_message@now
           and Occurs(display_message,now) >>
S [201] ->
Q [202] << I[[display_message::itm::value,now]] = Message::No_Message >>
``` -/
theorem «UC1_1.2.1» : holds (cond% << UC1_1_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [202] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [203] ->
Q [204] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_1.3.1» : holds (cond% << UC1_1_3_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [204] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [205] ->
Q [206] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «UC1_1.4.1» : holds (cond% << UC1_1_4_1 : sound_type,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[sound_type::itm::value,now]] = PcaSound::Silence) and sound_type@now and Occurs(sound_type,now))
    implies
    (I[[sound_type::itm::value,now]] = PcaSound::Silence)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)]>> for assignment (Assignment, wp) in UC1_1.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_1.5
By: Assignment
P [206] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [207] ->
Q [209] << (LoggedEvent::Power_On) = LoggedEvent::Power_On >>
``` -/
theorem «UC1_1.5.1» : holds (cond% << UC1_1_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((I[[sound_type::itm::value,now]] = PcaSound::Silence)
    implies
    ((LoggedEvent::Power_On) = LoggedEvent::Power_On)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port post_fail (Accept) in EC4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC4.1
By: Accept
P [215] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [220] ->
Q [221] << post_fail@now >>
``` -/
theorem «EC4.1.1» : holds (cond% << EC4_1_1 : post_done,post_fail,prescription_okay,EC4_POST~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [221] << post_fail@now >>
S [222] ->
Q [223] << (Message::POST_failure) = Message::POST_failure >>
``` -/
theorem «EC4.2.1» : holds (cond% << EC4_2_1 : post_fail,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [223] << (I[[display_message::itm::value,now]] = Message::POST_failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [224] ->
Q [225] << I[[display_message::itm::value,now]] = Message::POST_failure >>
``` -/
theorem «EC4.3.1» : holds (cond% << EC4_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [225] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [226] ->
Q [227] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4.4.1» : holds (cond% << EC4_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [227] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [228] ->
Q [229] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4.5.1» : holds (cond% << EC4_5_1 : sound_type,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [229] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [230] ->
Q [232] << (LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed >>
``` -/
theorem «EC4.6.1» : holds (cond% << EC4_6_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [238] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [243] ->
Q [244] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC4a.1.1» : holds (cond% << EC4a_1_1 : post_fail,prescription_okay,EC4_POST_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [244] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [245] ->
Q [246] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC4a.2.1» : holds (cond% << EC4a_2_1 : sound_type,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [246] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [247] ->
Q [249] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC4a.3.1» : holds (cond% << EC4a_3_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [255] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [260] ->
Q [261] << post_done@now >>
``` -/
theorem «EC4b.1.1» : holds (cond% << EC4b_1_1 : post_done,post_fail,prescription_okay,EC4_POST~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [261] << post_done@now >>
S [262] ->
Q [263] << (Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.2.1» : holds (cond% << EC4b_2_1 : post_done,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [263] << (I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)
           and display_message@now
           and Occurs(display_message,now) >>
S [264] ->
Q [265] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.3.1» : holds (cond% << EC4b_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [265] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [266] ->
Q [267] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4b.4.1» : holds (cond% << EC4b_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [267] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [268] ->
Q [269] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4b.5.1» : holds (cond% << EC4b_5_1 : sound_type,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [269] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [270] ->
Q [272] << (LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed >>
``` -/
theorem «EC4b.6.1» : holds (cond% << EC4b_6_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [278] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [283] ->
Q [284] << stop_button_pressed@now >>
``` -/
theorem «UC1_2.1.1» :
    holds (cond% << UC1_2_1_1 : post_done,stop_button_pressed,prescription_okay,UC1_2_make_sound~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [284] << stop_button_pressed@now >>
S [285] ->
Q [287] << (LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed >>
``` -/
theorem «UC1_2.2.1» : holds (cond% << UC1_2_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [293] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [298] ->
Q [299] << (Message::Sound_Failure) = Message::Sound_Failure >>
``` -/
theorem «EC17.1.1» :
    holds (cond% << EC17_1_1 : post_done,stop_button_pressed,prescription_okay,UC1_2_make_sound~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [299] << (I[[display_message::itm::value,now]] = Message::Sound_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [300] ->
Q [301] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
``` -/
theorem «EC17.2.1» : holds (cond% << EC17_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [301] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [302] ->
Q [303] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC17.3.1» : holds (cond% << EC17_3_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [303] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [304] ->
Q [305] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC17.4.1» : holds (cond% << EC17_4_1 : sound_type,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [305] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [306] ->
Q [308] << (LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed >>
``` -/
theorem «EC17.5.1» : holds (cond% << EC17_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [314] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [319] ->
Q [320] << stop_button_pressed@now >>
``` -/
theorem «EC17a_stop_button_pressed.1.1» :
    holds (cond% << EC17a_stop_button_pressed_1_1 : post_done,stop_button_pressed,prescription_okay,EC17_audio_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [320] << stop_button_pressed@now >>
S [321] ->
Q [323] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC17a_stop_button_pressed.2.1» :
    holds (cond% << EC17a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [329] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [334] ->
Q [336] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC17a_timeout.1.1» :
    holds (cond% << EC17a_timeout_1_1 : post_done,stop_button_pressed,prescription_okay,EC17_audio_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [342] << true >>
S [346] ->
Q [347] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «UC1_3.1.1» : holds (cond% << UC1_3_1_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((Message::Scan_Badge) = Message::Scan_Badge) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_3.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3.2
By: SendEventPort
P [347] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
           and display_message@now
           and Occurs(display_message,now) >>
S [348] ->
Q [349] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «UC1_3.2.1» : holds (cond% << UC1_3_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [355] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [360] ->
Q [361] << scan_done@now >>
``` -/
theorem «UC1_3a.1.1» : holds (cond% << UC1_3a_1_1 : scan_done,prescription_okay,UC1_3_do_scan~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_3_do_scan) ., now are not
      (scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_clinician@now and Occurs(authenticate_clinician,now)>> -> <<Q>> for output on event port authenticate_clinician (SendEventPort) in UC1_3a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_3a.2
By: SendEventPort
P [361] << scan_done@now
           and authenticate_clinician@now
           and Occurs(authenticate_clinician,now) >>
S [362] ->
Q [363] << scan_done@now >>
``` -/
theorem «UC1_3a.2.1» : holds (cond% << UC1_3a_2_1 : scan_done,authenticate_clinician,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [363] << scan_done@now >>
S [364] ->
Q [366] << (LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned >>
``` -/
theorem «UC1_3a.3.1» : holds (cond% << UC1_3a_3_1 : scan_done,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((scan_done@now)
    implies
    ((LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port authentication_pass (Accept) in UC1_4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_4.1
By: Accept
P [372] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [377] ->
Q [378] << authentication_pass@now >>
``` -/
theorem «UC1_4.1.1» :
    holds (cond% << UC1_4_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_4_authenticate_clinician~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [378] << authentication_pass@now >>
S [379] ->
Q [380] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.2.1» : holds (cond% << UC1_4_2_1 : authentication_pass,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [380] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and display_message@now
           and Occurs(display_message,now) >>
S [381] ->
Q [382] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.3.1» : holds (cond% << UC1_4_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [382] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [383] ->
Q [384] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.4.1» : holds (cond% << UC1_4_4_1 : do_scan,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [384] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [385] ->
Q [387] << (LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated >>
``` -/
theorem «UC1_4.5.1» : holds (cond% << UC1_4_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [393] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [398] ->
Q [399] << authentication_fail@now >>
``` -/
theorem «EC14.1.1» :
    holds (cond% << EC14_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_4_authenticate_clinician~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [399] << authentication_fail@now >>
S [400] ->
Q [401] << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.2.1» : holds (cond% << EC14_2_1 : authentication_fail,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [401] << (I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [402] ->
Q [403] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.3.1» : holds (cond% << EC14_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [403] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [404] ->
Q [406] << (LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.4.1» : holds (cond% << EC14_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [412] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [417] ->
Q [418] << stop_button_pressed@now >>
``` -/
theorem «EC14a_stop_button_pressed.1.1» :
    holds (cond% << EC14a_stop_button_pressed_1_1 : stop_button_pressed,authenticate_clinician,prescription_okay,EC14_clinician_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [418] << stop_button_pressed@now >>
S [419] ->
Q [421] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC14a_stop_button_pressed.2.1» :
    holds (cond% << EC14a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [427] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [432] ->
Q [434] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC14a_timeout.1.1» :
    holds (cond% << EC14a_timeout_1_1 : stop_button_pressed,authenticate_clinician,prescription_okay,EC14_clinician_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [440] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [445] ->
Q [446] << scan_done@now >>
``` -/
theorem «UC1_5.1.1» : holds (cond% << UC1_5_1_1 : scan_done,prescription_okay,UC1_5_display_scan_wristband~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are not
      (scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_patient@now and Occurs(authenticate_patient,now)>> -> <<Q>> for output on event port authenticate_patient (SendEventPort) in UC1_5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_5.2
By: SendEventPort
P [446] << scan_done@now
           and authenticate_patient@now
           and Occurs(authenticate_patient,now) >>
S [447] ->
Q [448] << scan_done@now >>
``` -/
theorem «UC1_5.2.1» : holds (cond% << UC1_5_2_1 : scan_done,authenticate_patient,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [448] << scan_done@now >>
S [449] ->
Q [451] << (LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned >>
``` -/
theorem «UC1_5.3.1» : holds (cond% << UC1_5_3_1 : scan_done,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [457] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [462] ->
Q [463] << authentication_pass@now >>
``` -/
theorem «UC1_6.1.1» :
    holds (cond% << UC1_6_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_6_authenticate_patient~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [463] << authentication_pass@now >>
S [464] ->
Q [465] << (Message::Scan_Rx) = Message::Scan_Rx >>
``` -/
theorem «UC1_6.2.1» : holds (cond% << UC1_6_2_1 : authentication_pass,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [465] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and display_message@now
           and Occurs(display_message,now) >>
S [466] ->
Q [467] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.3.1» : holds (cond% << UC1_6_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [467] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [468] ->
Q [469] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.4.1» : holds (cond% << UC1_6_4_1 : do_scan,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [469] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [470] ->
Q [472] << (LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated >>
``` -/
theorem «UC1_6.5.1» : holds (cond% << UC1_6_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [478] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [483] ->
Q [484] << authentication_fail@now >>
``` -/
theorem «EC15.1.1» :
    holds (cond% << EC15_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_6_authenticate_patient~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [484] << authentication_fail@now >>
S [485] ->
Q [486] << (Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.2.1» : holds (cond% << EC15_2_1 : authentication_fail,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [486] << (I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [487] ->
Q [488] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.3.1» : holds (cond% << EC15_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [488] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [489] ->
Q [491] << (LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated >>
``` -/
theorem «EC15.4.1» : holds (cond% << EC15_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [497] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [502] ->
Q [503] << stop_button_pressed@now >>
``` -/
theorem «EC15a_stop_button_pressed.1.1» :
    holds (cond% << EC15a_stop_button_pressed_1_1 : stop_button_pressed,authenticate_patient,prescription_okay,EC15_patient_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [503] << stop_button_pressed@now >>
S [504] ->
Q [506] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC15a_stop_button_pressed.2.1» :
    holds (cond% << EC15a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [512] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [517] ->
Q [519] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC15a_timeout.1.1» :
    holds (cond% << EC15a_timeout_1_1 : stop_button_pressed,authenticate_patient,prescription_okay,EC15_patient_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [525] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [530] ->
Q [531] << scan_done@now >>
``` -/
theorem «UC1_7.1.1» : holds (cond% << UC1_7_1_1 : scan_done,prescription_okay,UC1_7_display_scan_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are not
      (scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and authenticate_prescription@now and Occurs(authenticate_prescription,now)>> -> <<Q>> for output on event port authenticate_prescription (SendEventPort) in UC1_7.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_7.2
By: SendEventPort
P [531] << scan_done@now
           and authenticate_prescription@now
           and Occurs(authenticate_prescription,now) >>
S [532] ->
Q [533] << scan_done@now >>
``` -/
theorem «UC1_7.2.1» : holds (cond% << UC1_7_2_1 : scan_done,authenticate_prescription,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [533] << scan_done@now >>
S [534] ->
Q [536] << (LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned >>
``` -/
theorem «UC1_7.3.1» : holds (cond% << UC1_7_3_1 : scan_done,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [542] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [547] ->
Q [548] << authentication_pass@now >>
``` -/
theorem «UC1_8.1.1» :
    holds (cond% << UC1_8_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_8_authenticate_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [548] << authentication_pass@now
           and check_prescription@now
           and Occurs(check_prescription,now) >>
S [549] ->
Q [550] << authentication_pass@now >>
``` -/
theorem «UC1_8.2.1» : holds (cond% << UC1_8_2_1 : authentication_pass,check_prescription,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [550] << authentication_pass@now >>
S [551] ->
Q [553] << (LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated >>
``` -/
theorem «UC1_8.3.1» : holds (cond% << UC1_8_3_1 : authentication_pass,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [559] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [564] ->
Q [565] << authentication_fail@now >>
``` -/
theorem «EC16.1.1» :
    holds (cond% << EC16_1_1 : authentication_fail,authentication_pass,prescription_okay,UC1_8_authenticate_Rx~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [565] << authentication_fail@now >>
S [566] ->
Q [567] << (Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.2.1» : holds (cond% << EC16_2_1 : authentication_fail,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [567] << (I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [568] ->
Q [569] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.3.1» : holds (cond% << EC16_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [569] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [570] ->
Q [572] << (LoggedEvent::Prescription_Not_Authenticated) =
               LoggedEvent::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.4.1» : holds (cond% << EC16_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [578] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [583] ->
Q [584] << stop_button_pressed@now >>
``` -/
theorem «EC16a_stop_button_pressed.1.1» :
    holds (cond% << EC16a_stop_button_pressed_1_1 : stop_button_pressed,authenticate_prescription,prescription_okay,EC16_Rx_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [584] << stop_button_pressed@now >>
S [585] ->
Q [587] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC16a_stop_button_pressed.2.1» :
    holds (cond% << EC16a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [593] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [598] ->
Q [600] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC16a_timeout.1.1» :
    holds (cond% << EC16a_timeout_1_1 : stop_button_pressed,authenticate_prescription,prescription_okay,EC16_Rx_authentication_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [606] << (drug_not_in_library@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [611] ->
Q [612] << drug_not_in_library@now >>
``` -/
theorem «UC1_9a.1.1» :
    holds (cond% << UC1_9a_1_1 : drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((drug_not_in_library@now and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (drug_not_in_library@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::drug_not_in_library]>> for assignment (Assignment, wp) in UC1_9a.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9a.2
By: Assignment
P [612] << drug_not_in_library@now >>
S [613] ->
Q [614] << (Message::drug_not_in_library) = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.2.1» : holds (cond% << UC1_9a_2_1 : drug_not_in_library,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [614] << (I[[display_message::itm::value,now]] = Message::drug_not_in_library)
           and display_message@now
           and Occurs(display_message,now) >>
S [615] ->
Q [616] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.3.1» : holds (cond% << UC1_9a_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [616] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [617] ->
Q [619] << (LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library >>
``` -/
theorem «UC1_9a.4.1» : holds (cond% << UC1_9a_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [625] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [630] ->
Q [631] << stop_button_pressed@now >>
``` -/
theorem «UC1_9b_stop_button_pressed.1.1» :
    holds (cond% << UC1_9b_stop_button_pressed_1_1 : stop_button_pressed,check_prescription,prescription_okay,UC1_9_drug_not_in_library~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [631] << stop_button_pressed@now >>
S [632] ->
Q [634] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «UC1_9b_stop_button_pressed.2.1» :
    holds (cond% << UC1_9b_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [640] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [645] ->
Q [647] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «UC1_9b_timeout.1.1» :
    holds (cond% << UC1_9b_timeout_1_1 : stop_button_pressed,check_prescription,prescription_okay,UC1_9_drug_not_in_library~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [653] << (hard_limit_violated@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [658] ->
Q [659] << hard_limit_violated@now >>
``` -/
theorem «EC3.1.1» :
    holds (cond% << EC3_1_1 : drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((hard_limit_violated@now and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (hard_limit_violated@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::hard_limit_violated]>> for assignment (Assignment, wp) in EC3.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC3.2
By: Assignment
P [659] << hard_limit_violated@now >>
S [660] ->
Q [661] << (Message::hard_limit_violated) = Message::hard_limit_violated >>
``` -/
theorem «EC3.2.1» : holds (cond% << EC3_2_1 : hard_limit_violated,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [661] << (I[[display_message::itm::value,now]] = Message::hard_limit_violated)
           and display_message@now
           and Occurs(display_message,now) >>
S [662] ->
Q [663] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
``` -/
theorem «EC3.3.1» : holds (cond% << EC3_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [663] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [664] ->
Q [666] << (LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated >>
``` -/
theorem «EC3.4.1» : holds (cond% << EC3_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [672] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [677] ->
Q [678] << stop_button_pressed@now >>
``` -/
theorem «EC3a_stop_button_pressed.1.1» :
    holds (cond% << EC3a_stop_button_pressed_1_1 : stop_button_pressed,hard_limit_violated,prescription_okay,EC3_hard_limit_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [678] << stop_button_pressed@now >>
S [679] ->
Q [681] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC3a_stop_button_pressed.2.1» :
    holds (cond% << EC3a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [687] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [692] ->
Q [694] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC3a_timeout.1.1» :
    holds (cond% << EC3a_timeout_1_1 : stop_button_pressed,hard_limit_violated,prescription_okay,EC3_hard_limit_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [700] << (reject_soft_limit_exception@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [705] ->
Q [706] << reject_soft_limit_exception@now >>
``` -/
theorem «EC2.1.1» :
    holds (cond% << EC2_1_1 : drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((reject_soft_limit_exception@now and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (reject_soft_limit_exception@now)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected]>> for assignment (Assignment, wp) in EC2.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC2.2
By: Assignment
P [706] << reject_soft_limit_exception@now >>
S [707] ->
Q [708] << (Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.2.1» : holds (cond% << EC2_2_1 : reject_soft_limit_exception,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [708] << (I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)
           and display_message@now
           and Occurs(display_message,now) >>
S [709] ->
Q [710] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.3.1» : holds (cond% << EC2_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [710] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [711] ->
Q [713] << (LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected >>
``` -/
theorem «EC2.4.1» : holds (cond% << EC2_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [719] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [724] ->
Q [725] << stop_button_pressed@now >>
``` -/
theorem «EC2a_stop_button_pressed.1.1» :
    holds (cond% << EC2a_stop_button_pressed_1_1 : stop_button_pressed,reject_soft_limit_exception,prescription_okay,EC2_soft_limit_rejected~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [725] << stop_button_pressed@now >>
S [726] ->
Q [728] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC2a_stop_button_pressed.2.1» :
    holds (cond% << EC2a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [734] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [739] ->
Q [741] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC2a_timeout.1.1» :
    holds (cond% << EC2a_timeout_1_1 : stop_button_pressed,reject_soft_limit_exception,prescription_okay,EC2_soft_limit_rejected~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [747] << (prescription_okay@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [752] ->
Q [753] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.1.1» :
    holds (cond% << UC1_9c_1_1 : drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,UC1_9_drug_check~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((prescription_okay@now and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_9_drug_check) ., now are not
      ((drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (hard_limit_violated@u and (exists v~Item that v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (prescription_okay@u and (exists v~Item that v in I[[prescription_okay::incomingBuffer::elements,u]])))))
    implies
    (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door]>> for assignment (Assignment, wp) in UC1_9c.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_9c.2
By: Assignment
P [753] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [755] ->
Q [756] << (Message::Insert_Vial_and_Close_Door) = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.2.1» : holds (cond% << UC1_9c_2_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [756] << (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [758] ->
Q [759] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.3.1» : holds (cond% << UC1_9c_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [759] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [761] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.1» : holds (cond% << UC1_9c_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [759] << (I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [761] ->
Q [762] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.2» : holds (cond% << UC1_9c_4_2 : prescription_okay,begin_infusion~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [762] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [764] ->
Q [766] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.5.1» : holds (cond% << UC1_9c_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [766] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [768] ->
Q [171] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.6.1» : holds (cond% << UC1_9c_6_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [171] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not (door_closed@u and (exists v~Item that
                                            v in I[[door_closed::incomingBuffer::elements,u]]))) >>
S [778] ->
Q [779] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.1.1» :
    holds (cond% << UC1_10_1_1 : prescription_okay,door_closed,UC1_10_display_insert_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (door_closed@now
      and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are not
      (door_closed@u and (exists v~Item that v in I[[door_closed::incomingBuffer::elements,u]]))))
    implies
    (door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Attach_Tube]>> for assignment (Assignment, wp) in UC1_10.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.2
By: Assignment
P [779] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [781] ->
Q [782] << (Message::Attach_Tube) = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.2.1» : holds (cond% << UC1_10_2_1 : prescription_okay,door_closed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [782] << (I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [784] ->
Q [785] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.3.1» : holds (cond% << UC1_10_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)]>> for assignment (Assignment, wp) in UC1_10.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.4
By: Assignment
P [785] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [787] ->
Q [789] << (LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.4.1» : holds (cond% << UC1_10_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    ((LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and log_event@now and Occurs(log_event,now)>> -> <<Q>> for output on event port log_event (SendEventPort) in UC1_10.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_10.5
By: SendEventPort
P [789] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [791] ->
Q [173] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.5.1» : holds (cond% << UC1_10_5_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [173] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [801] ->
Q [802] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.1.1» :
    holds (cond% << UC1_11_1_1 : prescription_okay,door_closed,UC1_11_display_attach_tube~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [802] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [804] ->
Q [805] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.2.1» : holds (cond% << UC1_11_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [805] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [807] ->
Q [809] << (LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.3.1» : holds (cond% << UC1_11_3_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [809] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [811] ->
Q [175] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.4.1» : holds (cond% << UC1_11_4_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [175] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [821] ->
Q [822] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.1.1» :
    holds (cond% << UC1_12_1_1 : start_button_pressed,prescription_okay,UC1_12_display_prime_pump~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are not
      (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming]>> for assignment (Assignment, wp) in UC1_12.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_12.2
By: Assignment
P [822] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [824] ->
Q [825] << (Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.2.1» : holds (cond% << UC1_12_2_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [825] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [827] ->
Q [828] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.3.1» : holds (cond% << UC1_12_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [828] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_priming@now
           and Occurs(begin_priming,now) >>
S [830] ->
Q [831] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.4.1» : holds (cond% << UC1_12_4_1 : prescription_okay,begin_priming~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [831] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [833] ->
Q [835] << (LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.5.1» : holds (cond% << UC1_12_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [835] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [837] ->
Q [177] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.6.1» : holds (cond% << UC1_12_6_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [177] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [847] ->
Q [848] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.1.1» :
    holds (cond% << UC1_13_1_1 : stop_button_pressed,prescription_okay,begin_priming,UC1_12_prime_start~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [848] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [850] ->
Q [851] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.2.1» : holds (cond% << UC1_13_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [851] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [853] ->
Q [854] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.3.1» : holds (cond% << UC1_13_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [854] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [856] ->
Q [857] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.4.1» : holds (cond% << UC1_13_4_1 : prescription_okay,end_priming~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [857] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [859] ->
Q [861] << (LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.5.1» : holds (cond% << UC1_13_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [861] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [863] ->
Q [180] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.6.1» : holds (cond% << UC1_13_6_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [177] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [873] ->
Q [874] << (Message::Priming_Failure) = Message::Priming_Failure >>
``` -/
theorem «EC6.1.1» :
    holds (cond% << EC6_1_1 : stop_button_pressed,prescription_okay,begin_priming,UC1_12_prime_start~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [874] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [875] ->
Q [876] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.2.1» : holds (cond% << EC6_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [876] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [877] ->
Q [878] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.3.1» : holds (cond% << EC6_3_1 : prescription_okay,end_priming~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [878] << (I[[display_message::itm::value,now]] = Message::Priming_Failure)
           and priming_failure@now
           and Occurs(priming_failure,now) >>
S [879] ->
Q [880] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
``` -/
theorem «EC6.4.1» : holds (cond% << EC6_4_1 : prescription_okay,priming_failure~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [880] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [881] ->
Q [883] << (LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed >>
``` -/
theorem «EC6.5.1» : holds (cond% << EC6_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [889] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [894] ->
Q [895] << stop_button_pressed@now >>
``` -/
theorem «EC6a_stop_button_pressed.1.1» :
    holds (cond% << EC6a_stop_button_pressed_1_1 : stop_button_pressed,prescription_okay,begin_priming,EC6_display_priming_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [895] << stop_button_pressed@now >>
S [896] ->
Q [898] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC6a_stop_button_pressed.2.1» :
    holds (cond% << EC6a_stop_button_pressed_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [904] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [909] ->
Q [911] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC6a_timeout.1.1» :
    holds (cond% << EC6a_timeout_1_1 : stop_button_pressed,prescription_okay,begin_priming,EC6_display_priming_fail~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [180] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [922] ->
Q [923] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.1.1» :
    holds (cond% << UC1_15_1_1 : start_button_pressed,prescription_okay,UC1_13_display_insert_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are not
      (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]]))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC1_15.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_15.2
By: SendEventPort
P [923] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [925] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.1» : holds (cond% << UC1_15_2_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [923] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [925] ->
Q [926] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.2» : holds (cond% << UC1_15_2_2 : start_button_pressed,prescription_okay,begin_infusion~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [926] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [928] ->
Q [930] << (LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.3.1» : holds (cond% << UC1_15_3_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [930] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [932] ->
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.4.1» : holds (cond% << UC1_15_4_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_16.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.1
By: Accept
P [182] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [942] ->
Q [943] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.1.1» :
    holds (cond% << UC1_16_1_1 : stop_button_pressed,start_button_pressed,prescription_okay,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (stop_button_pressed@now
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and halt_infusion@now and Occurs(halt_infusion,now)>> -> <<Q>> for output on event port halt_infusion (SendEventPort) in UC1_16.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_16.2
By: SendEventPort
P [943] << (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and halt_infusion@now
           and Occurs(halt_infusion,now) >>
S [945] ->
Q [946] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.2.1» : holds (cond% << UC1_16_2_1 : stop_button_pressed,prescription_okay,halt_infusion~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [946] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [948] ->
Q [950] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.3.1» : holds (cond% << UC1_16_3_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [950] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [952] ->
Q [184] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.4.1» : holds (cond% << UC1_16_4_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [184] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [962] ->
Q [963] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.1.1» :
    holds (cond% << UC7_1_1 : stop_button_pressed,start_button_pressed,prescription_okay,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [963] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [965] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.1» : holds (cond% << UC7_2_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [963] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [965] ->
Q [966] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.2» : holds (cond% << UC7_2_2 : start_button_pressed,prescription_okay,begin_infusion~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [966] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [968] ->
Q [970] << (LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.3.1» : holds (cond% << UC7_3_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [970] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [972] ->
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.4.1» : holds (cond% << UC7_4_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [182] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [982] ->
Q [983] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.1.1» :
    holds (cond% << UC5_1_1 : stop_button_pressed,start_button_pressed,prescription_okay,UC1_15_continue_basal~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (start_button_pressed@now
      and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(UC1_15_continue_basal) ., now are not
      ((stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (start_button_pressed@u and (exists v~Item that v in I[[start_button_pressed::incomingBuffer::elements,u]])))))
    implies
    (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(begin_infusion)>> for output on event port begin_infusion (SendEventPort) in UC5.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC5.2
By: SendEventPort
P [983] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [985] ->
Q [65] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.1» : holds (cond% << UC5_2_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [983] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [985] ->
Q [986] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.2» : holds (cond% << UC5_2_2 : start_button_pressed,prescription_okay,begin_infusion~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [986] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [988] ->
Q [990] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.3.1» : holds (cond% << UC5_3_1 : start_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [990] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [992] ->
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.4.1» : holds (cond% << UC5_4_1 : prescription_okay,log_event~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed and I[[iPCA_Assertions::RxOKAY,now]] = true)
      and log_event@now and Occurs(log_event,now))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in UC1_17a.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17a.1
By: Accept
P [184] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1002] ->
Q [1003] << stop_button_pressed@now >>
``` -/
theorem «UC1_17a.1.1» :
    holds (cond% << UC1_17a_1_1 : stop_button_pressed,start_button_pressed,prescription_okay,UC1_16_stop_button_pressed~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1003] << stop_button_pressed@now >>
S [1004] ->
Q [1006] << (LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended >>
``` -/
theorem «UC1_17a.2.1» : holds (cond% << UC1_17a_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1012] << true >>
S [1016] ->
Q [1017] << (Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.1.1» : holds (cond% << UC1_17_1_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in UC1_17.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_17.2
By: SendEventPort
P [1017] << (I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1018] ->
Q [1019] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.2.1» : holds (cond% << UC1_17_2_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1019] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1020] ->
Q [1021] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_17.3.1» : holds (cond% << UC1_17_3_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1027] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1032] ->
Q [1033] << stop_button_pressed@now >>
``` -/
theorem «UC1_18.1.1» :
    holds (cond% << UC1_18_1_1 : stop_button_pressed,prescription_okay,UC1_17_remove_needle~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1033] << stop_button_pressed@now >>
S [1034] ->
Q [1036] << (Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.2.1» : holds (cond% << UC1_18_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1036] << (I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
            and display_message@now
            and Occurs(display_message,now) >>
S [1037] ->
Q [1038] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.3.1» : holds (cond% << UC1_18_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
      and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)]>> for assignment (Assignment, wp) in UC1_18.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC1_18.4
By: Assignment
P [1038] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1039] ->
Q [1041] << (LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed >>
``` -/
theorem «UC1_18.4.1» : holds (cond% << UC1_18_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
    implies
    ((LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port flush_button_pressed (Accept) in UC8_4.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::UC8_4.1
By: Accept
P [1047] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1052] ->
Q [1053] << flush_button_pressed@now >>
``` -/
theorem «UC8_4.1.1» :
    holds (cond% << UC8_4_1_1 : flush_button_pressed,prescription_okay,UC8_2_display_replace_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1053] << flush_button_pressed@now >>
S [1054] ->
Q [1056] << (Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.2.1» : holds (cond% << UC8_4_2_1 : flush_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1056] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and display_message@now
            and Occurs(display_message,now) >>
S [1057] ->
Q [1058] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.3.1» : holds (cond% << UC8_4_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1058] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and begin_flushing@now
            and Occurs(begin_flushing,now) >>
S [1059] ->
Q [1060] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.4.1» : holds (cond% << UC8_4_4_1 : prescription_okay,begin_flushing~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1060] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1061] ->
Q [1063] << (LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started >>
``` -/
theorem «UC8_4.5.1» : holds (cond% << UC8_4_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1069] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1074] ->
Q [1075] << stop_button_pressed@now >>
``` -/
theorem «UC8_5.1.1» : holds (cond% << UC8_5_1_1 : stop_button_pressed,prescription_okay,UC8_5_flushing~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1075] << stop_button_pressed@now >>
S [1076] ->
Q [1078] << (Message::Remove_Flushing_Liquid_Then_Press_Stop) =
                Message::Remove_Flushing_Liquid_Then_Press_Stop >>
``` -/
theorem «UC8_5.2.1» : holds (cond% << UC8_5_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1078] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1079] ->
Q [1080] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.3.1» : holds (cond% << UC8_5_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1080] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and end_flushing@now
            and Occurs(end_flushing,now) >>
S [1081] ->
Q [1082] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.4.1» : holds (cond% << UC8_5_4_1 : prescription_okay,end_flushing~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1082] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1083] ->
Q [1085] << (LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped >>
``` -/
theorem «UC8_5.5.1» : holds (cond% << UC8_5_5_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1091] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1096] ->
Q [1097] << stop_button_pressed@now >>
``` -/
theorem «UC1_19.1.1» :
    holds (cond% << UC1_19_1_1 : stop_button_pressed,prescription_okay,UC1_18_display_remove_vial~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1097] << stop_button_pressed@now >>
S [1098] ->
Q [1099] << (Message::turn_off) = Message::turn_off >>
``` -/
theorem «UC1_19.2.1» : holds (cond% << UC1_19_2_1 : stop_button_pressed,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1099] << (I[[display_message::itm::value,now]] = Message::turn_off)
            and display_message@now
            and Occurs(display_message,now) >>
S [1100] ->
Q [1101] << I[[display_message::itm::value,now]] = Message::turn_off >>
``` -/
theorem «UC1_19.3.1» : holds (cond% << UC1_19_3_1 : display_message,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1101] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1102] ->
Q [1104] << (LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed >>
``` -/
theorem «UC1_19.4.1» : holds (cond% << UC1_19_4_1 : prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1110] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1115] ->
Q [1116] << turn_off@now >>
``` -/
theorem «UC1_19a.1.1» :
    holds (cond% << UC1_19a_1_1 : prescription_okay,turn_off,UC1_19_display_turn_off_pump~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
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
P [1116] << turn_off@now >>
S [1117] ->
Q [1119] << (LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off >>
``` -/
theorem «UC1_19a.2.1» : holds (cond% << UC1_19a_2_1 : prescription_okay,turn_off~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true)))
    implies
    ((turn_off@now)
    implies
    ((LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off)) >>) := by
  po_tauto

end BT_2.Boss_Thread.i
