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
P [278] << true >>
S [282] ->
Q [283] << (Message::No_Message) = Message::No_Message >>
``` -/
theorem «UC1_1.1.1» :
    holds (cond% << UC1_1_1_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [283] << (I[[display_message::itm::value,now]] = Message::No_Message)
           and display_message@now
           and Occurs(display_message,now) >>
S [284] ->
Q [285] << I[[display_message::itm::value,now]] = Message::No_Message >>
``` -/
theorem «UC1_1.2.1» :
    holds (cond% << UC1_1_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [285] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [286] ->
Q [287] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_1.3.1» :
    holds (cond% << UC1_1_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [287] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [288] ->
Q [289] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «UC1_1.4.1» :
    holds (cond% << UC1_1_4_1 : display_message,sound_type,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [289] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [290] ->
Q [291] << false = false >>
``` -/
theorem «UC1_1.5.1» :
    holds (cond% << UC1_1_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [293] << I[[vial_loaded::itm::value,now]] = false >>
S [294] ->
Q [296] << (LoggedEvent::Power_On) = LoggedEvent::Power_On >>
``` -/
theorem «UC1_1.7.1» :
    holds (cond% << UC1_1_7_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [302] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [307] ->
Q [308] << post_fail@now >>
``` -/
theorem «EC4.1.1» :
    holds (cond% << EC4_1_1 : post_done,post_fail,display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC4_POST~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [308] << post_fail@now >>
S [309] ->
Q [310] << (Message::POST_failure) = Message::POST_failure >>
``` -/
theorem «EC4.2.1» :
    holds (cond% << EC4_2_1 : post_fail,display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [310] << (I[[display_message::itm::value,now]] = Message::POST_failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [311] ->
Q [312] << I[[display_message::itm::value,now]] = Message::POST_failure >>
``` -/
theorem «EC4.3.1» :
    holds (cond% << EC4_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [312] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [313] ->
Q [314] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4.4.1» :
    holds (cond% << EC4_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [314] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [315] ->
Q [316] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4.5.1» :
    holds (cond% << EC4_5_1 : display_message,sound_type,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [316] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [317] ->
Q [319] << (LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed >>
``` -/
theorem «EC4.6.1» :
    holds (cond% << EC4_6_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [325] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [330] ->
Q [331] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC4a.1.1» :
    holds (cond% << EC4a_1_1 : post_fail,display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC4_POST_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [331] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [332] ->
Q [333] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC4a.2.1» :
    holds (cond% << EC4a_2_1 : display_message,sound_type,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [333] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [334] ->
Q [336] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC4a.3.1» :
    holds (cond% << EC4a_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [342] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [347] ->
Q [348] << post_done@now >>
``` -/
theorem «EC4b.1.1» :
    holds (cond% << EC4b_1_1 : post_done,post_fail,display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC4_POST~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [348] << post_done@now >>
S [349] ->
Q [350] << (Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.2.1» :
    holds (cond% << EC4b_2_1 : post_done,display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [350] << (I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button)
           and display_message@now
           and Occurs(display_message,now) >>
S [351] ->
Q [352] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
``` -/
theorem «EC4b.3.1» :
    holds (cond% << EC4b_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [352] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [353] ->
Q [354] << (PcaSound::Beep) = PcaSound::Beep >>
``` -/
theorem «EC4b.4.1» :
    holds (cond% << EC4b_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [354] << (I[[sound_type::itm::value,now]] = PcaSound::Beep)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [355] ->
Q [356] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
``` -/
theorem «EC4b.5.1» :
    holds (cond% << EC4b_5_1 : display_message,sound_type,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [356] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [357] ->
Q [359] << (LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed >>
``` -/
theorem «EC4b.6.1» :
    holds (cond% << EC4b_6_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [365] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [370] ->
Q [371] << stop_button_pressed@now >>
``` -/
theorem «UC1_2.1.1» :
    holds (cond% << UC1_2_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_2_make_sound~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [371] << stop_button_pressed@now >>
S [372] ->
Q [374] << (LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed >>
``` -/
theorem «UC1_2.2.1» :
    holds (cond% << UC1_2_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [380] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [385] ->
Q [386] << (Message::Sound_Failure) = Message::Sound_Failure >>
``` -/
theorem «EC17.1.1» :
    holds (cond% << EC17_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_2_make_sound~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [386] << (I[[display_message::itm::value,now]] = Message::Sound_Failure)
           and display_message@now
           and Occurs(display_message,now) >>
S [387] ->
Q [388] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
``` -/
theorem «EC17.2.1» :
    holds (cond% << EC17_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [388] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [389] ->
Q [390] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «EC17.3.1» :
    holds (cond% << EC17_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [390] << (I[[sound_type::itm::value,now]] = PcaSound::Silence)
           and sound_type@now
           and Occurs(sound_type,now) >>
S [391] ->
Q [392] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
``` -/
theorem «EC17.4.1» :
    holds (cond% << EC17_4_1 : display_message,sound_type,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [392] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [393] ->
Q [395] << (LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed >>
``` -/
theorem «EC17.5.1» :
    holds (cond% << EC17_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [401] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [406] ->
Q [407] << stop_button_pressed@now >>
``` -/
theorem «EC17a_stop_button_pressed.1.1» :
    holds (cond% << EC17a_stop_button_pressed_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC17_audio_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [407] << stop_button_pressed@now >>
S [408] ->
Q [410] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC17a_stop_button_pressed.2.1» :
    holds (cond% << EC17a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [416] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [421] ->
Q [423] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC17a_timeout.1.1» :
    holds (cond% << EC17a_timeout_1_1 : post_done,display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC17_audio_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [429] << true >>
S [433] ->
Q [434] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «UC1_3.1.1» :
    holds (cond% << UC1_3_1_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [434] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
           and display_message@now
           and Occurs(display_message,now) >>
S [435] ->
Q [436] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «UC1_3.2.1» :
    holds (cond% << UC1_3_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [442] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [447] ->
Q [448] << scan_done@now >>
``` -/
theorem «UC1_3a.1.1» :
    holds (cond% << UC1_3a_1_1 : display_message,do_scan,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_3_do_scan~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [448] << scan_done@now
           and authenticate_clinician@now
           and Occurs(authenticate_clinician,now) >>
S [449] ->
Q [450] << scan_done@now >>
``` -/
theorem «UC1_3a.2.1» :
    holds (cond% << UC1_3a_2_1 : display_message,scan_done,authenticate_clinician,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [450] << scan_done@now >>
S [451] ->
Q [453] << (LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned >>
``` -/
theorem «UC1_3a.3.1» :
    holds (cond% << UC1_3a_3_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [459] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [464] ->
Q [465] << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «UC1_3_rescan.1.1» :
    holds (cond% << UC1_3_rescan_1_1 : display_message,do_scan,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_3_do_scan~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [465] << (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)
           and display_message@now
           and Occurs(display_message,now) >>
S [467] ->
Q [468] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «UC1_3_rescan.2.1» :
    holds (cond% << UC1_3_rescan_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [475] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [480] ->
Q [481] << authentication_pass@now >>
``` -/
theorem «UC1_4.1.1» :
    holds (cond% << UC1_4_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_4_authenticate_clinician~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [481] << authentication_pass@now >>
S [482] ->
Q [483] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.2.1» :
    holds (cond% << UC1_4_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [483] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and display_message@now
           and Occurs(display_message,now) >>
S [484] ->
Q [485] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.3.1» :
    holds (cond% << UC1_4_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [485] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [486] ->
Q [487] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «UC1_4.4.1» :
    holds (cond% << UC1_4_4_1 : display_message,do_scan,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [487] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [488] ->
Q [490] << (LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated >>
``` -/
theorem «UC1_4.5.1» :
    holds (cond% << UC1_4_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [496] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [501] ->
Q [502] << authentication_fail@now >>
``` -/
theorem «EC14.1.1» :
    holds (cond% << EC14_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_4_authenticate_clinician~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [502] << authentication_fail@now >>
S [503] ->
Q [504] << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.2.1» :
    holds (cond% << EC14_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [504] << (I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [505] ->
Q [506] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.3.1» :
    holds (cond% << EC14_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [506] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [507] ->
Q [509] << (LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated >>
``` -/
theorem «EC14.4.1» :
    holds (cond% << EC14_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [515] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [520] ->
Q [521] << stop_button_pressed@now >>
``` -/
theorem «EC14a_stop_button_pressed.1.1» :
    holds (cond% << EC14a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_clinician,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC14_clinician_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [521] << stop_button_pressed@now >>
S [522] ->
Q [524] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC14a_stop_button_pressed.2.1» :
    holds (cond% << EC14a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [530] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [535] ->
Q [537] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC14a_timeout.1.1» :
    holds (cond% << EC14a_timeout_1_1 : display_message,stop_button_pressed,authenticate_clinician,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC14_clinician_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [543] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [548] ->
Q [549] << scan_done@now >>
``` -/
theorem «UC1_5.1.1» :
    holds (cond% << UC1_5_1_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_5_display_scan_wristband~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [549] << scan_done@now
           and authenticate_patient@now
           and Occurs(authenticate_patient,now) >>
S [550] ->
Q [551] << scan_done@now >>
``` -/
theorem «UC1_5.2.1» :
    holds (cond% << UC1_5_2_1 : display_message,scan_done,authenticate_patient,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [551] << scan_done@now >>
S [552] ->
Q [554] << (LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned >>
``` -/
theorem «UC1_5.3.1» :
    holds (cond% << UC1_5_3_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [560] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [565] ->
Q [566] << authentication_pass@now >>
``` -/
theorem «UC1_6.1.1» :
    holds (cond% << UC1_6_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_6_authenticate_patient~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [566] << authentication_pass@now >>
S [567] ->
Q [568] << (Message::Scan_Rx) = Message::Scan_Rx >>
``` -/
theorem «UC1_6.2.1» :
    holds (cond% << UC1_6_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [568] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and display_message@now
           and Occurs(display_message,now) >>
S [569] ->
Q [570] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.3.1» :
    holds (cond% << UC1_6_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [570] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
           and do_scan@now
           and Occurs(do_scan,now) >>
S [571] ->
Q [572] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «UC1_6.4.1» :
    holds (cond% << UC1_6_4_1 : display_message,do_scan,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [572] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [573] ->
Q [575] << (LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated >>
``` -/
theorem «UC1_6.5.1» :
    holds (cond% << UC1_6_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [581] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [586] ->
Q [587] << authentication_fail@now >>
``` -/
theorem «EC15.1.1» :
    holds (cond% << EC15_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_6_authenticate_patient~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [587] << authentication_fail@now >>
S [588] ->
Q [589] << (Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.2.1» :
    holds (cond% << EC15_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [589] << (I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [590] ->
Q [591] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
``` -/
theorem «EC15.3.1» :
    holds (cond% << EC15_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [591] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [592] ->
Q [594] << (LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated >>
``` -/
theorem «EC15.4.1» :
    holds (cond% << EC15_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [600] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [605] ->
Q [606] << stop_button_pressed@now >>
``` -/
theorem «EC15a_stop_button_pressed.1.1» :
    holds (cond% << EC15a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_patient,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC15_patient_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [606] << stop_button_pressed@now >>
S [607] ->
Q [609] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC15a_stop_button_pressed.2.1» :
    holds (cond% << EC15a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [615] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [620] ->
Q [622] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC15a_timeout.1.1» :
    holds (cond% << EC15a_timeout_1_1 : display_message,stop_button_pressed,authenticate_patient,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC15_patient_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [628] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [633] ->
Q [634] << scan_done@now >>
``` -/
theorem «UC1_7.1.1» :
    holds (cond% << UC1_7_1_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_7_display_scan_Rx~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [634] << scan_done@now
           and authenticate_prescription@now
           and Occurs(authenticate_prescription,now) >>
S [635] ->
Q [636] << scan_done@now >>
``` -/
theorem «UC1_7.2.1» :
    holds (cond% << UC1_7_2_1 : display_message,scan_done,authenticate_prescription,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [636] << scan_done@now >>
S [637] ->
Q [639] << (LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned >>
``` -/
theorem «UC1_7.3.1» :
    holds (cond% << UC1_7_3_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [645] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [650] ->
Q [651] << authentication_pass@now >>
``` -/
theorem «UC1_8.1.1» :
    holds (cond% << UC1_8_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_8_authenticate_Rx~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [651] << authentication_pass@now
           and check_prescription@now
           and Occurs(check_prescription,now) >>
S [652] ->
Q [653] << authentication_pass@now >>
``` -/
theorem «UC1_8.2.1» :
    holds (cond% << UC1_8_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [653] << authentication_pass@now >>
S [654] ->
Q [656] << (LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated >>
``` -/
theorem «UC1_8.3.1» :
    holds (cond% << UC1_8_3_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [662] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [667] ->
Q [668] << authentication_fail@now >>
``` -/
theorem «EC16.1.1» :
    holds (cond% << EC16_1_1 : display_message,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_8_authenticate_Rx~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [668] << authentication_fail@now >>
S [669] ->
Q [670] << (Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.2.1» :
    holds (cond% << EC16_2_1 : display_message,authentication_fail,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [670] << (I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated)
           and display_message@now
           and Occurs(display_message,now) >>
S [671] ->
Q [672] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.3.1» :
    holds (cond% << EC16_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [672] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [673] ->
Q [675] << (LoggedEvent::Prescription_Not_Authenticated) =
               LoggedEvent::Prescription_Not_Authenticated >>
``` -/
theorem «EC16.4.1» :
    holds (cond% << EC16_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [681] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [686] ->
Q [687] << stop_button_pressed@now >>
``` -/
theorem «EC16a_stop_button_pressed.1.1» :
    holds (cond% << EC16a_stop_button_pressed_1_1 : display_message,stop_button_pressed,authenticate_prescription,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC16_Rx_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [687] << stop_button_pressed@now >>
S [688] ->
Q [690] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC16a_stop_button_pressed.2.1» :
    holds (cond% << EC16a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [696] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [701] ->
Q [703] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC16a_timeout.1.1» :
    holds (cond% << EC16a_timeout_1_1 : display_message,stop_button_pressed,authenticate_prescription,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC16_Rx_authentication_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [709] << (drug_not_in_library@now and (exists v~Item that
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
S [714] ->
Q [715] << drug_not_in_library@now >>
``` -/
theorem «UC1_9a.1.1» :
    holds (cond% << UC1_9a_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [715] << drug_not_in_library@now >>
S [716] ->
Q [717] << (Message::drug_not_in_library) = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.2.1» :
    holds (cond% << UC1_9a_2_1 : display_message,check_prescription,drug_not_in_library,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [717] << (I[[display_message::itm::value,now]] = Message::drug_not_in_library)
           and display_message@now
           and Occurs(display_message,now) >>
S [718] ->
Q [719] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
``` -/
theorem «UC1_9a.3.1» :
    holds (cond% << UC1_9a_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [719] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [720] ->
Q [722] << (LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library >>
``` -/
theorem «UC1_9a.4.1» :
    holds (cond% << UC1_9a_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [728] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [733] ->
Q [734] << stop_button_pressed@now >>
``` -/
theorem «UC1_9b_stop_button_pressed.1.1» :
    holds (cond% << UC1_9b_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_not_in_library~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [734] << stop_button_pressed@now >>
S [735] ->
Q [737] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «UC1_9b_stop_button_pressed.2.1» :
    holds (cond% << UC1_9b_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [743] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [748] ->
Q [750] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «UC1_9b_timeout.1.1» :
    holds (cond% << UC1_9b_timeout_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_not_in_library~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [756] << (hard_limit_violated@now and (exists v~Item that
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
S [761] ->
Q [762] << hard_limit_violated@now >>
``` -/
theorem «EC3.1.1» :
    holds (cond% << EC3_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [762] << hard_limit_violated@now >>
S [763] ->
Q [764] << (Message::hard_limit_violated) = Message::hard_limit_violated >>
``` -/
theorem «EC3.2.1» :
    holds (cond% << EC3_2_1 : display_message,check_prescription,hard_limit_violated,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [764] << (I[[display_message::itm::value,now]] = Message::hard_limit_violated)
           and display_message@now
           and Occurs(display_message,now) >>
S [765] ->
Q [766] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
``` -/
theorem «EC3.3.1» :
    holds (cond% << EC3_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [766] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [767] ->
Q [769] << (LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated >>
``` -/
theorem «EC3.4.1» :
    holds (cond% << EC3_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [775] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [780] ->
Q [781] << stop_button_pressed@now >>
``` -/
theorem «EC3a_stop_button_pressed.1.1» :
    holds (cond% << EC3a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,hard_limit_violated,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC3_hard_limit_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [781] << stop_button_pressed@now >>
S [782] ->
Q [784] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC3a_stop_button_pressed.2.1» :
    holds (cond% << EC3a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [790] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [795] ->
Q [797] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC3a_timeout.1.1» :
    holds (cond% << EC3a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,hard_limit_violated,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC3_hard_limit_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [803] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [808] ->
Q [809] << reject_soft_limit_exception@now >>
``` -/
theorem «EC2.1.1» :
    holds (cond% << EC2_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [809] << reject_soft_limit_exception@now >>
S [810] ->
Q [811] << (Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.2.1» :
    holds (cond% << EC2_2_1 : display_message,check_prescription,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [811] << (I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected)
           and display_message@now
           and Occurs(display_message,now) >>
S [812] ->
Q [813] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
``` -/
theorem «EC2.3.1» :
    holds (cond% << EC2_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [813] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [814] ->
Q [816] << (LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected >>
``` -/
theorem «EC2.4.1» :
    holds (cond% << EC2_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [822] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [827] ->
Q [828] << stop_button_pressed@now >>
``` -/
theorem «EC2a_stop_button_pressed.1.1» :
    holds (cond% << EC2a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC2_soft_limit_rejected~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [828] << stop_button_pressed@now >>
S [829] ->
Q [831] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC2a_stop_button_pressed.2.1» :
    holds (cond% << EC2a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [837] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [842] ->
Q [844] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC2a_timeout.1.1» :
    holds (cond% << EC2a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC2_soft_limit_rejected~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [850] << (prescription_okay@now and (exists v~Item that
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
S [855] ->
Q [856] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.1.1» :
    holds (cond% << UC1_9c_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [856] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [858] ->
Q [859] << (Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.2.1» :
    holds (cond% << UC1_9c_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [859] << (I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [862] ->
Q [863] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.3.1» :
    holds (cond% << UC1_9c_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [863] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [866] ->
Q [72] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.1» :
    holds (cond% << UC1_9c_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [863] << (I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_infusion@now
           and Occurs(begin_infusion,now) >>
S [866] ->
Q [867] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.4.2» :
    holds (cond% << UC1_9c_4_2 : display_message,check_prescription,prescription_okay,begin_priming,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [867] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [870] ->
Q [872] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.5.1» :
    holds (cond% << UC1_9c_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [872] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [874] ->
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_9c.6.1» :
    holds (cond% << UC1_9c_6_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [884] ->
Q [885] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.1.1» :
    holds (cond% << UC1_10_1_1 : display_message,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir,UC1_10_display_insert_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [885] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [887] ->
Q [888] << (Message::Attach_Tube) = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.2.1» :
    holds (cond% << UC1_10_2_1 : display_message,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [888] << (I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [890] ->
Q [891] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.3.1» :
    holds (cond% << UC1_10_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [891] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [893] ->
Q [894] << true = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.4.1» :
    holds (cond% << UC1_10_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [897] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [899] ->
Q [901] << (LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.6.1» :
    holds (cond% << UC1_10_6_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [901] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [903] ->
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_10.7.1» :
    holds (cond% << UC1_10_7_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [913] ->
Q [914] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.1.1» :
    holds (cond% << UC1_11_1_1 : display_message,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir,UC1_11_display_attach_tube~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [914] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [916] ->
Q [917] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.2.1» :
    holds (cond% << UC1_11_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [917] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [919] ->
Q [921] << (LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.3.1» :
    holds (cond% << UC1_11_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [921] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [923] ->
Q [246] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_11.4.1» :
    holds (cond% << UC1_11_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [933] ->
Q [934] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.1.1» :
    holds (cond% << UC1_12_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_display_prime_pump~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [934] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [936] ->
Q [937] << (Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.2.1» :
    holds (cond% << UC1_12_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [937] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [939] ->
Q [940] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.3.1» :
    holds (cond% << UC1_12_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [940] << (I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and begin_priming@now
           and Occurs(begin_priming,now) >>
S [942] ->
Q [943] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.4.1» :
    holds (cond% << UC1_12_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [943] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [945] ->
Q [947] << (LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.5.1» :
    holds (cond% << UC1_12_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [947] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [949] ->
Q [248] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_12.6.1» :
    holds (cond% << UC1_12_6_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [248] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [959] ->
Q [960] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.1.1» :
    holds (cond% << UC1_13_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_prime_start~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [960] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [962] ->
Q [963] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.2.1» :
    holds (cond% << UC1_13_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [963] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [965] ->
Q [966] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.3.1» :
    holds (cond% << UC1_13_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [966] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [968] ->
Q [969] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.4.1» :
    holds (cond% << UC1_13_4_1 : display_message,check_prescription,prescription_okay,begin_priming,end_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [969] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [971] ->
Q [973] << (LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.5.1» :
    holds (cond% << UC1_13_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [973] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true)
           and log_event@now
           and Occurs(log_event,now) >>
S [975] ->
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_13.6.1» :
    holds (cond% << UC1_13_6_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [248] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [985] ->
Q [986] << (Message::Priming_Failure) = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
``` -/
theorem «EC6.1.1» :
    holds (cond% << EC6_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_prime_start~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
    ((Message::Priming_Failure) = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in EC6.2

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.2
By: SendEventPort
P [986] << (I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
           and display_message@now
           and Occurs(display_message,now) >>
S [988] ->
Q [989] << I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
``` -/
theorem «EC6.2.1» :
    holds (cond% << EC6_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and display_message@now and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and end_priming@now and Occurs(end_priming,now)>> -> <<Q>> for output on event port end_priming (SendEventPort) in EC6.3

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.3
By: SendEventPort
P [989] << (I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
           and end_priming@now
           and Occurs(end_priming,now) >>
S [991] ->
Q [992] << I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
``` -/
theorem «EC6.3.1» :
    holds (cond% << EC6_3_1 : display_message,check_prescription,prescription_okay,begin_priming,end_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and end_priming@now and Occurs(end_priming,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<M(priming_failure)>> for output on event port priming_failure (SendEventPort) in EC6.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.4
By: SendEventPort
P [992] << I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
S [994] ->
Q [61] << I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
``` -/
theorem «EC6.4.1» :
    holds (cond% << EC6_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
    implies
    (I[[iPCA_Assertions::PRIME_FAIL,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P and priming_failure@now and Occurs(priming_failure,now)>> -> <<Q>> for output on event port priming_failure (SendEventPort) in EC6.4

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.4
By: SendEventPort
P [992] << (I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
           and priming_failure@now
           and Occurs(priming_failure,now) >>
S [994] ->
Q [995] << I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
``` -/
theorem «EC6.4.2» :
    holds (cond% << EC6_4_2 : display_message,check_prescription,prescription_okay,begin_priming,priming_failure,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and priming_failure@now and Occurs(priming_failure,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q[log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)]>> for assignment (Assignment, wp) in EC6.5

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6.5
By: Assignment
P [995] << I[[display_message::itm::value,now]] = Message::Priming_Failure
               and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>
S [997] ->
Q [999] << (LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed >>
``` -/
theorem «EC6.5.1» :
    holds (cond% << EC6_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
    implies
    ((LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed)) >>) := by
  po_tauto

/-- Boss_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in EC6a_stop_button_pressed.1

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC6a_stop_button_pressed.1
By: Accept
P [1005] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({begin_priming},90.0,u))) >>
S [1010] ->
Q [1011] << stop_button_pressed@now >>
``` -/
theorem «EC6a_stop_button_pressed.1.1» :
    holds (cond% << EC6a_stop_button_pressed_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC6_display_priming_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1011] << stop_button_pressed@now >>
S [1012] ->
Q [1014] << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >>
``` -/
theorem «EC6a_stop_button_pressed.2.1» :
    holds (cond% << EC6a_stop_button_pressed_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1020] << TimedOut({begin_priming},90.0,now)
            and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({begin_priming},90.0,u))) >>
S [1025] ->
Q [1027] << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >>
``` -/
theorem «EC6a_timeout.1.1» :
    holds (cond% << EC6a_timeout_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC6_display_priming_fail~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1038] ->
Q [1039] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.1.1» :
    holds (cond% << UC1_15_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_13_display_insert_needle~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1039] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1041] ->
Q [72] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.1» :
    holds (cond% << UC1_15_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1039] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1041] ->
Q [1042] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.2.2» :
    holds (cond% << UC1_15_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1042] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1044] ->
Q [1046] << (LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.3.1» :
    holds (cond% << UC1_15_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1046] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1048] ->
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_15.4.1» :
    holds (cond% << UC1_15_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1053] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1058] ->
Q [1060] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.1.1» :
    holds (cond% << EC24_wristband_pause_1_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_5_display_scan_wristband~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1060] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1062] ->
Q [1063] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.2.1» :
    holds (cond% << EC24_wristband_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1063] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1065] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_wristband_pause.3.1» :
    holds (cond% << EC24_wristband_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1070] << (authentication_pass@now and (exists v~Item that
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
S [1075] ->
Q [1076] << authentication_pass@now >>
``` -/
theorem «EC24_wristband_resume.1.1» :
    holds (cond% << EC24_wristband_resume_1_1 : display_message,scan_done,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_wristband~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1076] << authentication_pass@now >>
S [1077] ->
Q [1078] << (Message::Scan_Wristband) = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.2.1» :
    holds (cond% << EC24_wristband_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1078] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and display_message@now
            and Occurs(display_message,now) >>
S [1079] ->
Q [1080] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.3.1» :
    holds (cond% << EC24_wristband_resume_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1080] << (I[[display_message::itm::value,now]] = Message::Scan_Wristband)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1081] ->
Q [1082] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
``` -/
theorem «EC24_wristband_resume.4.1» :
    holds (cond% << EC24_wristband_resume_4_1 : display_message,do_scan,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1082] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1083] ->
Q [1085] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_wristband_resume.5.1» :
    holds (cond% << EC24_wristband_resume_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1111] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1116] ->
Q [1118] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.1.1» :
    holds (cond% << EC24_label_pause_1_1 : display_message,scan_done,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_7_display_scan_Rx~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1118] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1120] ->
Q [1121] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.2.1» :
    holds (cond% << EC24_label_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1121] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1123] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_label_pause.3.1» :
    holds (cond% << EC24_label_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1128] << (authentication_pass@now and (exists v~Item that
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
S [1133] ->
Q [1134] << authentication_pass@now >>
``` -/
theorem «EC24_label_resume.1.1» :
    holds (cond% << EC24_label_resume_1_1 : display_message,scan_done,authentication_fail,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_label~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1134] << authentication_pass@now >>
S [1135] ->
Q [1136] << (Message::Scan_Rx) = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.2.1» :
    holds (cond% << EC24_label_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1136] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and display_message@now
            and Occurs(display_message,now) >>
S [1137] ->
Q [1138] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.3.1» :
    holds (cond% << EC24_label_resume_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1138] << (I[[display_message::itm::value,now]] = Message::Scan_Rx)
            and do_scan@now
            and Occurs(do_scan,now) >>
S [1139] ->
Q [1140] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
``` -/
theorem «EC24_label_resume.4.1» :
    holds (cond% << EC24_label_resume_4_1 : display_message,do_scan,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1140] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1141] ->
Q [1143] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_label_resume.5.1» :
    holds (cond% << EC24_label_resume_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1169] << TimedOut({check_prescription},180.0,now)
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
S [1174] ->
Q [1176] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.1.1» :
    holds (cond% << EC24_check_pause_1_1 : display_message,check_prescription,drug_not_in_library,hard_limit_violated,reject_soft_limit_exception,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_9_drug_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1176] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1178] ->
Q [1179] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.2.1» :
    holds (cond% << EC24_check_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1179] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1181] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_check_pause.3.1» :
    holds (cond% << EC24_check_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1186] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1191] ->
Q [1192] << authentication_pass@now >>
``` -/
theorem «EC24_check_resume.1.1» :
    holds (cond% << EC24_check_resume_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1192] << authentication_pass@now
            and check_prescription@now
            and Occurs(check_prescription,now) >>
S [1193] ->
Q [1194] << authentication_pass@now >>
``` -/
theorem «EC24_check_resume.2.1» :
    holds (cond% << EC24_check_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1194] << authentication_pass@now >>
S [1195] ->
Q [1197] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >>
``` -/
theorem «EC24_check_resume.3.1» :
    holds (cond% << EC24_check_resume_3_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1208] ->
Q [1210] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.1.1» :
    holds (cond% << EC24_vial_pause_1_1 : display_message,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir,UC1_10_display_insert_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1210] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1213] ->
Q [1214] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.2.1» :
    holds (cond% << EC24_vial_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1214] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1216] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_vial_pause.3.1» :
    holds (cond% << EC24_vial_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1214] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1216] ->
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_pause.3.2» :
    holds (cond% << EC24_vial_pause_3_2 : display_message,check_prescription,prescription_okay,begin_priming,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [256] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1226] ->
Q [1227] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.1.1» :
    holds (cond% << EC24_vial_resume_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir,EC24_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1227] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1229] ->
Q [1230] << (Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.2.1» :
    holds (cond% << EC24_vial_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1230] << (I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1233] ->
Q [1234] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.3.1» :
    holds (cond% << EC24_vial_resume_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1234] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1237] ->
Q [1239] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.4.1» :
    holds (cond% << EC24_vial_resume_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1239] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1241] ->
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_resume.5.1» :
    holds (cond% << EC24_vial_resume_5_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [256] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1251] ->
Q [1252] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_door.1.1» :
    holds (cond% << EC24_vial_door_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir,EC24_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1252] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1254] ->
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_door.2» :
    holds (cond% << EC24_vial_door_2 : display_message,check_prescription,prescription_okay,door_closed,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1263] ->
Q [1265] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.1.1» :
    holds (cond% << EC24_prime_pause_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_12_display_prime_pump~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1265] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1268] ->
Q [1269] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.2.1» :
    holds (cond% << EC24_prime_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1269] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1271] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_prime_pause.3.1» :
    holds (cond% << EC24_prime_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1269] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1271] ->
Q [258] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_pause.3.2» :
    holds (cond% << EC24_prime_pause_3_2 : display_message,check_prescription,prescription_okay,begin_priming,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [258] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1281] ->
Q [1282] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.1.1» :
    holds (cond% << EC24_prime_resume_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_prime~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1282] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1284] ->
Q [1285] << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.2.1» :
    holds (cond% << EC24_prime_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1285] << (I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1287] ->
Q [1288] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.3.1» :
    holds (cond% << EC24_prime_resume_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1288] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1290] ->
Q [1292] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.4.1» :
    holds (cond% << EC24_prime_resume_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1292] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1294] ->
Q [246] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_resume.5.1» :
    holds (cond% << EC24_prime_resume_5_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [258] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1304] ->
Q [1305] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_start.1.1» :
    holds (cond% << EC24_prime_start_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_prime~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1305] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1307] ->
Q [258] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_start.2» :
    holds (cond% << EC24_prime_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1316] ->
Q [1318] << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.1.1» :
    holds (cond% << EC24_needle_pause_1_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_13_display_insert_needle~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1318] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1321] ->
Q [1322] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.2.1» :
    holds (cond% << EC24_needle_pause_2_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1322] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1324] ->
Q [95] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem «EC24_needle_pause.3.1» :
    holds (cond% << EC24_needle_pause_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1322] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and long_pause@now
            and Occurs(long_pause,now) >>
S [1324] ->
Q [260] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_pause.3.2» :
    holds (cond% << EC24_needle_pause_3_2 : display_message,check_prescription,prescription_okay,begin_priming,long_pause,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [260] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1334] ->
Q [1335] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.1.1» :
    holds (cond% << EC24_needle_resume_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_needle~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1335] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1337] ->
Q [1338] << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.2.1» :
    holds (cond% << EC24_needle_resume_2_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1338] << (I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and display_message@now
            and Occurs(display_message,now) >>
S [1340] ->
Q [1341] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.3.1» :
    holds (cond% << EC24_needle_resume_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1341] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1343] ->
Q [1345] << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.4.1» :
    holds (cond% << EC24_needle_resume_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1345] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1347] ->
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_resume.5.1» :
    holds (cond% << EC24_needle_resume_5_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [260] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1357] ->
Q [1358] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_start.1.1» :
    holds (cond% << EC24_needle_start_1_1 : display_message,start_button_pressed,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_needle~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1358] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1360] ->
Q [260] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_start.2» :
    holds (cond% << EC24_needle_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1364] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1369] ->
Q [1370] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.1.1» :
    holds (cond% << EC24_check_okay_1_1 : display_message,authentication_pass,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,EC24_check~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1370] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1372] ->
Q [72] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.2.1» :
    holds (cond% << EC24_check_okay_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1370] << (prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1372] ->
Q [1373] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.2.2» :
    holds (cond% << EC24_check_okay_2_2 : display_message,check_prescription,prescription_okay,begin_priming,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1373] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1375] ->
Q [1377] << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.3.1» :
    holds (cond% << EC24_check_okay_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1377] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1379] ->
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_check_okay.4.1» :
    holds (cond% << EC24_check_okay_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1389] ->
Q [1390] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.1.1» :
    holds (cond% << UC1_16_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1390] << (stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1392] ->
Q [1393] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.2.1» :
    holds (cond% << UC1_16_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1393] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1395] ->
Q [1397] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.3.1» :
    holds (cond% << UC1_16_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1397] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1399] ->
Q [264] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC1_16.4.1» :
    holds (cond% << UC1_16_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [264] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1409] ->
Q [1410] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.1.1» :
    holds (cond% << UC7_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1410] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1412] ->
Q [72] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.1» :
    holds (cond% << UC7_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1410] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1412] ->
Q [1413] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.2.2» :
    holds (cond% << UC7_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1413] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1415] ->
Q [1417] << (LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.3.1» :
    holds (cond% << UC7_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1417] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1419] ->
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC7.4.1» :
    holds (cond% << UC7_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1429] ->
Q [1430] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.1.1» :
    holds (cond% << UC5_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1430] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1432] ->
Q [72] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.1» :
    holds (cond% << UC5_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1430] << (start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and begin_infusion@now
            and Occurs(begin_infusion,now) >>
S [1432] ->
Q [1433] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.2.2» :
    holds (cond% << UC5_2_2 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,begin_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1433] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1435] ->
Q [1437] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.3.1» :
    holds (cond% << UC5_3_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1437] << (I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true)
            and log_event@now
            and Occurs(log_event,now) >>
S [1439] ->
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «UC5.4.1» :
    holds (cond% << UC5_4_1 : display_message,check_prescription,prescription_okay,begin_priming,log_event,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1449] ->
Q [1450] << low_reservoir@now >>
``` -/
theorem «EC20.1.1» :
    holds (cond% << EC20_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1450] << low_reservoir@now >>
S [1451] ->
Q [1453] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
``` -/
theorem «EC20.2.1» :
    holds (cond% << EC20_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1464] ->
Q [1465] << empty_reservoir@now >>
``` -/
theorem «EC21.1.1» :
    holds (cond% << EC21_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1465] << empty_reservoir@now >>
S [1466] ->
Q [1468] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC21.2.1» :
    holds (cond% << EC21_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1479] ->
Q [1480] << at_max_drug_per_hour@now >>
``` -/
theorem «EC13.1.1» :
    holds (cond% << EC13_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1480] << at_max_drug_per_hour@now >>
S [1481] ->
Q [1483] << (LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached >>
``` -/
theorem «EC13.2.1» :
    holds (cond% << EC13_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1489] << (stop_button_pressed@now and (exists v~Item that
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
S [1494] ->
Q [1495] << stop_button_pressed@now >>
``` -/
theorem «EC13_stop.1.1» :
    holds (cond% << EC13_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1495] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1496] ->
Q [1497] << stop_button_pressed@now >>
``` -/
theorem «EC13_stop.2.1» :
    holds (cond% << EC13_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1497] << stop_button_pressed@now >>
S [1498] ->
Q [1500] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «EC13_stop.3.1» :
    holds (cond% << EC13_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1506] << (start_button_pressed@now and (exists v~Item that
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
S [1511] ->
Q [1512] << start_button_pressed@now >>
``` -/
theorem «EC13_start.1.1» :
    holds (cond% << EC13_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1512] << start_button_pressed@now >>
S [1513] ->
Q [1515] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «EC13_start.2.1» :
    holds (cond% << EC13_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1521] << (low_reservoir@now and (exists v~Item that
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
S [1526] ->
Q [1527] << low_reservoir@now >>
``` -/
theorem «EC13_low.1.1» :
    holds (cond% << EC13_low_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1527] << low_reservoir@now >>
S [1528] ->
Q [1530] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
``` -/
theorem «EC13_low.2.1» :
    holds (cond% << EC13_low_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1536] << (empty_reservoir@now and (exists v~Item that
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
S [1541] ->
Q [1542] << empty_reservoir@now >>
``` -/
theorem «EC13_empty.1.1» :
    holds (cond% << EC13_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1542] << empty_reservoir@now >>
S [1543] ->
Q [1545] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC13_empty.2.1» :
    holds (cond% << EC13_empty_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [264] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1556] ->
Q [1557] << at_max_drug_per_hour@now >>
``` -/
theorem «EC13_after_stop.1.1» :
    holds (cond% << EC13_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1557] << at_max_drug_per_hour@now >>
S [1558] ->
Q [1560] << (LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached >>
``` -/
theorem «EC13_after_stop.2.1» :
    holds (cond% << EC13_after_stop_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1566] << (stop_pumping_completely@now and (exists v~Item that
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
S [1571] ->
Q [1572] << stop_pumping_completely@now >>
``` -/
theorem «EC13_halt.1.1» :
    holds (cond% << EC13_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC13_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1572] << stop_pumping_completely@now >>
S [1573] ->
Q [1575] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «EC13_halt.2.1» :
    holds (cond% << EC13_halt_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1581] << (stop_button_pressed@now and (exists v~Item that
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
S [1586] ->
Q [1587] << stop_button_pressed@now >>
``` -/
theorem «EC20_stop.1.1» :
    holds (cond% << EC20_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1587] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1588] ->
Q [1589] << stop_button_pressed@now >>
``` -/
theorem «EC20_stop.2.1» :
    holds (cond% << EC20_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1589] << stop_button_pressed@now >>
S [1590] ->
Q [1592] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «EC20_stop.3.1» :
    holds (cond% << EC20_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1598] << (start_button_pressed@now and (exists v~Item that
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
S [1603] ->
Q [1604] << start_button_pressed@now >>
``` -/
theorem «EC20_start.1.1» :
    holds (cond% << EC20_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1604] << start_button_pressed@now >>
S [1605] ->
Q [1607] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «EC20_start.2.1» :
    holds (cond% << EC20_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1613] << (empty_reservoir@now and (exists v~Item that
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
S [1618] ->
Q [1619] << empty_reservoir@now >>
``` -/
theorem «EC20_empty.1.1» :
    holds (cond% << EC20_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1619] << empty_reservoir@now >>
S [1620] ->
Q [1622] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «EC20_empty.2.1» :
    holds (cond% << EC20_empty_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1628] << (stop_pumping_completely@now and (exists v~Item that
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
S [1633] ->
Q [1634] << stop_pumping_completely@now >>
``` -/
theorem «EC20_halt.1.1» :
    holds (cond% << EC20_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,EC20_KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1634] << stop_pumping_completely@now >>
S [1635] ->
Q [1637] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «EC20_halt.2.1» :
    holds (cond% << EC20_halt_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1648] ->
Q [1649] << pump_at_KVO_rate@now >>
``` -/
theorem «KVO.1.1» :
    holds (cond% << KVO_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1649] << pump_at_KVO_rate@now >>
S [1650] ->
Q [1652] << (LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO >>
``` -/
theorem «KVO.2.1» :
    holds (cond% << KVO_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,pump_at_KVO_rate~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1658] << (stop_button_pressed@now and (exists v~Item that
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
S [1663] ->
Q [1664] << stop_button_pressed@now >>
``` -/
theorem «KVO_stop.1.1» :
    holds (cond% << KVO_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1664] << stop_button_pressed@now
            and halt_infusion@now
            and Occurs(halt_infusion,now) >>
S [1665] ->
Q [1666] << stop_button_pressed@now >>
``` -/
theorem «KVO_stop.2.1» :
    holds (cond% << KVO_stop_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,halt_infusion,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1666] << stop_button_pressed@now >>
S [1667] ->
Q [1669] << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >>
``` -/
theorem «KVO_stop.3.1» :
    holds (cond% << KVO_stop_3_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1675] << (start_button_pressed@now and (exists v~Item that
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
S [1680] ->
Q [1681] << start_button_pressed@now >>
``` -/
theorem «KVO_start.1.1» :
    holds (cond% << KVO_start_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1681] << start_button_pressed@now >>
S [1682] ->
Q [1684] << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >>
``` -/
theorem «KVO_start.2.1» :
    holds (cond% << KVO_start_2_1 : display_message,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1690] << (low_reservoir@now and (exists v~Item that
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
S [1695] ->
Q [1696] << low_reservoir@now >>
``` -/
theorem «KVO_low.1.1» :
    holds (cond% << KVO_low_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1696] << low_reservoir@now >>
S [1697] ->
Q [1699] << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >>
``` -/
theorem «KVO_low.2.1» :
    holds (cond% << KVO_low_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1705] << (empty_reservoir@now and (exists v~Item that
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
S [1710] ->
Q [1711] << empty_reservoir@now >>
``` -/
theorem «KVO_empty.1.1» :
    holds (cond% << KVO_empty_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1711] << empty_reservoir@now >>
S [1712] ->
Q [1714] << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >>
``` -/
theorem «KVO_empty.2.1» :
    holds (cond% << KVO_empty_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1720] << (stop_pumping_completely@now and (exists v~Item that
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
S [1725] ->
Q [1726] << stop_pumping_completely@now >>
``` -/
theorem «KVO_halt.1.1» :
    holds (cond% << KVO_halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely,KVO_until_stop~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1726] << stop_pumping_completely@now >>
S [1727] ->
Q [1729] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «KVO_halt.2.1» :
    holds (cond% << KVO_halt_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [264] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1740] ->
Q [1741] << pump_at_KVO_rate@now >>
``` -/
theorem «KVO_after_stop.1.1» :
    holds (cond% << KVO_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1741] << pump_at_KVO_rate@now >>
S [1742] ->
Q [1744] << (LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO >>
``` -/
theorem «KVO_after_stop.2.1» :
    holds (cond% << KVO_after_stop_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,pump_at_KVO_rate~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [262] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1755] ->
Q [1756] << stop_pumping_completely@now >>
``` -/
theorem «Halt.1.1» :
    holds (cond% << Halt_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_15_continue_basal~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1756] << stop_pumping_completely@now >>
S [1757] ->
Q [1759] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «Halt.2.1» :
    holds (cond% << Halt_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [264] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1770] ->
Q [1771] << stop_pumping_completely@now >>
``` -/
theorem «Halt_after_stop.1.1» :
    holds (cond% << Halt_after_stop_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1771] << stop_pumping_completely@now >>
S [1772] ->
Q [1774] << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >>
``` -/
theorem «Halt_after_stop.2.1» :
    holds (cond% << Halt_after_stop_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,stop_pumping_completely~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [264] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1785] ->
Q [1786] << stop_button_pressed@now >>
``` -/
theorem «UC1_17a.1.1» :
    holds (cond% << UC1_17a_1_1 : display_message,stop_button_pressed,start_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,at_max_drug_per_hour,pump_at_KVO_rate,stop_pumping_completely,UC1_16_stop_button_pressed~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1786] << stop_button_pressed@now >>
S [1787] ->
Q [1789] << (LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended >>
``` -/
theorem «UC1_17a.2.1» :
    holds (cond% << UC1_17a_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1795] << true >>
S [1799] ->
Q [1800] << (Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.1.1» :
    holds (cond% << UC1_17_1_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1800] << (I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1801] ->
Q [1802] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
``` -/
theorem «UC1_17.2.1» :
    holds (cond% << UC1_17_2_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1802] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1803] ->
Q [1804] << (PcaSound::Silence) = PcaSound::Silence >>
``` -/
theorem «UC1_17.3.1» :
    holds (cond% << UC1_17_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1810] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1815] ->
Q [1816] << stop_button_pressed@now >>
``` -/
theorem «UC1_18.1.1» :
    holds (cond% << UC1_18_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_17_remove_needle~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1816] << stop_button_pressed@now >>
S [1817] ->
Q [1819] << (Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.2.1» :
    holds (cond% << UC1_18_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1819] << (I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush)
            and display_message@now
            and Occurs(display_message,now) >>
S [1820] ->
Q [1821] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
``` -/
theorem «UC1_18.3.1» :
    holds (cond% << UC1_18_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1821] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1822] ->
Q [1823] << false = false >>
``` -/
theorem «UC1_18.4.1» :
    holds (cond% << UC1_18_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1825] << I[[vial_loaded::itm::value,now]] = false >>
S [1826] ->
Q [1828] << (LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed >>
``` -/
theorem «UC1_18.6.1» :
    holds (cond% << UC1_18_6_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1834] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1839] ->
Q [1840] << flush_button_pressed@now >>
``` -/
theorem «UC8_4.1.1» :
    holds (cond% << UC8_4_1_1 : display_message,flush_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC8_2_display_replace_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1840] << flush_button_pressed@now >>
S [1841] ->
Q [1843] << (Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.2.1» :
    holds (cond% << UC8_4_2_1 : display_message,flush_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1843] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and display_message@now
            and Occurs(display_message,now) >>
S [1844] ->
Q [1845] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.3.1» :
    holds (cond% << UC8_4_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1845] << (I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End)
            and begin_flushing@now
            and Occurs(begin_flushing,now) >>
S [1846] ->
Q [1847] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
``` -/
theorem «UC8_4.4.1» :
    holds (cond% << UC8_4_4_1 : display_message,check_prescription,prescription_okay,begin_priming,begin_flushing,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1847] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1848] ->
Q [1850] << (LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started >>
``` -/
theorem «UC8_4.5.1» :
    holds (cond% << UC8_4_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1856] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1861] ->
Q [1862] << stop_button_pressed@now >>
``` -/
theorem «UC8_5.1.1» :
    holds (cond% << UC8_5_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC8_5_flushing~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1862] << stop_button_pressed@now >>
S [1863] ->
Q [1865] << (Message::Remove_Flushing_Liquid_Then_Press_Stop) =
                Message::Remove_Flushing_Liquid_Then_Press_Stop >>
``` -/
theorem «UC8_5.2.1» :
    holds (cond% << UC8_5_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1865] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and display_message@now
            and Occurs(display_message,now) >>
S [1866] ->
Q [1867] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.3.1» :
    holds (cond% << UC8_5_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1867] << (I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop)
            and end_flushing@now
            and Occurs(end_flushing,now) >>
S [1868] ->
Q [1869] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
``` -/
theorem «UC8_5.4.1» :
    holds (cond% << UC8_5_4_1 : display_message,check_prescription,prescription_okay,begin_priming,end_flushing,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1869] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1870] ->
Q [1872] << (LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped >>
``` -/
theorem «UC8_5.5.1» :
    holds (cond% << UC8_5_5_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1878] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1883] ->
Q [1884] << stop_button_pressed@now >>
``` -/
theorem «UC1_19.1.1» :
    holds (cond% << UC1_19_1_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir,UC1_18_display_remove_vial~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1884] << stop_button_pressed@now >>
S [1885] ->
Q [1886] << (Message::turn_off) = Message::turn_off >>
``` -/
theorem «UC1_19.2.1» :
    holds (cond% << UC1_19_2_1 : display_message,stop_button_pressed,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1886] << (I[[display_message::itm::value,now]] = Message::turn_off)
            and display_message@now
            and Occurs(display_message,now) >>
S [1887] ->
Q [1888] << I[[display_message::itm::value,now]] = Message::turn_off >>
``` -/
theorem «UC1_19.3.1» :
    holds (cond% << UC1_19_3_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1888] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1889] ->
Q [1891] << (LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed >>
``` -/
theorem «UC1_19.4.1» :
    holds (cond% << UC1_19_4_1 : display_message,check_prescription,prescription_okay,begin_priming,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1897] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1902] ->
Q [1903] << turn_off@now >>
``` -/
theorem «UC1_19a.1.1» :
    holds (cond% << UC1_19a_1_1 : display_message,check_prescription,prescription_okay,begin_priming,turn_off,low_reservoir,empty_reservoir,UC1_19_display_turn_off_pump~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
P [1903] << turn_off@now >>
S [1904] ->
Q [1906] << (LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off >>
``` -/
theorem «UC1_19a.2.1» :
    holds (cond% << UC1_19a_2_1 : display_message,check_prescription,prescription_okay,begin_priming,turn_off,low_reservoir,empty_reservoir~Occurrence :
    ((TimedOut({begin_priming},6.0,now) implies I[[iPCA_Assertions::PRIME_FAIL,now]] = true)
      and (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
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
