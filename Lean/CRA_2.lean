import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# CRA_2:  CRA_1.po with atomic actions reduced

Generated from `CRA_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace CRA_2.Clinician_Reauthenticator.i

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q>> for input on port long_pause (Accept) in pause.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::pause.1
By: Accept
P [3121] << (long_pause@now and (exists v~Item that
                                   v in I[[long_pause::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (long_pause@u and (exists v~Item that
                                            v in I[[long_pause::incomingBuffer::elements,u]]))) >>
S [3126] ->
Q [3127] << long_pause@now >>
``` -/
theorem «pause.1.1» : holds (cond% << pause_1_1 : long_pause,ready~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((long_pause@now and (exists v~Item that v in I[[long_pause::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(ready) ., now are not (long_pause@u
      and (exists v~Item that v in I[[long_pause::incomingBuffer::elements,u]]))))
    implies
    (long_pause@now)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout]>> for assignment (Assignment, wp) in pause.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::pause.2
By: Assignment
P [3127] << long_pause@now >>
S [3128] ->
Q [3129] << (Message::Inactivity_Timeout) = Message::Inactivity_Timeout >>
``` -/
theorem «pause.2.1» : holds (cond% << pause_2_1 : long_pause~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((long_pause@now)
    implies
    ((Message::Inactivity_Timeout) = Message::Inactivity_Timeout)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge]>> for assignment (Assignment, wp) in ask.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::ask.1
By: Assignment
P [3136] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [3141] ->
Q [3142] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «ask.1.1» : holds (cond% << ask_1_1 : long_pause,timed_out~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((TimedOut({long_pause},3.0,now) and (forall u~Instant in birth(timed_out) ., now are not
      TimedOut({long_pause},3.0,u)))
    implies
    ((Message::Scan_Badge) = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in ask.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::ask.2
By: SendEventPort
P [3142] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
            and display_message@now
            and Occurs(display_message,now) >>
S [3144] ->
Q [3145] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «ask.2.1» : holds (cond% << ask_2_1 : long_pause,display_message~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q>> for input on port scan_done (Accept) in scanned.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::scanned.1
By: Accept
P [3152] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3157] ->
Q [3158] << scan_done@now >>
``` -/
theorem «scanned.1.1» : holds (cond% << scanned_1_1 : long_pause,do_scan,scan_done,scanning~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((scan_done@now and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(scanning) ., now are not ((scan_done@u
      and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]])) or TimedOut({do_scan},60.0,u))))
    implies
    (scan_done@now)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner]>> for assignment (Assignment, wp) in check_scanner.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::check_scanner.1
By: Assignment
P [3164] << TimedOut({do_scan},60.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3169] ->
Q [3170] << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «check_scanner.1.1» : holds (cond% << check_scanner_1_1 : long_pause,do_scan,scan_done,scanning~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((TimedOut({do_scan},60.0,now) and (forall u~Instant in birth(scanning) ., now are not
      ((scan_done@u and (exists v~Item that v in I[[scan_done::incomingBuffer::elements,u]]))
      or TimedOut({do_scan},60.0,u))))
    implies
    ((Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in check_scanner.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::check_scanner.2
By: SendEventPort
P [3170] << (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)
            and display_message@now
            and Occurs(display_message,now) >>
S [3172] ->
Q [3173] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
``` -/
theorem «check_scanner.2.1» : holds (cond% << check_scanner_2_1 : long_pause,display_message~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q>> for input on port authentication_fail (Accept) in fail.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::fail.1
By: Accept
P [3190] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3195] ->
Q [3196] << authentication_fail@now >>
``` -/
theorem «fail.1.1» :
    holds (cond% << fail_1_1 : long_pause,authenticate_clinician,authentication_pass,authentication_fail,authenticating~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((authentication_fail@now and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(authenticating) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]]))
      or TimedOut({authenticate_clinician},180.0,u))))
    implies
    (authentication_fail@now)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated]>> for assignment (Assignment, wp) in fail.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::fail.2
By: Assignment
P [3196] << authentication_fail@now >>
S [3197] ->
Q [3198] << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >>
``` -/
theorem «fail.2.1» : holds (cond% << fail_2_1 : long_pause,authentication_fail~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((authentication_fail@now)
    implies
    ((Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge]>> for assignment (Assignment, wp) in ask_again.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::ask_again.1
By: Assignment
P [3205] << TimedOut({authentication_fail},3.0,now)
            and (forall u~Instant in birth(refused) ., now are
                   not TimedOut({authentication_fail},3.0,u)) >>
S [3210] ->
Q [3211] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «ask_again.1.1» : holds (cond% << ask_again_1_1 : long_pause,authentication_fail,refused~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((TimedOut({authentication_fail},3.0,now) and (forall u~Instant in birth(refused) ., now are not
      TimedOut({authentication_fail},3.0,u)))
    implies
    ((Message::Scan_Badge) = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in ask_again.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::ask_again.2
By: SendEventPort
P [3211] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
            and display_message@now
            and Occurs(display_message,now) >>
S [3213] ->
Q [3214] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «ask_again.2.1» : holds (cond% << ask_again_2_1 : long_pause,display_message~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P>> -> <<Q[display_message.itm.value := iPCA_Types::Message::Scan_Badge]>> for assignment (Assignment, wp) in no_answer.1

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::no_answer.1
By: Assignment
P [3221] << TimedOut({authenticate_clinician},180.0,now)
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3226] ->
Q [3227] << (Message::Scan_Badge) = Message::Scan_Badge >>
``` -/
theorem «no_answer.1.1» :
    holds (cond% << no_answer_1_1 : long_pause,authenticate_clinician,authentication_pass,authentication_fail,authenticating~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    ((TimedOut({authenticate_clinician},180.0,now) and (forall u~Instant in birth(authenticating) ., now are not
      ((authentication_pass@u and (exists v~Item that v in I[[authentication_pass::incomingBuffer::elements,u]]))
      or (authentication_fail@u and (exists v~Item that v in I[[authentication_fail::incomingBuffer::elements,u]]))
      or TimedOut({authenticate_clinician},180.0,u))))
    implies
    ((Message::Scan_Badge) = Message::Scan_Badge)) >>) := by
  po_tauto

/-- Clinician_Reauthenticator.i: <<P and display_message@now and Occurs(display_message,now)>> -> <<Q>> for output on event port display_message (SendEventPort) in no_answer.2

`P implies Q` at every instant `now`.

```
From: Clinician_Reauthenticator.i::no_answer.2
By: SendEventPort
P [3227] << (I[[display_message::itm::value,now]] = Message::Scan_Badge)
            and display_message@now
            and Occurs(display_message,now) >>
S [3229] ->
Q [3230] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
``` -/
theorem «no_answer.2.1» : holds (cond% << no_answer_2_1 : long_pause,display_message~Occurrence :
    ((long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)))
    implies
    (((I[[display_message::itm::value,now]] = Message::Scan_Badge) and display_message@now
      and Occurs(display_message,now))
    implies
    (I[[display_message::itm::value,now]] = Message::Scan_Badge)) >>) := by
  po_tauto

end CRA_2.Clinician_Reauthenticator.i
