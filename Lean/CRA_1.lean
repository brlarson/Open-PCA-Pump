import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# CRA_1:  CRA_0.po with successions reduced

Generated from `CRA_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace CRA_1.Clinician_Reauthenticator.i

/-! ### Clinician_Reauthenticator.i::pause.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::pause
By: reduce succession
P [3141] << (long_pause@now and (exists v~Item that
                                   v in I[[long_pause::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (long_pause@u and (exists v~Item that
                                            v in I[[long_pause::incomingBuffer::elements,u]]))) >>
S [3146] accept AadlEvent via long_pause
Q [3147] << long_pause@now >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::pause.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::pause
By: reduce succession
P [3147] << long_pause@now >>
S [3148] assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout
Q [3149] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::pause.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::pause
By: reduce succession
P [3149] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
S [3151] send display_message.itm via display_message
Q [3130] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for ask

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask
By: reduce succession
P [3156] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [3161] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3162] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for ask

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask
By: reduce succession
P [3162] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3164] send display_message.itm via display_message
Q [3165] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for ask

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask
By: reduce succession
P [3165] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3167] send new AadlEvent() via do_scan
Q [3131] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::scanned.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for scanned

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::scanned
By: reduce succession
P [3172] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3177] accept AadlEvent via scan_done
Q [3178] << scan_done@now >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::scanned.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::scanned.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q>> in sequential composition for scanned

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::scanned
By: reduce succession
P [3178] << scan_done@now >>
S [3179] send new AadlEvent() via authenticate_clinician
Q [3132] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::scanned.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::check_scanner.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for check_scanner

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::check_scanner
By: reduce succession
P [3184] << TimedOut({do_scan},60.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3189] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner
Q [3190] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::check_scanner.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::check_scanner.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for check_scanner

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::check_scanner
By: reduce succession
P [3190] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [3192] send display_message.itm via display_message
Q [3193] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::check_scanner.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::check_scanner.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for check_scanner

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::check_scanner
By: reduce succession
P [3193] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [3195] send new AadlEvent() via do_scan
Q [3131] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::check_scanner.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::pass.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q>> in sequential composition for pass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::pass
By: reduce succession
P [3200] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3205] accept AadlEvent via authentication_pass
Q [3129] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::pass.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::fail.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::fail
By: reduce succession
P [3210] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3215] accept AadlEvent via authentication_fail
Q [3216] << authentication_fail@now >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::fail.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::fail.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::fail
By: reduce succession
P [3216] << authentication_fail@now >>
S [3217] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [3218] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::fail.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::fail.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::fail
By: reduce succession
P [3218] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [3220] send display_message.itm via display_message
Q [3133] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::fail.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask_again.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for ask_again

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask_again
By: reduce succession
P [3225] << TimedOut({authentication_fail},3.0,now)
            and (forall u~Instant in birth(refused) ., now are
                   not TimedOut({authentication_fail},3.0,u)) >>
S [3230] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3231] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask_again.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask_again.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for ask_again

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask_again
By: reduce succession
P [3231] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3233] send display_message.itm via display_message
Q [3234] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask_again.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask_again.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for ask_again

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::ask_again
By: reduce succession
P [3234] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3236] send new AadlEvent() via do_scan
Q [3131] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::ask_again.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::no_answer.1

Clinician_Reauthenticator.i: <<P>> S1 <<Q1>> in sequential composition for no_answer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::no_answer
By: reduce succession
P [3241] << TimedOut({authenticate_clinician},180.0,now)
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3246] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3247] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::no_answer.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::no_answer.2

Clinician_Reauthenticator.i: <<Q1>> S2 <<Q2>> in sequential composition for no_answer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::no_answer
By: reduce succession
P [3247] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3249] send display_message.itm via display_message
Q [3250] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::no_answer.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::no_answer.3

Clinician_Reauthenticator.i: <<Q2>> S3 <<Q>> in sequential composition for no_answer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Reauthenticator.i::no_answer
By: reduce succession
P [3250] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3252] send new AadlEvent() via do_scan
Q [3131] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::no_answer.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end CRA_1.Clinician_Reauthenticator.i
