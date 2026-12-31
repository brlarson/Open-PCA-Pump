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
P [3108] << (long_pause@now and (exists v~Item that
                                   v in I[[long_pause::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (long_pause@u and (exists v~Item that
                                            v in I[[long_pause::incomingBuffer::elements,u]]))) >>
S [3113] accept AadlEvent via long_pause
Q [3114] << long_pause@now >>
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
P [3114] << long_pause@now >>
S [3115] assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout
Q [3116] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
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
P [3116] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
S [3118] send display_message.itm via display_message
Q [3097] << true >>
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
P [3123] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [3128] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3129] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3129] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3131] send display_message.itm via display_message
Q [3132] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3132] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3134] send new AadlEvent() via do_scan
Q [3098] << true >>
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
P [3139] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3144] accept AadlEvent via scan_done
Q [3145] << scan_done@now >>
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
P [3145] << scan_done@now >>
S [3146] send new AadlEvent() via authenticate_clinician
Q [3099] << true >>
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
P [3151] << TimedOut({do_scan},60.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3156] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner
Q [3157] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [3157] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [3159] send display_message.itm via display_message
Q [3160] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [3160] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [3162] send new AadlEvent() via do_scan
Q [3098] << true >>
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
P [3167] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3172] accept AadlEvent via authentication_pass
Q [3096] << true >>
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
P [3177] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3182] accept AadlEvent via authentication_fail
Q [3183] << authentication_fail@now >>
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
P [3183] << authentication_fail@now >>
S [3184] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [3185] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [3185] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [3187] send display_message.itm via display_message
Q [3100] << true >>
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
P [3192] << TimedOut({authentication_fail},3.0,now)
            and (forall u~Instant in birth(refused) ., now are
                   not TimedOut({authentication_fail},3.0,u)) >>
S [3197] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3198] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3198] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3200] send display_message.itm via display_message
Q [3201] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3201] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3203] send new AadlEvent() via do_scan
Q [3098] << true >>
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
P [3208] << TimedOut({authenticate_clinician},180.0,now)
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3213] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [3214] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3214] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3216] send display_message.itm via display_message
Q [3217] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [3217] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [3219] send new AadlEvent() via do_scan
Q [3098] << true >>
```

Reduced in `CRA_2` (its obligations derived from `Clinician_Reauthenticator.i::no_answer.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end CRA_1.Clinician_Reauthenticator.i
