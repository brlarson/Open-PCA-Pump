import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# CRA_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `CRA_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace CRA_0.Clinician_Reauthenticator.i

/-! ### Clinician_Reauthenticator.i::pause

Clinician_Reauthenticator.i: <<M(ready) and x>> A <<M(timed_out)>> for pause: ready-[x]->timed_out{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3121] << (long_pause@now and (exists v~Item that
                                   v in I[[long_pause::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (long_pause@u and (exists v~Item that
                                            v in I[[long_pause::incomingBuffer::elements,u]]))) >>
S [3125] first start;
         then accept AadlEvent via long_pause {
           @Assert{k=AssertKind::post; f="<< long_pause@now >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Inactivity_Timeout >>";} }
         then send display_message.itm via display_message;
         then done;
Q [3110] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask

Clinician_Reauthenticator.i: <<M(timed_out) and x>> A <<M(scanning)>> for ask: timed_out-[x]->scanning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3136] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [3140] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send new AadlEvent() via do_scan;
         then done;
Q [3111] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::ask`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::scanned

Clinician_Reauthenticator.i: <<M(scanning) and x>> A <<M(authenticating)>> for scanned: scanning-[x]->authenticating{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3152] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3156] first start;
         then accept AadlEvent via scan_done {
           @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
         then send new AadlEvent() via authenticate_clinician;
         then done;
Q [3112] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::scanned`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::check_scanner

Clinician_Reauthenticator.i: <<M(scanning) and x>> A <<M(scanning)>> for check_scanner: scanning-[x]->scanning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3164] << TimedOut({do_scan},60.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},60.0,u))) >>
S [3168] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge_Or_Check_Scanner >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge_Or_Check_Scanner >>";} }
         then send new AadlEvent() via do_scan;
         then done;
Q [3111] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::check_scanner`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::pass

Clinician_Reauthenticator.i: <<M(authenticating) and x>> A <<M(ready)>> for pass: authenticating-[x]->ready{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3180] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3184] first start;
         then accept AadlEvent via authentication_pass;
         then done;
Q [3109] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::pass`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::fail

Clinician_Reauthenticator.i: <<M(authenticating) and x>> A <<M(refused)>> for fail: authenticating-[x]->refused{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3190] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3194] first start;
         then accept AadlEvent via authentication_fail {
           @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Clinician_Not_Authenticated >>";} }
         then send display_message.itm via display_message;
         then done;
Q [3113] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::fail`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::ask_again

Clinician_Reauthenticator.i: <<M(refused) and x>> A <<M(scanning)>> for ask_again: refused-[x]->scanning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3205] << TimedOut({authentication_fail},3.0,now)
            and (forall u~Instant in birth(refused) ., now are
                   not TimedOut({authentication_fail},3.0,u)) >>
S [3209] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send new AadlEvent() via do_scan;
         then done;
Q [3111] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::ask_again`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Reauthenticator.i::no_answer

Clinician_Reauthenticator.i: <<M(authenticating) and x>> A <<M(scanning)>> for no_answer: authenticating-[x]->scanning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [3221] << TimedOut({authenticate_clinician},180.0,now)
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u))) >>
S [3225] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Scan_Badge >>";} }
         then send new AadlEvent() via do_scan;
         then done;
Q [3111] << true >>
```

Reduced in `CRA_1` (its obligations derived from `Clinician_Reauthenticator.i::no_answer`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CRA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end CRA_0.Clinician_Reauthenticator.i
