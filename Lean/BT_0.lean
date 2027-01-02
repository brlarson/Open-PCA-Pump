import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# BT_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `BT_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace BT_0.Boss_Thread.i

/-! ### Boss_Thread.i::UC1_1

Boss_Thread.i: <<M(UC1_1_press_power_switch) and x>> A <<M(EC4_POST)>> for UC1_1: UC1_1_press_power_switch-[x]->EC4_POST{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [278] << true >>
S [281] first start;
        then assign display_message.itm.value := iPCA_Types::Message::No_Message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::No_Message >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::No_Message >>";} }
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then assign vial_loaded.itm.value := false {
          @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
        then send vial_loaded.itm via vial_loaded {
          @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>";} }
        then send log_event.itm via log_event;
        then done;
Q [223] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4

Boss_Thread.i: <<M(EC4_POST) and x>> A <<M(EC4_POST_fail)>> for EC4: EC4_POST-[x]->EC4_POST_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [302] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [306] first start;
        then accept AadlEvent via post_fail {
          @Assert{k=AssertKind::post; f="<< post_fail@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::POST_failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::POST_failure >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::POST_failure >>";} }
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Beep {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [224] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a

Boss_Thread.i: <<M(EC4_POST_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC4a: EC4_POST_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [325] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [329] first start;
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b

Boss_Thread.i: <<M(EC4_POST) and x>> A <<M(UC1_2_make_sound)>> for EC4b: EC4_POST-[x]->UC1_2_make_sound{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [342] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [346] first start;
        then accept AadlEvent via post_done {
          @Assert{k=AssertKind::post; f="<< post_done@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>";} }
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Beep {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Beep >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [225] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4b`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_2

Boss_Thread.i: <<M(UC1_2_make_sound) and x>> A <<M(UC1_3_display_scan_badge)>> for UC1_2: UC1_2_make_sound-[x]->UC1_3_display_scan_badge{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [365] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [369] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [227] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17

Boss_Thread.i: <<M(UC1_2_make_sound) and x>> A <<M(EC17_audio_fail)>> for EC17: UC1_2_make_sound-[x]->EC17_audio_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [380] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [384] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Sound_Failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Sound_Failure >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Sound_Failure >>";} }
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [226] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_stop_button_pressed

Boss_Thread.i: <<M(EC17_audio_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC17a_stop_button_pressed: EC17_audio_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [401] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [405] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_timeout

Boss_Thread.i: <<M(EC17_audio_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC17a_timeout: EC17_audio_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [416] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [420] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3

Boss_Thread.i: <<M(UC1_3_display_scan_badge) and x>> A <<M(UC1_3_do_scan)>> for UC1_3: UC1_3_display_scan_badge-[x]->UC1_3_do_scan{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [429] << true >>
S [432] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
        then send new AadlEvent() via do_scan;
        then done;
Q [228] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a

Boss_Thread.i: <<M(UC1_3_do_scan) and x>> A <<M(UC1_4_authenticate_clinician)>> for UC1_3a: UC1_3_do_scan-[x]->UC1_4_authenticate_clinician{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [442] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [446] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_clinician {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [229] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_3a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3_rescan

Boss_Thread.i: <<M(UC1_3_do_scan) and x>> A <<M(UC1_3_do_scan)>> for UC1_3_rescan: UC1_3_do_scan-[x]->UC1_3_do_scan{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [459] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [463] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
            "Message::Scan_Badge_Or_Check_Scanner >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
            "Message::Scan_Badge_Or_Check_Scanner >>";} }
        then send new AadlEvent() via do_scan;
        then done;
Q [228] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_3_rescan`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4

Boss_Thread.i: <<M(UC1_4_authenticate_clinician) and x>> A <<M(UC1_5_display_scan_wristband)>> for UC1_4: UC1_4_authenticate_clinician-[x]->UC1_5_display_scan_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [475] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [479] first start;
        then accept AadlEvent via authentication_pass {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
        then send new AadlEvent() via do_scan {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [231] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14

Boss_Thread.i: <<M(UC1_4_authenticate_clinician) and x>> A <<M(EC14_clinician_authentication_fail)>> for EC14: UC1_4_authenticate_clinician-[x]->EC14_clinician_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [496] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [500] first start;
        then accept AadlEvent via authentication_fail {
          @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [230] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_stop_button_pressed

Boss_Thread.i: <<M(EC14_clinician_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC14a_stop_button_pressed: EC14_clinician_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [515] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [519] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_timeout

Boss_Thread.i: <<M(EC14_clinician_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC14a_timeout: EC14_clinician_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [530] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [534] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5

Boss_Thread.i: <<M(UC1_5_display_scan_wristband) and x>> A <<M(UC1_6_authenticate_patient)>> for UC1_5: UC1_5_display_scan_wristband-[x]->UC1_6_authenticate_patient{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [543] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [547] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_patient {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [232] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6

Boss_Thread.i: <<M(UC1_6_authenticate_patient) and x>> A <<M(UC1_7_display_scan_Rx)>> for UC1_6: UC1_6_authenticate_patient-[x]->UC1_7_display_scan_Rx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [560] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [564] first start;
        then accept AadlEvent via authentication_pass {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Scan_Rx {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
        then send new AadlEvent() via do_scan {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [234] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15

Boss_Thread.i: <<M(UC1_6_authenticate_patient) and x>> A <<M(EC15_patient_authentication_fail)>> for EC15: UC1_6_authenticate_patient-[x]->EC15_patient_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [581] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [585] first start;
        then accept AadlEvent via authentication_fail {
          @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [233] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_stop_button_pressed

Boss_Thread.i: <<M(EC15_patient_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC15a_stop_button_pressed: EC15_patient_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [600] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [604] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_timeout

Boss_Thread.i: <<M(EC15_patient_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC15a_timeout: EC15_patient_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [615] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [619] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7

Boss_Thread.i: <<M(UC1_7_display_scan_Rx) and x>> A <<M(UC1_8_authenticate_Rx)>> for UC1_7: UC1_7_display_scan_Rx-[x]->UC1_8_authenticate_Rx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [628] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [632] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_prescription {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [235] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8

Boss_Thread.i: <<M(UC1_8_authenticate_Rx) and x>> A <<M(UC1_9_drug_check)>> for UC1_8: UC1_8_authenticate_Rx-[x]->UC1_9_drug_check{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [645] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [649] first start;
        then accept AadlEvent via authentication_pass {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then send new AadlEvent() via check_prescription {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [237] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_8`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16

Boss_Thread.i: <<M(UC1_8_authenticate_Rx) and x>> A <<M(EC16_Rx_authentication_fail)>> for EC16: UC1_8_authenticate_Rx-[x]->EC16_Rx_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [662] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [666] first start;
        then accept AadlEvent via authentication_fail {
          @Assert{k=AssertKind::post; f="<< authentication_fail@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [236] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_stop_button_pressed

Boss_Thread.i: <<M(EC16_Rx_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC16a_stop_button_pressed: EC16_Rx_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [681] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [685] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_timeout

Boss_Thread.i: <<M(EC16_Rx_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC16a_timeout: EC16_Rx_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [696] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [700] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(UC1_9_drug_not_in_library)>> for UC1_9a: UC1_9_drug_check-[x]->UC1_9_drug_not_in_library{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [713] first start;
        then accept AadlEvent via drug_not_in_library {
          @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::drug_not_in_library >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::drug_not_in_library >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>";} }
        then send log_event.itm via log_event;
        then done;
Q [238] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_stop_button_pressed

Boss_Thread.i: <<M(UC1_9_drug_not_in_library) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_9b_stop_button_pressed: UC1_9_drug_not_in_library-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [728] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [732] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9b_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_timeout

Boss_Thread.i: <<M(UC1_9_drug_not_in_library) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_9b_timeout: UC1_9_drug_not_in_library-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [743] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [747] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9b_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(EC3_hard_limit_fail)>> for EC3: UC1_9_drug_check-[x]->EC3_hard_limit_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [760] first start;
        then accept AadlEvent via hard_limit_violated {
          @Assert{k=AssertKind::post; f="<< hard_limit_violated@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::hard_limit_violated >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::hard_limit_violated >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [239] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_stop_button_pressed

Boss_Thread.i: <<M(EC3_hard_limit_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC3a_stop_button_pressed: EC3_hard_limit_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [775] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [779] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_timeout

Boss_Thread.i: <<M(EC3_hard_limit_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC3a_timeout: EC3_hard_limit_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [790] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [794] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(EC2_soft_limit_rejected)>> for EC2: UC1_9_drug_check-[x]->EC2_soft_limit_rejected{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [807] first start;
        then accept AadlEvent via reject_soft_limit_exception {
          @Assert{k=AssertKind::post; f="<< reject_soft_limit_exception@now >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>";} }
        then send log_event.itm via log_event;
        then done;
Q [240] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_stop_button_pressed

Boss_Thread.i: <<M(EC2_soft_limit_rejected) and x>> A <<M(UC1_17_display_remove_needle)>> for EC2a_stop_button_pressed: EC2_soft_limit_rejected-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [822] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [826] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_timeout

Boss_Thread.i: <<M(EC2_soft_limit_rejected) and x>> A <<M(UC1_17_display_remove_needle)>> for EC2a_timeout: EC2_soft_limit_rejected-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [837] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [841] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(UC1_10_display_insert_vial)>> for UC1_9c: UC1_9_drug_check-[x]->UC1_10_display_insert_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [854] first start;
        then accept AadlEvent via prescription_okay {
          @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
            "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
            "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send new AadlEvent() via begin_infusion {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
            "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9c`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10

Boss_Thread.i: <<M(UC1_10_display_insert_vial) and x>> A <<M(UC1_11_display_attach_tube)>> for UC1_10: UC1_10_display_insert_vial-[x]->UC1_11_display_attach_tube{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [883] first start;
        then accept AadlEvent via door_closed {
          @Assert{k=AssertKind::post; f="<< door_closed@now and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Attach_Tube {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Attach_Tube and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Attach_Tube and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign vial_loaded.itm.value := true {
          @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = true and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send vial_loaded.itm via vial_loaded {
          @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = true and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_10`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11

Boss_Thread.i: <<M(UC1_11_display_attach_tube) and x>> A <<M(UC1_12_display_prime_pump)>> for UC1_11: UC1_11_display_attach_tube-[x]->UC1_12_display_prime_pump{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [912] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [246] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_11`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12

Boss_Thread.i: <<M(UC1_12_display_prime_pump) and x>> A <<M(UC1_12_prime_start)>> for UC1_12: UC1_12_display_prime_pump-[x]->UC1_12_prime_start{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [932] first start;
        then accept AadlEvent via start_button_pressed {
          @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send new AadlEvent() via begin_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [248] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_12`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13

Boss_Thread.i: <<M(UC1_12_prime_start) and x>> A <<M(UC1_13_display_insert_needle)>> for UC1_13: UC1_12_prime_start-[x]->UC1_13_display_insert_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [248] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [958] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send new AadlEvent() via end_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_13`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6

Boss_Thread.i: <<M(UC1_12_prime_start) and x>> A <<M(EC6_display_priming_fail)>> for EC6: UC1_12_prime_start-[x]->EC6_display_priming_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [248] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [984] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Priming_Failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
            "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
            "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
        then send new AadlEvent() via end_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
            "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
        then send new AadlEvent() via priming_failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure and "+
            "I[[iPCA_Assertions::PRIME_FAIL,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [249] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_stop_button_pressed

Boss_Thread.i: <<M(EC6_display_priming_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC6a_stop_button_pressed: EC6_display_priming_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1005] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({begin_priming},90.0,u))) >>
S [1009] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_timeout

Boss_Thread.i: <<M(EC6_display_priming_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC6a_timeout: EC6_display_priming_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1020] << TimedOut({begin_priming},90.0,now)
            and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({begin_priming},90.0,u))) >>
S [1024] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15

Boss_Thread.i: <<M(UC1_13_display_insert_needle) and x>> A <<M(UC1_15_continue_basal)>> for UC1_15: UC1_13_display_insert_needle-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1037] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via begin_infusion {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_15`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_pause

Boss_Thread.i: <<M(UC1_5_display_scan_wristband) and x>> A <<M(EC24_wristband)>> for EC24_wristband_pause: UC1_5_display_scan_wristband-[x]->EC24_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1053] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1057] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [252] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_wristband_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume

Boss_Thread.i: <<M(EC24_wristband) and x>> A <<M(UC1_5_display_scan_wristband)>> for EC24_wristband_resume: EC24_wristband-[x]->UC1_5_display_scan_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1074] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
         then send new AadlEvent() via do_scan {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Wristband >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
         then send log_event.itm via log_event;
         then done;
Q [231] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_scan

Boss_Thread.i: <<M(EC24_wristband) and x>> A <<M(EC24_wristband)>> for EC24_wristband_scan: EC24_wristband-[x]->EC24_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1091] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1095] first start;
         then accept AadlEvent via scan_done;
         then done;
Q [252] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_wristband_scan`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_fail

Boss_Thread.i: <<M(EC24_wristband) and x>> A <<M(EC24_wristband)>> for EC24_wristband_fail: EC24_wristband-[x]->EC24_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1101] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1105] first start;
         then accept AadlEvent via authentication_fail;
         then done;
Q [252] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_wristband_fail`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_pause

Boss_Thread.i: <<M(UC1_7_display_scan_Rx) and x>> A <<M(EC24_label)>> for EC24_label_pause: UC1_7_display_scan_Rx-[x]->EC24_label{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1111] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1115] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [253] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_label_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume

Boss_Thread.i: <<M(EC24_label) and x>> A <<M(UC1_7_display_scan_Rx)>> for EC24_label_resume: EC24_label-[x]->UC1_7_display_scan_Rx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1132] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Scan_Rx {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
         then send new AadlEvent() via do_scan {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Rx >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
         then send log_event.itm via log_event;
         then done;
Q [234] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_label_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_scan

Boss_Thread.i: <<M(EC24_label) and x>> A <<M(EC24_label)>> for EC24_label_scan: EC24_label-[x]->EC24_label{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1149] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1153] first start;
         then accept AadlEvent via scan_done;
         then done;
Q [253] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_label_scan`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_fail

Boss_Thread.i: <<M(EC24_label) and x>> A <<M(EC24_label)>> for EC24_label_fail: EC24_label-[x]->EC24_label{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1159] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1163] first start;
         then accept AadlEvent via authentication_fail;
         then done;
Q [253] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_label_fail`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_pause

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(EC24_check)>> for EC24_check_pause: UC1_9_drug_check-[x]->EC24_check{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1173] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [254] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_check_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_resume

Boss_Thread.i: <<M(EC24_check) and x>> A <<M(UC1_9_drug_check)>> for EC24_check_resume: EC24_check-[x]->UC1_9_drug_check{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1186] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1190] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
         then send new AadlEvent() via check_prescription {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>";} }
         then send log_event.itm via log_event;
         then done;
Q [237] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_check_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_pause

Boss_Thread.i: <<M(UC1_10_display_insert_vial) and x>> A <<M(EC24_vial)>> for EC24_vial_pause: UC1_10_display_insert_vial-[x]->EC24_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1207] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_vial_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume

Boss_Thread.i: <<M(EC24_vial) and x>> A <<M(UC1_10_display_insert_vial)>> for EC24_vial_resume: EC24_vial-[x]->UC1_10_display_insert_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [256] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1225] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = "+
             "Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_vial_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_door

Boss_Thread.i: <<M(EC24_vial) and x>> A <<M(EC24_vial)>> for EC24_vial_door: EC24_vial-[x]->EC24_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [256] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1250] first start;
         then accept AadlEvent via door_closed {
           @Assert{k=AssertKind::post; f="<< door_closed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then done;
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_vial_door`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_pause

Boss_Thread.i: <<M(UC1_12_display_prime_pump) and x>> A <<M(EC24_prime)>> for EC24_prime_pause: UC1_12_display_prime_pump-[x]->EC24_prime{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1262] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [258] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_prime_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume

Boss_Thread.i: <<M(EC24_prime) and x>> A <<M(UC1_12_display_prime_pump)>> for EC24_prime_resume: EC24_prime-[x]->UC1_12_display_prime_pump{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [258] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1280] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [246] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_prime_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_start

Boss_Thread.i: <<M(EC24_prime) and x>> A <<M(EC24_prime)>> for EC24_prime_start: EC24_prime-[x]->EC24_prime{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [258] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1303] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then done;
Q [258] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_prime_start`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_pause

Boss_Thread.i: <<M(UC1_13_display_insert_needle) and x>> A <<M(EC24_needle)>> for EC24_needle_pause: UC1_13_display_insert_needle-[x]->EC24_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [251] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1315] first start;
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and "+
             "I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via long_pause;
         then done;
Q [260] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_needle_pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume

Boss_Thread.i: <<M(EC24_needle) and x>> A <<M(UC1_13_display_insert_needle)>> for EC24_needle_resume: EC24_needle-[x]->UC1_13_display_insert_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [260] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1333] first start;
         then accept AadlEvent via authentication_pass {
           @Assert{k=AssertKind::post; f="<< authentication_pass@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [251] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_needle_resume`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_start

Boss_Thread.i: <<M(EC24_needle) and x>> A <<M(EC24_needle)>> for EC24_needle_start: EC24_needle-[x]->EC24_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [260] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1356] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then done;
Q [260] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_needle_start`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_okay

Boss_Thread.i: <<M(EC24_check) and x>> A <<M(EC24_vial)>> for EC24_check_okay: EC24_check-[x]->EC24_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1364] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1368] first start;
         then accept AadlEvent via prescription_okay {
           @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via begin_infusion {
           @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [256] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC24_check_okay`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_16_stop_button_pressed)>> for UC1_16: UC1_15_continue_basal-[x]->UC1_16_stop_button_pressed{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1388] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via halt_infusion {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [264] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_16`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_15_continue_basal)>> for UC7: UC1_16_stop_button_pressed-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1408] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via begin_infusion {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_15_continue_basal)>> for UC5: UC1_15_continue_basal-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1428] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send new AadlEvent() via begin_infusion {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [262] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(EC20_KVO_until_stop)>> for EC20: UC1_15_continue_basal-[x]->EC20_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1448] first start;
         then accept AadlEvent via low_reservoir {
           @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
         then send log_event.itm via log_event;
         then done;
Q [266] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC21

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_17_display_remove_needle)>> for EC21: UC1_15_continue_basal-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1463] first start;
         then accept AadlEvent via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC21`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(EC13_KVO_until_stop)>> for EC13: UC1_15_continue_basal-[x]->EC13_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1478] first start;
         then accept AadlEvent via at_max_drug_per_hour {
           @Assert{k=AssertKind::post; f="<< at_max_drug_per_hour@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>";} }
         then send log_event.itm via log_event;
         then done;
Q [265] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_stop

Boss_Thread.i: <<M(EC13_KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for EC13_stop: EC13_KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1493] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then send new AadlEvent() via halt_infusion {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_start

Boss_Thread.i: <<M(EC13_KVO_until_stop) and x>> A <<M(EC13_KVO_until_stop)>> for EC13_start: EC13_KVO_until_stop-[x]->EC13_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1510] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
         then send log_event.itm via log_event;
         then done;
Q [265] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_start`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_low

Boss_Thread.i: <<M(EC13_KVO_until_stop) and x>> A <<M(EC13_KVO_until_stop)>> for EC13_low: EC13_KVO_until_stop-[x]->EC13_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1525] first start;
         then accept AadlEvent via low_reservoir {
           @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
         then send log_event.itm via log_event;
         then done;
Q [265] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_empty

Boss_Thread.i: <<M(EC13_KVO_until_stop) and x>> A <<M(EC13_KVO_until_stop)>> for EC13_empty: EC13_KVO_until_stop-[x]->EC13_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1540] first start;
         then accept AadlEvent via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
         then send log_event.itm via log_event;
         then done;
Q [265] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_after_stop

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_17_display_remove_needle)>> for EC13_after_stop: UC1_16_stop_button_pressed-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1555] first start;
         then accept AadlEvent via at_max_drug_per_hour {
           @Assert{k=AssertKind::post; f="<< at_max_drug_per_hour@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_after_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_halt

Boss_Thread.i: <<M(EC13_KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for EC13_halt: EC13_KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1570] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC13_halt`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20_stop

Boss_Thread.i: <<M(EC20_KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for EC20_stop: EC20_KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1585] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then send new AadlEvent() via halt_infusion {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20_start

Boss_Thread.i: <<M(EC20_KVO_until_stop) and x>> A <<M(EC20_KVO_until_stop)>> for EC20_start: EC20_KVO_until_stop-[x]->EC20_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1602] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
         then send log_event.itm via log_event;
         then done;
Q [266] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20_start`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20_empty

Boss_Thread.i: <<M(EC20_KVO_until_stop) and x>> A <<M(EC20_KVO_until_stop)>> for EC20_empty: EC20_KVO_until_stop-[x]->EC20_KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1617] first start;
         then accept AadlEvent via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
         then send log_event.itm via log_event;
         then done;
Q [266] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20_halt

Boss_Thread.i: <<M(EC20_KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for EC20_halt: EC20_KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1632] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20_halt`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(KVO_until_stop)>> for KVO: UC1_15_continue_basal-[x]->KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1647] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< pump_at_KVO_rate@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Held_At_KVO >>";} }
         then send log_event.itm via log_event;
         then done;
Q [267] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_stop

Boss_Thread.i: <<M(KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for KVO_stop: KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1662] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then send new AadlEvent() via halt_infusion {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_start

Boss_Thread.i: <<M(KVO_until_stop) and x>> A <<M(KVO_until_stop)>> for KVO_start: KVO_until_stop-[x]->KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1679] first start;
         then accept AadlEvent via start_button_pressed {
           @Assert{k=AssertKind::post; f="<< start_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>";} }
         then send log_event.itm via log_event;
         then done;
Q [267] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_start`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_low

Boss_Thread.i: <<M(KVO_until_stop) and x>> A <<M(KVO_until_stop)>> for KVO_low: KVO_until_stop-[x]->KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1694] first start;
         then accept AadlEvent via low_reservoir {
           @Assert{k=AssertKind::post; f="<< low_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>";} }
         then send log_event.itm via log_event;
         then done;
Q [267] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_empty

Boss_Thread.i: <<M(KVO_until_stop) and x>> A <<M(KVO_until_stop)>> for KVO_empty: KVO_until_stop-[x]->KVO_until_stop{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1709] first start;
         then accept AadlEvent via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
         then send log_event.itm via log_event;
         then done;
Q [267] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_halt

Boss_Thread.i: <<M(KVO_until_stop) and x>> A <<M(UC1_17_display_remove_needle)>> for KVO_halt: KVO_until_stop-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1724] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_halt`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::KVO_after_stop

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_17_display_remove_needle)>> for KVO_after_stop: UC1_16_stop_button_pressed-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1739] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< pump_at_KVO_rate@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Held_At_KVO) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Held_At_KVO >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::KVO_after_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::Halt

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_17_display_remove_needle)>> for Halt: UC1_15_continue_basal-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1754] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::Halt`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::Halt_after_stop

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_17_display_remove_needle)>> for Halt_after_stop: UC1_16_stop_button_pressed-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1769] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< stop_pumping_completely@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Halted_By_Alarm) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::Halt_after_stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_17a: UC1_16_stop_button_pressed-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1784] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>";} }
         then send log_event.itm via log_event;
         then done;
Q [268] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_17a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17

Boss_Thread.i: <<M(UC1_17_display_remove_needle) and x>> A <<M(UC1_17_remove_needle)>> for UC1_17: UC1_17_display_remove_needle-[x]->UC1_17_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1795] << true >>
S [1798] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
         then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
           @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
         then send sound_type.itm via sound_type;
         then done;
Q [269] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_17`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18

Boss_Thread.i: <<M(UC1_17_remove_needle) and x>> A <<M(UC8_2_display_replace_vial)>> for UC1_18: UC1_17_remove_needle-[x]->UC8_2_display_replace_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1810] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1814] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>";} }
         then assign vial_loaded.itm.value := false {
           @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
         then send vial_loaded.itm via vial_loaded {
           @Assert{k=AssertKind::post; f="<< I[[vial_loaded::itm::value,now]] = false >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>";} }
         then send log_event.itm via log_event;
         then done;
Q [270] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_18`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4

Boss_Thread.i: <<M(UC8_2_display_replace_vial) and x>> A <<M(UC8_5_flushing)>> for UC8_4: UC8_2_display_replace_vial-[x]->UC8_5_flushing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1834] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1838] first start;
         then accept AadlEvent via flush_button_pressed {
           @Assert{k=AssertKind::post; f="<< flush_button_pressed@now >>";} }
         then assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
         then send new AadlEvent() via begin_flushing {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>";} }
         then send log_event.itm via log_event;
         then done;
Q [271] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC8_4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5

Boss_Thread.i: <<M(UC8_5_flushing) and x>> A <<M(UC1_18_display_remove_vial)>> for UC8_5: UC8_5_flushing-[x]->UC1_18_display_remove_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1856] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1860] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
         then send new AadlEvent() via end_flushing {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>";} }
         then send log_event.itm via log_event;
         then done;
Q [272] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC8_5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19

Boss_Thread.i: <<M(UC1_18_display_remove_vial) and x>> A <<M(UC1_19_display_turn_off_pump)>> for UC1_19: UC1_18_display_remove_vial-[x]->UC1_19_display_turn_off_pump{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1878] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1882] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign display_message.itm.value := iPCA_Types::Message::turn_off {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::turn_off >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::turn_off >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>";} }
         then send log_event.itm via log_event;
         then done;
Q [273] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_19`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19a

Boss_Thread.i: <<M(UC1_19_display_turn_off_pump) and x>> A <<M(Power_Down)>> for UC1_19a: UC1_19_display_turn_off_pump-[x]->Power_Down{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1897] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1901] first start;
         then accept AadlEvent via turn_off {
           @Assert{k=AssertKind::post; f="<< turn_off@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>";} }
         then send log_event.itm via log_event;
         then done;
Q [274] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_19a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_0.Boss_Thread.i
