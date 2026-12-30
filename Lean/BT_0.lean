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
P [215] << true >>
S [218] first start;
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
Q [172] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4

Boss_Thread.i: <<M(EC4_POST) and x>> A <<M(EC4_POST_fail)>> for EC4: EC4_POST-[x]->EC4_POST_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [239] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [243] first start;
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
Q [173] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a

Boss_Thread.i: <<M(EC4_POST_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC4a: EC4_POST_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [262] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [266] first start;
        then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then send sound_type.itm via sound_type {
          @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b

Boss_Thread.i: <<M(EC4_POST) and x>> A <<M(UC1_2_make_sound)>> for EC4b: EC4_POST-[x]->UC1_2_make_sound{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [279] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [283] first start;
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
Q [174] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC4b`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_2

Boss_Thread.i: <<M(UC1_2_make_sound) and x>> A <<M(UC1_3_display_scan_badge)>> for UC1_2: UC1_2_make_sound-[x]->UC1_3_display_scan_badge{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [302] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [306] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [176] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17

Boss_Thread.i: <<M(UC1_2_make_sound) and x>> A <<M(EC17_audio_fail)>> for EC17: UC1_2_make_sound-[x]->EC17_audio_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [317] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [321] first start;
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
Q [175] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_stop_button_pressed

Boss_Thread.i: <<M(EC17_audio_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC17a_stop_button_pressed: EC17_audio_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [338] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [342] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_timeout

Boss_Thread.i: <<M(EC17_audio_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC17a_timeout: EC17_audio_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [353] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [357] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC17a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3

Boss_Thread.i: <<M(UC1_3_display_scan_badge) and x>> A <<M(UC1_3_do_scan)>> for UC1_3: UC1_3_display_scan_badge-[x]->UC1_3_do_scan{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [366] << true >>
S [369] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Scan_Badge {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Scan_Badge >>";} }
        then send new AadlEvent() via do_scan;
        then done;
Q [177] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a

Boss_Thread.i: <<M(UC1_3_do_scan) and x>> A <<M(UC1_4_authenticate_clinician)>> for UC1_3a: UC1_3_do_scan-[x]->UC1_4_authenticate_clinician{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [379] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [383] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_clinician {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [178] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_3a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4

Boss_Thread.i: <<M(UC1_4_authenticate_clinician) and x>> A <<M(UC1_5_display_scan_wristband)>> for UC1_4: UC1_4_authenticate_clinician-[x]->UC1_5_display_scan_wristband{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [396] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [400] first start;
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
Q [180] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14

Boss_Thread.i: <<M(UC1_4_authenticate_clinician) and x>> A <<M(EC14_clinician_authentication_fail)>> for EC14: UC1_4_authenticate_clinician-[x]->EC14_clinician_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [417] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [421] first start;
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
Q [179] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_stop_button_pressed

Boss_Thread.i: <<M(EC14_clinician_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC14a_stop_button_pressed: EC14_clinician_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [436] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [440] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_timeout

Boss_Thread.i: <<M(EC14_clinician_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC14a_timeout: EC14_clinician_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [451] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [455] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC14a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5

Boss_Thread.i: <<M(UC1_5_display_scan_wristband) and x>> A <<M(UC1_6_authenticate_patient)>> for UC1_5: UC1_5_display_scan_wristband-[x]->UC1_6_authenticate_patient{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [464] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [468] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_patient {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [181] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6

Boss_Thread.i: <<M(UC1_6_authenticate_patient) and x>> A <<M(UC1_7_display_scan_Rx)>> for UC1_6: UC1_6_authenticate_patient-[x]->UC1_7_display_scan_Rx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [481] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [485] first start;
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
Q [183] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15

Boss_Thread.i: <<M(UC1_6_authenticate_patient) and x>> A <<M(EC15_patient_authentication_fail)>> for EC15: UC1_6_authenticate_patient-[x]->EC15_patient_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [502] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [506] first start;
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
Q [182] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_stop_button_pressed

Boss_Thread.i: <<M(EC15_patient_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC15a_stop_button_pressed: EC15_patient_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [521] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [525] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_timeout

Boss_Thread.i: <<M(EC15_patient_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC15a_timeout: EC15_patient_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [536] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [540] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC15a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7

Boss_Thread.i: <<M(UC1_7_display_scan_Rx) and x>> A <<M(UC1_8_authenticate_Rx)>> for UC1_7: UC1_7_display_scan_Rx-[x]->UC1_8_authenticate_Rx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [549] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [553] first start;
        then accept AadlEvent via scan_done {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then send new AadlEvent() via authenticate_prescription {
          @Assert{k=AssertKind::post; f="<< scan_done@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>";} }
        then send log_event.itm via log_event;
        then done;
Q [184] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8

Boss_Thread.i: <<M(UC1_8_authenticate_Rx) and x>> A <<M(UC1_9_drug_check)>> for UC1_8: UC1_8_authenticate_Rx-[x]->UC1_9_drug_check{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [570] first start;
        then accept AadlEvent via authentication_pass {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then send new AadlEvent() via check_prescription {
          @Assert{k=AssertKind::post; f="<< authentication_pass@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>";} }
        then send log_event.itm via log_event;
        then done;
Q [186] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_8`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16

Boss_Thread.i: <<M(UC1_8_authenticate_Rx) and x>> A <<M(EC16_Rx_authentication_fail)>> for EC16: UC1_8_authenticate_Rx-[x]->EC16_Rx_authentication_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [587] first start;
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
Q [185] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_stop_button_pressed

Boss_Thread.i: <<M(EC16_Rx_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC16a_stop_button_pressed: EC16_Rx_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [602] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [606] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_timeout

Boss_Thread.i: <<M(EC16_Rx_authentication_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC16a_timeout: EC16_Rx_authentication_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [617] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [621] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC16a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(UC1_9_drug_not_in_library)>> for UC1_9a: UC1_9_drug_check-[x]->UC1_9_drug_not_in_library{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [630] << (drug_not_in_library@now and (exists v~Item that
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
S [634] first start;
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
Q [187] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_stop_button_pressed

Boss_Thread.i: <<M(UC1_9_drug_not_in_library) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_9b_stop_button_pressed: UC1_9_drug_not_in_library-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [649] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [653] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9b_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_timeout

Boss_Thread.i: <<M(UC1_9_drug_not_in_library) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_9b_timeout: UC1_9_drug_not_in_library-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [664] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [668] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9b_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(EC3_hard_limit_fail)>> for EC3: UC1_9_drug_check-[x]->EC3_hard_limit_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [677] << (hard_limit_violated@now and (exists v~Item that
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
S [681] first start;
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
Q [188] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_stop_button_pressed

Boss_Thread.i: <<M(EC3_hard_limit_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC3a_stop_button_pressed: EC3_hard_limit_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [696] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [700] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_timeout

Boss_Thread.i: <<M(EC3_hard_limit_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC3a_timeout: EC3_hard_limit_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [711] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [715] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC3a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(EC2_soft_limit_rejected)>> for EC2: UC1_9_drug_check-[x]->EC2_soft_limit_rejected{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [724] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [728] first start;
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
Q [189] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_stop_button_pressed

Boss_Thread.i: <<M(EC2_soft_limit_rejected) and x>> A <<M(UC1_17_display_remove_needle)>> for EC2a_stop_button_pressed: EC2_soft_limit_rejected-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [743] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [747] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_timeout

Boss_Thread.i: <<M(EC2_soft_limit_rejected) and x>> A <<M(UC1_17_display_remove_needle)>> for EC2a_timeout: EC2_soft_limit_rejected-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [758] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [762] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC2a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c

Boss_Thread.i: <<M(UC1_9_drug_check) and x>> A <<M(UC1_10_display_insert_vial)>> for UC1_9c: UC1_9_drug_check-[x]->UC1_10_display_insert_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [771] << (prescription_okay@now and (exists v~Item that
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
S [775] first start;
        then accept AadlEvent via prescription_okay {
          @Assert{k=AssertKind::post; f="<< prescription_okay@now and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send new AadlEvent() via begin_infusion {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and "+
            "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
        then send log_event.itm via log_event;
        then done;
Q [191] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_9c`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10

Boss_Thread.i: <<M(UC1_10_display_insert_vial) and x>> A <<M(UC1_11_display_attach_tube)>> for UC1_10: UC1_10_display_insert_vial-[x]->UC1_11_display_attach_tube{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [191] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not (door_closed@u and (exists v~Item that
                                            v in I[[door_closed::incomingBuffer::elements,u]]))) >>
S [801] first start;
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
Q [193] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_10`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11

Boss_Thread.i: <<M(UC1_11_display_attach_tube) and x>> A <<M(UC1_12_display_prime_pump)>> for UC1_11: UC1_11_display_attach_tube-[x]->UC1_12_display_prime_pump{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [193] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [830] first start;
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
Q [195] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_11`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12

Boss_Thread.i: <<M(UC1_12_display_prime_pump) and x>> A <<M(UC1_12_prime_start)>> for UC1_12: UC1_12_display_prime_pump-[x]->UC1_12_prime_start{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [195] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [850] first start;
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
Q [197] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_12`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13

Boss_Thread.i: <<M(UC1_12_prime_start) and x>> A <<M(UC1_13_display_insert_needle)>> for UC1_13: UC1_12_prime_start-[x]->UC1_13_display_insert_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [197] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [876] first start;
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
Q [200] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_13`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6

Boss_Thread.i: <<M(UC1_12_prime_start) and x>> A <<M(EC6_display_priming_fail)>> for EC6: UC1_12_prime_start-[x]->EC6_display_priming_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [197] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [902] first start;
        then assign display_message.itm.value := iPCA_Types::Message::Priming_Failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure >>";} }
        then send display_message.itm via display_message {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure >>";} }
        then send new AadlEvent() via end_priming {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure >>";} }
        then send new AadlEvent() via priming_failure {
          @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Priming_Failure >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>";} }
        then send log_event.itm via log_event;
        then done;
Q [198] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_stop_button_pressed

Boss_Thread.i: <<M(EC6_display_priming_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC6a_stop_button_pressed: EC6_display_priming_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [919] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [923] first start;
        then accept AadlEvent via stop_button_pressed {
          @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6a_stop_button_pressed`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_timeout

Boss_Thread.i: <<M(EC6_display_priming_fail) and x>> A <<M(UC1_17_display_remove_needle)>> for EC6a_timeout: EC6_display_priming_fail-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [934] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [938] first start;
        then assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out) {
          @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>";} }
        then send log_event.itm via log_event;
        then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC6a_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15

Boss_Thread.i: <<M(UC1_13_display_insert_needle) and x>> A <<M(UC1_15_continue_basal)>> for UC1_15: UC1_13_display_insert_needle-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [200] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [951] first start;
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
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_15`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_16_stop_button_pressed)>> for UC1_16: UC1_15_continue_basal-[x]->UC1_16_stop_button_pressed{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [971] first start;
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
Q [204] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_16`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_15_continue_basal)>> for UC7: UC1_16_stop_button_pressed-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [204] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [991] first start;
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
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_15_continue_basal)>> for UC5: UC1_15_continue_basal-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1011] first start;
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
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_15_continue_basal)>> for EC20: UC1_15_continue_basal-[x]->UC1_15_continue_basal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1031] first start;
         then accept AadlEvent via low_reservoir {
           @Assert{k=AssertKind::post; f="<< low_reservoir@now and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low and "+
             "I[[iPCA_Assertions::RxOKAY,now]] = true >>";} }
         then send log_event.itm via log_event;
         then done;
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC20`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC21

Boss_Thread.i: <<M(UC1_15_continue_basal) and x>> A <<M(UC1_17_display_remove_needle)>> for EC21: UC1_15_continue_basal-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1048] first start;
         then accept AadlEvent via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< empty_reservoir@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>";} }
         then send log_event.itm via log_event;
         then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::EC21`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a

Boss_Thread.i: <<M(UC1_16_stop_button_pressed) and x>> A <<M(UC1_17_display_remove_needle)>> for UC1_17a: UC1_16_stop_button_pressed-[x]->UC1_17_display_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [204] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1063] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>";} }
         then send log_event.itm via log_event;
         then done;
Q [205] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_17a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17

Boss_Thread.i: <<M(UC1_17_display_remove_needle) and x>> A <<M(UC1_17_remove_needle)>> for UC1_17: UC1_17_display_remove_needle-[x]->UC1_17_remove_needle{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1074] << true >>
S [1077] first start;
         then assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
         then send display_message.itm via display_message {
           @Assert{k=AssertKind::post; f="<< I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>";} }
         then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {
           @Assert{k=AssertKind::post; f="<< I[[sound_type::itm::value,now]] = PcaSound::Silence >>";} }
         then send sound_type.itm via sound_type;
         then done;
Q [206] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_17`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18

Boss_Thread.i: <<M(UC1_17_remove_needle) and x>> A <<M(UC8_2_display_replace_vial)>> for UC1_18: UC1_17_remove_needle-[x]->UC8_2_display_replace_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1089] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1093] first start;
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
Q [207] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_18`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4

Boss_Thread.i: <<M(UC8_2_display_replace_vial) and x>> A <<M(UC8_5_flushing)>> for UC8_4: UC8_2_display_replace_vial-[x]->UC8_5_flushing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1113] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1117] first start;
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
Q [208] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC8_4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5

Boss_Thread.i: <<M(UC8_5_flushing) and x>> A <<M(UC1_18_display_remove_vial)>> for UC8_5: UC8_5_flushing-[x]->UC1_18_display_remove_vial{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1135] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1139] first start;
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
Q [209] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC8_5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19

Boss_Thread.i: <<M(UC1_18_display_remove_vial) and x>> A <<M(UC1_19_display_turn_off_pump)>> for UC1_19: UC1_18_display_remove_vial-[x]->UC1_19_display_turn_off_pump{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1157] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1161] first start;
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
Q [210] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_19`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19a

Boss_Thread.i: <<M(UC1_19_display_turn_off_pump) and x>> A <<M(Power_Down)>> for UC1_19a: UC1_19_display_turn_off_pump-[x]->Power_Down{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1176] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1180] first start;
         then accept AadlEvent via turn_off {
           @Assert{k=AssertKind::post; f="<< turn_off@now >>";} }
         then assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off) {
           @Assert{k=AssertKind::post; f="<< I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>";} }
         then send log_event.itm via log_event;
         then done;
Q [211] << true >>
```

Reduced in `BT_1` (its obligations derived from `Boss_Thread.i::UC1_19a`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_0.Boss_Thread.i
