import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# SYS_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `SYS_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace SYS_0.Generic_Medical_Function.i

/-- Generic_Medical_Function.i: <<mo_t_c = value(communication_subsystem.from_maintenance.load_drug_library)>> -> <<mo_t_c = value(operation_subsystem.from_maintenance.load_drug_library)>> for connection mo_t_c: communication_subsystem.from_maintenance.load_drug_library to operation_subsystem.from_maintenance.load_drug_library

`P implies Q` at every instant `now`.

```
Values: mo_t_c
P [123] << mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>
S [113] ->
Q [138] << mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>
``` -/
theorem mo_t_c_3_value : holds (cond% << mo_t_c_3_value :  :
    (mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
    implies
    (mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) >>) := by
  po_last

end SYS_0.Generic_Medical_Function.i

namespace SYS_0.Safety.i

/-- Safety.i: <<M(error_detect.illuminate)>> -> <<M(led.illuminate)>> for connection i: error_detect.illuminate to led.illuminate

`P implies Q` at every instant `now`.

```
P [215] << (I[[i::itm::value,now]] = true implies (exists t~Instant that
                 t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                     or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                     or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                     or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                     or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that
                           t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                               or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                               or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                               or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                               or I[[iPCA_Assertions::TM_FAIL,t]] = true))
                               implies I[[i::itm::value,now]] = true) >>
S [46] ->
Q [110] << (I[[i::itm::value,now]] = true implies (exists t~Instant that
                 t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                     or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                     or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                     or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                     or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that
                           t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                               or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                               or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                               or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                               or I[[iPCA_Assertions::TM_FAIL,t]] = true))
                               implies I[[i::itm::value,now]] = true) >>
``` -/
theorem i : holds (cond% << i :  :
    ((I[[i::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[i::itm::value,now]] = true))
    implies
    ((I[[i::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[i::itm::value,now]] = true)) >>) := by
  po_last

end SYS_0.Safety.i

namespace SYS_0.Open_PCA_Context.i

/-- Open_PCA_Context.i: <<infusion_set = value(pca_pump.act.drug_outlet)>> -> <<infusion_set = value(patient.infused_drug)>> for connection infusion_set: pca_pump.act.drug_outlet to patient.infused_drug

`P implies Q` at every instant `now`.

```
Values: infusion_set
P [47] << infusion_set = realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) >>
S [64] ->
Q [131] << infusion_set = realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]) >>
``` -/
theorem infusion_set_value : holds (cond% << infusion_set_value :  :
    (infusion_set = realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))
    implies
    (infusion_set = realOf(I[[iPCA_Assertions::INFUSION_RATE,now]])) >>) := by
  po_last

end SYS_0.Open_PCA_Context.i

namespace SYS_0.PCA_Function.i

/-- PCA_Function.i: <<M(security_subsystem.crypto_control.prescription)>> -> <<M(operation_subsystem.operation_process.operation_threads.prescription_checker.prescription)>> for connection cryp_o_sec_10: security_subsystem.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription

`P implies Q` at every instant `now`.

```
P [858] << I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [119] ->
Q [1836] << I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem cryp_o_sec_10 : holds (cond% << cryp_o_sec_10 :  :
    (I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
    implies
    (I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>) := by
  po_last

/-- value(operation_subsystem.operation_process.operation_threads.prescription_checker.prescription)>> for connection cryp_o_sec: security_subsystem.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription

`P implies Q` at every instant `now`.

```
Values: cryp_o_sec
P [856] << cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>
S [119] ->
Q [1834] << cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>
``` -/
theorem cryp_o_sec_10_value : holds (cond% << cryp_o_sec_10_value :  :
    (cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
    implies
    (cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]) >>) := by
  po_last

/-- PCA_Function.i: <<M(security_subsystem.crypto_control.prescription)>> -> <<M(operation_subsystem.operation_process.operation_threads.prescription_checker.prescription)>> for connection cryp_o_sec_12: security_subsystem.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription

`P implies Q` at every instant `now`.

```
P [858] << I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [119] ->
Q [1836] << I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem cryp_o_sec_12 : holds (cond% << cryp_o_sec_12 :  :
    (I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
    implies
    (I[[cryp_o_sec::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>) := by
  po_last

/-- value(operation_subsystem.operation_process.operation_threads.prescription_checker.prescription)>> for connection cryp_o_sec: security_subsystem.crypto_control.prescription to operation_subsystem.operation_process.operation_threads.prescription_checker.prescription

`P implies Q` at every instant `now`.

```
Values: cryp_o_sec
P [856] << cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>
S [119] ->
Q [1834] << cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]] >>
``` -/
theorem cryp_o_sec_12_value : holds (cond% << cryp_o_sec_12_value :  :
    (cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
    implies
    (cryp_o_sec = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]) >>) := by
  po_last

/-- PCA_Function.i: <<mo_t_c = value(communication_subsystem.from_maintenance.load_drug_library)>> -> <<mo_t_c = value(operation_subsystem.operation_process.drug_library.load_drug_library)>> for connection mo_t_c: communication_subsystem.from_maintenance.load_drug_library to operation_subsystem.operation_process.drug_library.load_drug_library

`P implies Q` at every instant `now`.

```
Values: mo_t_c
P [218] << mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>
S [121] ->
Q [79] << mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>
``` -/
theorem mo_t_c_1_value : holds (cond% << mo_t_c_1_value :  :
    (mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
    implies
    (mo_t_c = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) >>) := by
  po_last

/-- operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_request_not_too_soon to gui_subsystem.control_panel.ui_process.ui_thread.patient_request_not_too_soon

`P implies Q` at every instant `now`.

```
P [2420] << (I[[patient_bolus_checker::last_patient_bolus,now]] =
                I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
            and (patient_button_request@now implies
                (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[minimum_time_between_bolus::itm::value,now]])
            and (I[[patient_bolus_checker::bolus_allowed,now]] = true
                or I[[patient_bolus_checker::bolus_allowed,now]] = false)
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
            and (realOf(I[[vtbi::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
            and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
            and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
            and (PATIENT_REQUEST_NOT_TOO_SOON(now)
                and not (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>
S [123] ->
Q [89] << PATIENT_REQUEST_NOT_TOO_SOON(now) >>
``` -/
theorem o_g_9 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) : holds (cond% << o_g_9 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[patient_bolus_checker::last_patient_bolus,now]] = I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[patient_bolus_checker::bolus_allowed,now]] = true
      or I[[patient_bolus_checker::bolus_allowed,now]] = false)
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
      and (PATIENT_REQUEST_NOT_TOO_SOON(now) and not (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
      realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) > realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.2.2.2.2.2.2.2.2.1

/-- operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_request_too_soon to gui_subsystem.control_panel.ui_process.ui_thread.patient_request_too_soon

`P implies Q` at every instant `now`.

```
P [2429] << (I[[patient_bolus_checker::last_patient_bolus,now]] =
                I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
            and (patient_button_request@now implies
                (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[minimum_time_between_bolus::itm::value,now]])
            and (I[[patient_bolus_checker::bolus_allowed,now]] = true
                or I[[patient_bolus_checker::bolus_allowed,now]] = false)
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
            and (realOf(I[[vtbi::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
            and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
            and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
            and
                (patient_button_request@now
                and PATIENT_REQUEST_NOT_TOO_SOON(I[[patient_bolus_checker::last_patient_bolus,now]])
                and seconds(now) -
                realOf(I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
                seconds(I[[patient_bolus_checker::last_patient_bolus,now]])) >>
S [123] ->
Q [92] << (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true
              and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
              and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
              seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])) >>
``` -/
theorem o_g_10 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_g_10 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[patient_bolus_checker::last_patient_bolus,now]] = I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[patient_bolus_checker::bolus_allowed,now]] = true
      or I[[patient_bolus_checker::bolus_allowed,now]] = false)
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
      and (patient_button_request@now and
      PATIENT_REQUEST_NOT_TOO_SOON(I[[patient_bolus_checker::last_patient_bolus,now]])
      and seconds(now) - realOf(I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
      seconds(I[[patient_bolus_checker::last_patient_bolus,now]])))
    implies
    ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true and
      PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
      seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AXIOM_LPB, the patient_button_request assumption, and MTBB ghost = port value = package ghost
  obtain ⟨hlpb, hpbr, hmtbb, -, -, hmv, -, -, -, hev, hprnts, hle⟩ := hP
  rw [dsl_and, dsl_and]
  refine ⟨hpbr hev, ?_, ?_⟩
  · rw [← hlpb]; exact hprnts
  · rw [← hlpb, ← hmv, ← hmtbb]; exact hle

/-- PCA_Function.i: <<M(operation_subsystem.operation_process.operation_threads.rate_controller.bolus_refused)>> -> <<M(gui_subsystem.control_panel.ui_process.ui_thread.bolus_refused)>> for connection o_g_11: operation_subsystem.operation_process.operation_threads.rate_controller.bolus_refused to gui_subsystem.control_panel.ui_process.ui_thread.bolus_refused

`P implies Q` at every instant `now`.

```
P [472] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
               and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
               and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
               realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))) >>
S [123] ->
Q [96] << not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
              realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
              realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]])) >>
``` -/
theorem o_g_11 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_g_11 : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
      realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))))
    implies
    (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
      realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]])))) >>) := by
  po_last

/-- operation_subsystem.operation_process.operation_threads.prescription_checker.confirm_soft_limit_exception

`P implies Q` at every instant `now`.

```
P [57] << (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
          and (patient_request_too_soon@now implies
              ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true
              and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
              and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
              seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]))))
          and
              (bolus_refused@now
              implies (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
              realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
              realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))))
          and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
          and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true) >>
S [123] ->
Q [1902] << I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true >>
``` -/
theorem o_g_21 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_g_21 : bolus_refused,patient_request_not_too_soon,patient_request_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (patient_request_too_soon@now implies ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true
      and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
      seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])))) and
      (bolus_refused@now implies (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
      realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
    implies
    (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true)) >>) := by
  po_last

/-- operation_subsystem.operation_process.operation_threads.prescription_checker.reject_soft_limit_exception

`P implies Q` at every instant `now`.

```
P [66] << (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
          and (patient_request_too_soon@now implies
              ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true
              and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
              and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
              seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]))))
          and
              (bolus_refused@now
              implies (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
              realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
              and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
              realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))))
          and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
          and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
S [123] ->
Q [1907] << I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false >>
``` -/
theorem o_g_23 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_g_23 : bolus_refused,patient_request_not_too_soon,patient_request_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (patient_request_too_soon@now implies ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true
      and PATIENT_REQUEST_NOT_TOO_SOON(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and seconds(now) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) <=
      seconds(I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])))) and
      (bolus_refused@now implies (not (realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) > 0
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) >=
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])
      and realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) <=
      realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]))))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
    implies
    (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false)) >>) := by
  po_last

/-- value(operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate)>> -> <<o_s = value(safety_subsystem.from_operation.infusion_flow_rate)>> for connection o_s: operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate to safety_subsystem.from_operation.infusion_flow_rate

`P implies Q` at every instant `now`.

```
Values: o_s
P [407] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (o_s = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
               or I[[rate_controller::la,now]] = LastAction::StopButton
               or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
               else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
               or I[[rate_controller::la,now]] = LastAction::KVOalarm
               or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
               then realOf(I[[iPCA_Properties::KVO_Rate,now]])
               else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
               then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
               or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
               then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
               then realOf(I[[iPCA_Properties::Prime_Rate,now]])
               else realOf(I[[rate_controller::BASAL_RATE,now]]))) >>
S [125] ->
Q [650] << o_s = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
               then realOf(I[[iPCA_Properties::KVO_Rate,now]])
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
               then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
               then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
               then realOf(I[[iPCA_Properties::Prime_Rate,now]])
               else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])) >>
``` -/
theorem o_s_1_value (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_s_1_value : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (o_s = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]]))))
    implies
    (o_s = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AXIOM_LA, the duration's ghost, and the Rx thread ghosts = port values = package ghosts
  obtain ⟨hla, hsd, -, -, -, hpb, -, hbr, hvt, -, -, -, -, -, hpbv, hbrv, hvtv, -, -, -, -, -, ho⟩ := hP
  rw [← hla, ← hsd, ← hpbv, ← hbrv, ← hvtv, ← hpb, ← hbr, ← hvt]; exact ho

/-- <<M(operation_subsystem.operation_process.operation_threads.patient_bolus_checker.bolus_withheld)>> -> <<M(safety_subsystem.from_operation.bolus_withheld)>> for connection o_s_6: operation_subsystem.operation_process.operation_threads.patient_bolus_checker.bolus_withheld to safety_subsystem.from_operation.bolus_withheld

`P implies Q` at every instant `now`.

```
P [2425] << (I[[patient_bolus_checker::last_patient_bolus,now]] =
                I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
            and (patient_button_request@now implies
                (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[minimum_time_between_bolus::itm::value,now]])
            and (I[[patient_bolus_checker::bolus_allowed,now]] = true
                or I[[patient_bolus_checker::bolus_allowed,now]] = false)
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
            and (realOf(I[[vtbi::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
            and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
            and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
            and (PATIENT_REQUEST_NOT_TOO_SOON(now)
                and (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>
S [125] ->
Q [657] << (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>
``` -/
theorem o_s_6 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) : holds (cond% << o_s_6 : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[patient_bolus_checker::last_patient_bolus,now]] = I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[patient_bolus_checker::bolus_allowed,now]] = true
      or I[[patient_bolus_checker::bolus_allowed,now]] = false)
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
      and (PATIENT_REQUEST_NOT_TOO_SOON(now) and (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
      realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) > realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
    implies
    ((realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) + realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) >>) := by
  po_last

/-- PCA_Function.i: <<o_s = value(operation_subsystem.operation_process.operation_threads.rate_controller.Pumping_Mode)>> -> <<o_s = value(safety_subsystem.from_operation.Pumping_Mode)>> for connection o_s: operation_subsystem.operation_process.operation_threads.rate_controller.Pumping_Mode to safety_subsystem.from_operation.Pumping_Mode

`P implies Q` at every instant `now`.

```
Values: o_s
P [412] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (o_s = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
               or I[[rate_controller::la,now]] = LastAction::StopButton
               or I[[rate_controller::la,now]] = LastAction::EndPriming) then PumpingMode::Off
               else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
               or I[[rate_controller::la,now]] = LastAction::KVOalarm
               or I[[rate_controller::la,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
               else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
               then PumpingMode::Patient_Bolus else if
               (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
               or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
               then PumpingMode::Clinician_Bolus else if
               (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
               else PumpingMode::Basal)) >>
S [125] ->
Q [663] << o_s = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
               then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::TooMuchJuice) then PumpingMode::KVO
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
               then PumpingMode::Patient_Bolus else if
               (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
               then PumpingMode::Clinician_Bolus else if
               (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
               then PumpingMode::Priming else PumpingMode::Basal) >>
``` -/
theorem o_s_9_value (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_s_9_value : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (o_s = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then PumpingMode::Off else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then PumpingMode::KVO else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then PumpingMode::Patient_Bolus else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)))
    implies
    (o_s = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AXIOM_LA:  la is LAST_ACTION_A
  obtain ⟨hla, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho⟩ := hP
  rw [← hla]; exact ho

/-- PCA_Function.i: <<M(operation_subsystem.operation_process.operation_threads.bolus_authorizer.long_pause)>> -> <<M(safety_subsystem.from_operation.long_pause)>> for connection o_s_17: operation_subsystem.operation_process.operation_threads.bolus_authorizer.long_pause to safety_subsystem.from_operation.long_pause

`P implies Q` at every instant `now`.

```
P [2602] << (TimedOut({authentication_pass},180.0,now)
                implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and (I[[pumping_mode::itm::value,now]] =
                (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
                or I[[Rate_Controller::la,now]] = LastAction::StopButton
                or I[[Rate_Controller::la,now]] = LastAction::EndPriming) then PumpingMode::Off
                else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
                or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
                or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
                or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
                else PumpingMode::Basal))
            and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>
S [125] ->
Q [671] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem o_s_17 : holds (cond% << o_s_17 : authentication_pass~Occurrence :
    ((TimedOut({authentication_pass},180.0,now) implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
      and (I[[pumping_mode::itm::value,now]] = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then PumpingMode::Off else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then PumpingMode::KVO else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then PumpingMode::Patient_Bolus else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)) and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>) := by
  po_last

/-- PCA_Function.i: <<M(operation_subsystem.operation_process.operation_threads.boss.long_pause)>> -> <<M(safety_subsystem.from_operation.long_pause)>> for connection o_s_18: operation_subsystem.operation_process.operation_threads.boss.long_pause to safety_subsystem.from_operation.long_pause

`P implies Q` at every instant `now`.

```
P [88] << (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
          and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
              implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
          and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true))
          and (low_reservoir@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
          and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
          and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>
S [125] ->
Q [671] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem o_s_18 :
    holds (cond% << o_s_18 : check_prescription,display_message,empty_reservoir,low_reservoir,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>) := by
  po_last

/-- PCA_Function.i: <<M(operation_subsystem.operation_process.operation_threads.reservoir_tracker.low_reservoir)>> -> <<M(safety_subsystem.from_operation.low_reservoir)>> for connection o_s_19: operation_subsystem.operation_process.operation_threads.reservoir_tracker.low_reservoir to safety_subsystem.from_operation.low_reservoir

`P implies Q` at every instant `now`.

```
P [2836] << ((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]])))
            and ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
            and (0 <= I[[reservoir_tracker::num_samples,now]])
            and (realOf(I[[upstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
            and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
            and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
            and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
            and (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) >>
S [125] ->
Q [674] << I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>
``` -/
theorem o_s_19 : holds (cond% << o_s_19 :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]))) and (0 <= I[[reservoir_tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
      and (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
    implies
    (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) >>) := by
  po_tauto

/-- PCA_Function.i: <<M(operation_subsystem.operation_process.operation_threads.reservoir_tracker.empty_reservoir)>> -> <<M(safety_subsystem.from_operation.empty_reservoir)>> for connection o_s_20: operation_subsystem.operation_process.operation_threads.reservoir_tracker.empty_reservoir to safety_subsystem.from_operation.empty_reservoir

`P implies Q` at every instant `now`.

```
P [2840] << ((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]])))
            and ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
            and (0 <= I[[reservoir_tracker::num_samples,now]])
            and (realOf(I[[upstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
            and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
            and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
            and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
            and (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>
S [125] ->
Q [677] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem o_s_20 : holds (cond% << o_s_20 :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]))) and (0 <= I[[reservoir_tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
      and (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>) := by
  po_tauto

/-- value(operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate)>> -> <<o_sa = value(sensors_actuators.pump.rate)>> for connection o_sa: operation_subsystem.operation_process.operation_threads.rate_controller.infusion_flow_rate to sensors_actuators.pump.rate

`P implies Q` at every instant `now`.

```
Values: o_sa
P [407] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (o_sa = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
               or I[[rate_controller::la,now]] = LastAction::StopButton
               or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
               else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
               or I[[rate_controller::la,now]] = LastAction::KVOalarm
               or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
               then realOf(I[[iPCA_Properties::KVO_Rate,now]])
               else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
               then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
               or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
               then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
               then realOf(I[[iPCA_Properties::Prime_Rate,now]])
               else realOf(I[[rate_controller::BASAL_RATE,now]]))) >>
S [127] ->
Q [203] << o_sa = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
               then realOf(I[[iPCA_Properties::KVO_Rate,now]])
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
               then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
               then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
               then realOf(I[[iPCA_Properties::Prime_Rate,now]])
               else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])) >>
``` -/
theorem o_sa_1_value (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << o_sa_1_value : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (o_sa = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]]))))
    implies
    (o_sa = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AXIOM_LA, the duration's ghost, and the Rx thread ghosts = port values = package ghosts
  obtain ⟨hla, hsd, -, -, -, hpb, -, hbr, hvt, -, -, -, -, -, hpbv, hbrv, hvtv, -, -, -, -, -, ho⟩ := hP
  rw [← hla, ← hsd, ← hpbv, ← hbrv, ← hvtv, ← hpb, ← hbr, ← hvt]; exact ho

/-- operation_subsystem.operation_process.operation_threads.patient_bolus_checker.patient_button_request

`P implies Q` at every instant `now`.

```
P [163] << I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true >>
S [127] ->
Q [2415] << I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true >>
``` -/
theorem o_sa_5 : holds (cond% << o_sa_5 :  :
    (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true)
    implies
    (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true) >>) := by
  po_last

/-- value(operation_subsystem.operation_process.operation_threads.reservoir_tracker.upstream_flow_rate)>> for connection o_sa: sensors_actuators.upstream.upstream_flow_rate to operation_subsystem.operation_process.operation_threads.reservoir_tracker.upstream_flow_rate

`P implies Q` at every instant `now`.

```
Values: o_sa
P [220] << o_sa = realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>
S [127] ->
Q [2831] << o_sa = realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]) >>
``` -/
theorem o_sa_7_value : holds (cond% << o_sa_7_value :  :
    (o_sa = realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))
    implies
    (o_sa = realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]])) >>) := by
  po_last

/-- PCA_Function.i: <<s_p = value(sensors_actuators.downstream.downstream_flow_rate)>> -> <<s_p = value(safety_subsystem.to_peripherals.downstream_flow_rate)>> for connection s_p: sensors_actuators.downstream.downstream_flow_rate to safety_subsystem.to_peripherals.downstream_flow_rate

`P implies Q` at every instant `now`.

```
Values: s_p
P [235] << s_p = realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>
S [135] ->
Q [476] << s_p = realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]) >>
``` -/
theorem s_p_3_value : holds (cond% << s_p_3_value :  :
    (s_p = realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))
    implies
    (s_p = realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]])) >>) := by
  po_last

/-- PCA_Function.i: <<s_p = value(sensors_actuators.from_safety.door_open)>> -> <<s_p = value(safety_subsystem.to_peripherals.door_open)>> for connection s_p: sensors_actuators.from_safety.door_open to safety_subsystem.to_peripherals.door_open

`P implies Q` at every instant `now`.

```
Values: s_p
P [502] << s_p = I[[iPCA_Assertions::DOOR_OPEN,now]] >>
S [135] ->
Q [484] << s_p = I[[iPCA_Assertions::DOOR_OPEN,now]] >>
``` -/
theorem s_p_7_value : holds (cond% << s_p_7_value :  :
    (s_p = I[[iPCA_Assertions::DOOR_OPEN,now]])
    implies
    (s_p = I[[iPCA_Assertions::DOOR_OPEN,now]]) >>) := by
  po_last

/-- PCA_Function.i: <<sa_c = value(safety_subsystem.alarm.alarm)>> -> <<sa_c = value(communication_subsystem.alarm.alarm)>> for connection sa_c: safety_subsystem.alarm.alarm to communication_subsystem.alarm.alarm

`P implies Q` at every instant `now`.

```
Values: sa_c
P [80] << sa_c = (if I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
              then AlarmType::Pump_Overheated else if
              (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
              then AlarmType::Defective_Battery else if
              (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])) then AlarmType::Low_Battery
              else if I[[iPCA_Assertions::POST_FAIL,now]] = true then AlarmType::POST_Failure
              else if I[[iPCA_Assertions::AIR_IN_LINE,now]] = true then AlarmType::Air_In_Line
              else if I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true
              then AlarmType::upstream_occlusion else if
              I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
              then AlarmType::downstream_occlusion
              else if I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true
              then AlarmType::Empty_Reservoir else if I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]]
              = true then AlarmType::basal_overinfusion
              else if I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true
              then AlarmType::bolus_overinfusion else if
              I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true
              then AlarmType::square_bolus_overinfusion
              else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]))
              then AlarmType::Power_Supply_Failure
              else if (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
              realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))
              then AlarmType::Alert_Stop_Start else if I[[iPCA_Assertions::DOOR_OPEN,now]] = true
              then AlarmType::Open_Door else AlarmType::No_Alarm) >>
S [137] ->
Q [95] << sa_c = (if I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
              then AlarmType::Pump_Overheated else if
              (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
              then AlarmType::Defective_Battery else if
              (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])) then AlarmType::Low_Battery
              else if I[[iPCA_Assertions::POST_FAIL,now]] = true then AlarmType::POST_Failure
              else if I[[iPCA_Assertions::AIR_IN_LINE,now]] = true then AlarmType::Air_In_Line
              else if I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true
              then AlarmType::upstream_occlusion else if
              I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
              then AlarmType::downstream_occlusion
              else if I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true
              then AlarmType::Empty_Reservoir else if I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]]
              = true then AlarmType::basal_overinfusion
              else if I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true
              then AlarmType::bolus_overinfusion else if
              I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true
              then AlarmType::square_bolus_overinfusion
              else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]))
              then AlarmType::Power_Supply_Failure
              else if (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
              realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))
              then AlarmType::Alert_Stop_Start else if I[[iPCA_Assertions::DOOR_OPEN,now]] = true
              then AlarmType::Open_Door else AlarmType::No_Alarm) >>
``` -/
theorem sa_c_1_value : holds (cond% << sa_c_1_value :  :
    (sa_c = (if I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true then AlarmType::Pump_Overheated
      else if (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])) then AlarmType::Defective_Battery
      else if (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])) then AlarmType::Low_Battery
      else if I[[iPCA_Assertions::POST_FAIL,now]] = true then AlarmType::POST_Failure
      else if I[[iPCA_Assertions::AIR_IN_LINE,now]] = true then AlarmType::Air_In_Line
      else if I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true then AlarmType::upstream_occlusion
      else if I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true then AlarmType::downstream_occlusion
      else if I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true then AlarmType::Empty_Reservoir
      else if I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true then AlarmType::basal_overinfusion
      else if I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true then AlarmType::bolus_overinfusion
      else if I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true then AlarmType::square_bolus_overinfusion
      else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]])) then AlarmType::Power_Supply_Failure
      else if (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) then AlarmType::Alert_Stop_Start
      else if I[[iPCA_Assertions::DOOR_OPEN,now]] = true then AlarmType::Open_Door else AlarmType::No_Alarm))
    implies
    (sa_c = (if I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true then AlarmType::Pump_Overheated
      else if (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])) then AlarmType::Defective_Battery
      else if (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])) then AlarmType::Low_Battery
      else if I[[iPCA_Assertions::POST_FAIL,now]] = true then AlarmType::POST_Failure
      else if I[[iPCA_Assertions::AIR_IN_LINE,now]] = true then AlarmType::Air_In_Line
      else if I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true then AlarmType::upstream_occlusion
      else if I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true then AlarmType::downstream_occlusion
      else if I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true then AlarmType::Empty_Reservoir
      else if I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true then AlarmType::basal_overinfusion
      else if I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true then AlarmType::bolus_overinfusion
      else if I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true then AlarmType::square_bolus_overinfusion
      else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]])) then AlarmType::Power_Supply_Failure
      else if (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) then AlarmType::Alert_Stop_Start
      else if I[[iPCA_Assertions::DOOR_OPEN,now]] = true then AlarmType::Open_Door else AlarmType::No_Alarm)) >>) := by
  po_last

/-- PCA_Function.i: <<sa_c = value(safety_subsystem.alarm.warning)>> -> <<sa_c = value(communication_subsystem.alarm.warning)>> for connection sa_c: safety_subsystem.alarm.warning to communication_subsystem.alarm.warning

`P implies Q` at every instant `now`.

```
Values: sa_c
P [85] << sa_c = (if I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true
              or I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true
              then WarningType::at_max_drug_per_hour
              else if I[[iPCA_Assertions::SOFT_LIMIT,now]] = true then WarningType::Soft_Limit
              else if I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true then WarningType::Low_Reservoir
              else if I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true
              then WarningType::basal_underinfusion
              else if I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true
              then WarningType::bolus_underinfusion
              else if I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true
              then WarningType::square_bolus_underinfusion
              else if I[[iPCA_Assertions::INPUT_NEEDED,now]] = true then WarningType::Input_Needed
              else if I[[iPCA_Assertions::LONG_PAUSE,now]] = true then WarningType::Long_Pause
              else if I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true
              then WarningType::drug_not_in_library
              else if I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true
              then WarningType::hard_limit_violated
              else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
              or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
              realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])) then WarningType::voltage_oor
              else if I[[iPCA_Assertions::PRIME_FAIL,now]] = true then WarningType::Priming_Failure
              else if (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
              then WarningType::Battery_Backup else if I[[iPCA_Assertions::SECURITY_FAULT,now]] =
              true then WarningType::Security_Fault else WarningType::No_Warning) >>
S [137] ->
Q [99] << sa_c = (if I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true
              or I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true
              then WarningType::at_max_drug_per_hour
              else if I[[iPCA_Assertions::SOFT_LIMIT,now]] = true then WarningType::Soft_Limit
              else if I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true then WarningType::Low_Reservoir
              else if I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true
              then WarningType::basal_underinfusion
              else if I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true
              then WarningType::bolus_underinfusion
              else if I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true
              then WarningType::square_bolus_underinfusion
              else if I[[iPCA_Assertions::INPUT_NEEDED,now]] = true then WarningType::Input_Needed
              else if I[[iPCA_Assertions::LONG_PAUSE,now]] = true then WarningType::Long_Pause
              else if I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true
              then WarningType::drug_not_in_library
              else if I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true
              then WarningType::hard_limit_violated
              else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
              realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
              or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
              realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])) then WarningType::voltage_oor
              else if I[[iPCA_Assertions::PRIME_FAIL,now]] = true then WarningType::Priming_Failure
              else if (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
              then WarningType::Battery_Backup else if I[[iPCA_Assertions::SECURITY_FAULT,now]] =
              true then WarningType::Security_Fault else WarningType::No_Warning) >>
``` -/
theorem sa_c_2_value : holds (cond% << sa_c_2_value :  :
    (sa_c = (if I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true or I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true
      then WarningType::at_max_drug_per_hour else if I[[iPCA_Assertions::SOFT_LIMIT,now]] = true
      then WarningType::Soft_Limit else if I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true
      then WarningType::Low_Reservoir else if I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true
      then WarningType::basal_underinfusion else if I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true
      then WarningType::bolus_underinfusion else if I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true
      then WarningType::square_bolus_underinfusion else if I[[iPCA_Assertions::INPUT_NEEDED,now]] = true
      then WarningType::Input_Needed else if I[[iPCA_Assertions::LONG_PAUSE,now]] = true then WarningType::Long_Pause
      else if I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true then WarningType::drug_not_in_library
      else if I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true then WarningType::hard_limit_violated
      else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))
      then WarningType::voltage_oor else if I[[iPCA_Assertions::PRIME_FAIL,now]] = true
      then WarningType::Priming_Failure else if (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
      then WarningType::Battery_Backup else if I[[iPCA_Assertions::SECURITY_FAULT,now]] = true
      then WarningType::Security_Fault else WarningType::No_Warning))
    implies
    (sa_c = (if I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true or I[[iPCA_Assertions::BOLUS_WITHHELD,now]] = true
      then WarningType::at_max_drug_per_hour else if I[[iPCA_Assertions::SOFT_LIMIT,now]] = true
      then WarningType::Soft_Limit else if I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true
      then WarningType::Low_Reservoir else if I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true
      then WarningType::basal_underinfusion else if I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true
      then WarningType::bolus_underinfusion else if I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true
      then WarningType::square_bolus_underinfusion else if I[[iPCA_Assertions::INPUT_NEEDED,now]] = true
      then WarningType::Input_Needed else if I[[iPCA_Assertions::LONG_PAUSE,now]] = true then WarningType::Long_Pause
      else if I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true then WarningType::drug_not_in_library
      else if I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true then WarningType::hard_limit_violated
      else if (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))
      then WarningType::voltage_oor else if I[[iPCA_Assertions::PRIME_FAIL,now]] = true
      then WarningType::Priming_Failure else if (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
      then WarningType::Battery_Backup else if I[[iPCA_Assertions::SECURITY_FAULT,now]] = true
      then WarningType::Security_Fault else WarningType::No_Warning)) >>) := by
  po_last

/-- PCA_Function.i: <<M(security_subsystem.crypto_control.security_fault)>> -> <<M(safety_subsystem.alarm_process.alarm_thr.security_fault)>> for connection sec_s: security_subsystem.crypto_control.security_fault to safety_subsystem.alarm_process.alarm_thr.security_fault

`P implies Q` at every instant `now`.

```
P [871] << I[[iPCA_Assertions::SECURITY_FAULT,now]] = true >>
S [149] ->
Q [627] << I[[iPCA_Assertions::SECURITY_FAULT,now]] = true >>
``` -/
theorem sec_s : holds (cond% << sec_s :  :
    (I[[iPCA_Assertions::SECURITY_FAULT,now]] = true)
    implies
    (I[[iPCA_Assertions::SECURITY_FAULT,now]] = true) >>) := by
  po_last

/-- PCA_Function.i: <<M(safety_subsystem.alarm_process.alarm_thr.stop_pumping_completely)>> -> <<M(sensors_actuators.pump.halt)>> for connection ha_1: safety_subsystem.alarm_process.alarm_thr.stop_pumping_completely to sensors_actuators.pump.halt

`P implies Q` at every instant `now`.

```
P [491] << (max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
           and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] =
               true))
           and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
           and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
           and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
           and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] =
               true))
           and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] =
               true))
           and (bubble@now implies (I[[iPCA_Assertions::AIR_IN_LINE,now]] = true))
           and (door_opened@now implies (I[[iPCA_Assertions::DOOR_OPEN,now]] = true))
           and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
           and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true))
           and (drug_not_in_library@now implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] =
               true))
           and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
           and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]])
               < realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]))))
           and (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
               or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
               realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
           and (supply_failure@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]))))
           and (battery_backup@now implies ((realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) >
               0)))
           and (no_power@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
               and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
               or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
               realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
           and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] =
               true))
           and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] =
               true))
           and (square_bolus_overinfusion@now implies
               (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
           and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] =
               true))
           and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] =
               true))
           and (square_bolus_underinfusion@now implies
               (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
           and (bolus_withheld@now implies ((realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (security_fault@now implies (I[[iPCA_Assertions::SECURITY_FAULT,now]] = true))
           and (long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true))
           and (alert_stop_start@now implies ((seconds(now) -
               realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
               realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))))
           and (I[[alarm_thr::issued_max_dose,now]] = true
               or I[[alarm_thr::issued_max_dose,now]] = false)
           and (I[[alarm_thr::issued_defective_battery,now]] = true
               or I[[alarm_thr::issued_defective_battery,now]] = false)
           and (I[[alarm_thr::issued_low_battery,now]] = true
               or I[[alarm_thr::issued_low_battery,now]] = false)
           and (I[[alarm_thr::issued_voltage_oor,now]] = true
               or I[[alarm_thr::issued_voltage_oor,now]] = false)
           and (I[[alarm_thr::issued_supply_failure,now]] = true
               or I[[alarm_thr::issued_supply_failure,now]] = false)
           and (I[[alarm_thr::issued_battery_backup,now]] = true
               or I[[alarm_thr::issued_battery_backup,now]] = false)
           and (I[[alarm_thr::issued_basal_over,now]] = true
               or I[[alarm_thr::issued_basal_over,now]] = false)
           and (I[[alarm_thr::issued_bolus_over,now]] = true
               or I[[alarm_thr::issued_bolus_over,now]] = false)
           and (I[[alarm_thr::issued_square_bolus_over,now]] = true
               or I[[alarm_thr::issued_square_bolus_over,now]] = false)
           and (I[[alarm_thr::issued_basal_under,now]] = true
               or I[[alarm_thr::issued_basal_under,now]] = false)
           and (I[[alarm_thr::issued_bolus_under,now]] = true
               or I[[alarm_thr::issued_bolus_under,now]] = false)
           and (I[[alarm_thr::issued_square_bolus_under,now]] = true
               or I[[alarm_thr::issued_square_bolus_under,now]] = false)
           and (I[[pumping_mode::itm::value,now]] =
               (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
               then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
               LastAction::TooMuchJuice) then PumpingMode::KVO
               else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
               then PumpingMode::Patient_Bolus else if
               (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
               or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
               then PumpingMode::Clinician_Bolus else if
               (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
               then PumpingMode::Priming else PumpingMode::Basal))
           and (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
               or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
               and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
               or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
               realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
               or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
               realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))
               or I[[iPCA_Assertions::TM_FAIL,now]] = true
               or I[[iPCA_Assertions::RAM_FAIL,now]] = true
               or I[[iPCA_Assertions::ROM_FAIL,now]] = true
               or I[[iPCA_Assertions::CPU_FAIL,now]] = true
               or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
               or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>
S [57] ->
Q [207] << (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
               or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
               and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
               or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
               realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
               or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
               realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))
               or I[[iPCA_Assertions::TM_FAIL,now]] = true
               or I[[iPCA_Assertions::RAM_FAIL,now]] = true
               or I[[iPCA_Assertions::ROM_FAIL,now]] = true
               or I[[iPCA_Assertions::CPU_FAIL,now]] = true
               or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
               or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>
``` -/
theorem ha_1 :
    holds (cond% << ha_1 : alert_stop_start,basal_overinfusion,basal_underinfusion,battery_backup,bolus_overinfusion,bolus_underinfusion,bolus_withheld,bubble,cp_reset_alarm,defective_btty,door_opened,downstream_occlusion,drug_not_in_library,empty_res,hard_limit_violation,long_pause,low_battery_warning,low_res,max_dose_warning,no_power,priming_failure,pump_hpt,security_fault,square_bolus_overinfusion,square_bolus_underinfusion,supply_failure,upstream_occlusion,voltage_oor~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (bubble@now implies (I[[iPCA_Assertions::AIR_IN_LINE,now]] = true))
      and (door_opened@now implies (I[[iPCA_Assertions::DOOR_OPEN,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (supply_failure@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]))))
      and (battery_backup@now implies ((realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)))
      and (no_power@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
      and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (bolus_withheld@now implies ((realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
      realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) > realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
      and (security_fault@now implies (I[[iPCA_Assertions::SECURITY_FAULT,now]] = true))
      and (long_pause@now implies (I[[iPCA_Assertions::LONG_PAUSE,now]] = true))
      and (alert_stop_start@now implies ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))))
      and (I[[alarm_thr::issued_max_dose,now]] = true or I[[alarm_thr::issued_max_dose,now]] = false)
      and (I[[alarm_thr::issued_defective_battery,now]] = true or I[[alarm_thr::issued_defective_battery,now]] = false)
      and (I[[alarm_thr::issued_low_battery,now]] = true or I[[alarm_thr::issued_low_battery,now]] = false)
      and (I[[alarm_thr::issued_voltage_oor,now]] = true or I[[alarm_thr::issued_voltage_oor,now]] = false)
      and (I[[alarm_thr::issued_supply_failure,now]] = true or I[[alarm_thr::issued_supply_failure,now]] = false)
      and (I[[alarm_thr::issued_battery_backup,now]] = true or I[[alarm_thr::issued_battery_backup,now]] = false)
      and (I[[alarm_thr::issued_basal_over,now]] = true or I[[alarm_thr::issued_basal_over,now]] = false)
      and (I[[alarm_thr::issued_bolus_over,now]] = true or I[[alarm_thr::issued_bolus_over,now]] = false)
      and (I[[alarm_thr::issued_square_bolus_over,now]] = true or I[[alarm_thr::issued_square_bolus_over,now]] = false)
      and (I[[alarm_thr::issued_basal_under,now]] = true or I[[alarm_thr::issued_basal_under,now]] = false)
      and (I[[alarm_thr::issued_bolus_under,now]] = true or I[[alarm_thr::issued_bolus_under,now]] = false)
      and (I[[alarm_thr::issued_square_bolus_under,now]] = true
      or I[[alarm_thr::issued_square_bolus_under,now]] = false)
      and (I[[pumping_mode::itm::value,now]] = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)) and (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
      or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
      and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
      or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
    implies
    ((I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
      and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
      or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  po_last

/-- PCA_Function.i: <<M(safety_subsystem.error_detect.halt)>> -> <<M(sensors_actuators.pump.halt)>> for connection ha_2: safety_subsystem.error_detect.halt to sensors_actuators.pump.halt

`P implies Q` at every instant `now`.

```
P [265] << I[[iPCA_Assertions::TM_FAIL,now]] = true or I[[iPCA_Assertions::RAM_FAIL,now]] = true
               or I[[iPCA_Assertions::ROM_FAIL,now]] = true
               or I[[iPCA_Assertions::CPU_FAIL,now]] = true >>
S [57] ->
Q [207] << (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true
               or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
               and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
               realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
               or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
               realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
               or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
               realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))
               or I[[iPCA_Assertions::TM_FAIL,now]] = true
               or I[[iPCA_Assertions::RAM_FAIL,now]] = true
               or I[[iPCA_Assertions::ROM_FAIL,now]] = true
               or I[[iPCA_Assertions::CPU_FAIL,now]] = true
               or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
               or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
               or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>
``` -/
theorem ha_2 : holds (cond% << ha_2 :  :
    (I[[iPCA_Assertions::TM_FAIL,now]] = true or I[[iPCA_Assertions::RAM_FAIL,now]] = true
      or I[[iPCA_Assertions::ROM_FAIL,now]] = true or I[[iPCA_Assertions::CPU_FAIL,now]] = true)
    implies
    ((I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))
      and (realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]])
      or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) > realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]])))
      or (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  -- iPCA_Error_Detector.i's halt guaranty, a TM, RAM, ROM or CPU failure, each one of
  -- STOP_PUMP()'s disjuncts (the 4th to 7th)
  simp only [holds, id, dsl_or]; intros; rename_i hP
  rcases hP with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

end SYS_0.PCA_Function.i

namespace SYS_0.Operation_Process.i

/-- Operation_Process.i: <<gdr = value(operation_threads.prescription_checker.get_drug_record)>> -> <<gdr = value(drug_library.get_drug_record)>> for connection gdr: operation_threads.prescription_checker.get_drug_record to drug_library.get_drug_record

`P implies Q` at every instant `now`.

```
Values: gdr
P [1882] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (gdr = I[[iPCA_Assertions::DRUG_CODE,now]]) >>
S [537] ->
Q [84] << gdr = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem gdr_value :
    holds (cond% << gdr_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (gdr = I[[iPCA_Assertions::DRUG_CODE,now]]))
    implies
    (gdr = I[[iPCA_Assertions::DRUG_CODE,now]]) >>) := by
  po_last

/-- Operation_Process.i: <<M(drug_library.the_drug_record)>> -> <<M(operation_threads.prescription_checker.the_drug_record)>> for connection tdr: drug_library.the_drug_record to operation_threads.prescription_checker.the_drug_record

`P implies Q` at every instant `now`.

```
P [89] << ((I[[drug_library::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
              implies (forall j~Nat are
                         I[[drug_library::dl::records::code,now]]#(j) =
                             I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
          and (0 <= I[[drug_library::dc,now]])
          and (0 <= I[[drug_library::k,now]])
          and (load_drug_library@now implies (I[[load_drug_library::itm::value,now]] =
              I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
          and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] =
              I[[iPCA_Assertions::DRUG_CODE,now]]))
          and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500)
          and (I[[tdr::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>
S [539] ->
Q [1887] << I[[tdr::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem tdr : holds (cond% << tdr : get_drug_record,load_drug_library~Occurrence :
    (((I[[drug_library::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[drug_library::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j))) and (0 <= I[[drug_library::dc,now]])
      and (0 <= I[[drug_library::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500) and
      (I[[tdr::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
    implies
    (I[[tdr::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>) := by
  po_last

/-- Operation_Process.i: <<M(drug_library.no_drug_found)>> -> <<M(operation_threads.prescription_checker.drug_not_in_library)>> for connection ndf_2: drug_library.no_drug_found to operation_threads.prescription_checker.drug_not_in_library

`P implies Q` at every instant `now`.

```
P [95] << ((I[[drug_library::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
              implies (forall j~Nat are
                         I[[drug_library::dl::records::code,now]]#(j) =
                             I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
          and (0 <= I[[drug_library::dc,now]])
          and (0 <= I[[drug_library::k,now]])
          and (load_drug_library@now implies (I[[load_drug_library::itm::value,now]] =
              I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
          and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] =
              I[[iPCA_Assertions::DRUG_CODE,now]]))
          and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500)
          and (not (exists j~Nat that
                      j < ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]])))
                          and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                          I[[iPCA_Assertions::DRUG_CODE,now]])) >>
S [541] ->
Q [1893] << (not (exists j~Nat that
                    j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                        and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                        I[[iPCA_Assertions::DRUG_CODE,now]])) >>
``` -/
theorem ndf_2 : holds (cond% << ndf_2 : get_drug_record,load_drug_library~Occurrence :
    (((I[[drug_library::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[drug_library::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j))) and (0 <= I[[drug_library::dc,now]])
      and (0 <= I[[drug_library::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500) and
      (not (exists j~Nat that j < ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]])))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
    implies
    ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))) >>) := by
  po_last

/-- Operation_Process.i: <<le = value(operation_threads.boss.log_event)>> -> <<le = value(event_logger.log_event)>> for connection le: operation_threads.boss.log_event to event_logger.log_event

`P implies Q` at every instant `now`.

```
Values: le
P [77] << (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
          and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
              implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
          and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true))
          and (low_reservoir@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
          and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
          and (le = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]) >>
S [548] ->
Q [1232] << le = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>
``` -/
theorem le_value :
    holds (cond% << le_value : check_prescription,display_message,empty_reservoir,low_reservoir,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (le = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]))
    implies
    (le = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]) >>) := by
  -- Boss_Thread's log_event guarantees the new event record
  po_last

end SYS_0.Operation_Process.i

namespace SYS_0.Operation_Thread_Group.i

/-- Operation_Thread_Group.i: <<M(boss.begin_infusion)>> -> <<M(rate_controller.begin_infusion)>> for connection bi: boss.begin_infusion to rate_controller.begin_infusion

`P implies Q` at every instant `now`.

```
P [65] << (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
          and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
              implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
          and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true))
          and (low_reservoir@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
          and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
          and (I[[iPCA_Assertions::RxOKAY,now]] = true) >>
S [889] ->
Q [419] << (I[[iPCA_Assertions::RxOKAY,now]] = true) >>
``` -/
theorem bi :
    holds (cond% << bi : check_prescription,display_message,empty_reservoir,low_reservoir,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (I[[iPCA_Assertions::RxOKAY,now]] = true))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(patient_bolus_checker.patient_request_not_too_soon)>> -> <<M(rate_controller.patient_request_not_too_soon)>> for connection rcprnts: patient_bolus_checker.patient_request_not_too_soon to rate_controller.patient_request_not_too_soon

`P implies Q` at every instant `now`.

```
P [2420] << (I[[patient_bolus_checker::last_patient_bolus,now]] =
                I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
            and (patient_button_request@now implies
                (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[minimum_time_between_bolus::itm::value,now]])
            and (I[[patient_bolus_checker::bolus_allowed,now]] = true
                or I[[patient_bolus_checker::bolus_allowed,now]] = false)
            and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
            and (realOf(I[[vtbi::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
            and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
            and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
            and (PATIENT_REQUEST_NOT_TOO_SOON(now)
                and not (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
                realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>
S [900] ->
Q [457] << PATIENT_REQUEST_NOT_TOO_SOON(now) >>
``` -/
theorem rcprnts (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rcprnts : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[patient_bolus_checker::last_patient_bolus,now]] = I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[patient_bolus_checker::bolus_allowed,now]] = true
      or I[[patient_bolus_checker::bolus_allowed,now]] = false)
      and (I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[patient_bolus_checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]))
      and (PATIENT_REQUEST_NOT_TOO_SOON(now) and not (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) +
      realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) > realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
    implies
    (PATIENT_REQUEST_NOT_TOO_SOON(now))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.2.2.2.2.2.2.2.2.1

/-- Operation_Thread_Group.i: <<bapm = value(rate_controller.Pumping_Mode)>> -> <<bapm = value(bolus_authorizer.pumping_mode)>> for connection bapm: rate_controller.Pumping_Mode to bolus_authorizer.pumping_mode

`P implies Q` at every instant `now`.

```
Values: bapm
P [412] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (bapm = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
               or I[[rate_controller::la,now]] = LastAction::StopButton
               or I[[rate_controller::la,now]] = LastAction::EndPriming) then PumpingMode::Off
               else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
               or I[[rate_controller::la,now]] = LastAction::KVOalarm
               or I[[rate_controller::la,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
               else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
               then PumpingMode::Patient_Bolus else if
               (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
               or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
               then PumpingMode::Clinician_Bolus else if
               (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
               else PumpingMode::Basal)) >>
S [931] ->
Q [2589] << bapm = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
                or I[[rate_controller::la,now]] = LastAction::StopButton
                or I[[rate_controller::la,now]] = LastAction::EndPriming) then PumpingMode::Off
                else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
                or I[[rate_controller::la,now]] = LastAction::KVOalarm
                or I[[rate_controller::la,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
                or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
                else PumpingMode::Basal) >>
``` -/
theorem bapm_value (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << bapm_value : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (bapm = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then PumpingMode::Off else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then PumpingMode::KVO else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then PumpingMode::Patient_Bolus else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)))
    implies
    (bapm = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then PumpingMode::Off else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then PumpingMode::KVO else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then PumpingMode::Patient_Bolus else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(boss.long_pause)>> -> <<M(reauthenticator.long_pause)>> for connection relp: boss.long_pause to reauthenticator.long_pause

`P implies Q` at every instant `now`.

```
P [88] << (I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
          and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
              implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
          and (prescription_okay@now implies (I[[iPCA_Assertions::RxOKAY,now]] = true))
          and (low_reservoir@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
          and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
          and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>
S [946] ->
Q [3080] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
``` -/
theorem relp :
    holds (cond% << relp : check_prescription,display_message,empty_reservoir,low_reservoir,prescription_okay~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (I[[iPCA_Assertions::LONG_PAUSE,now]] = true))
    implies
    (I[[iPCA_Assertions::LONG_PAUSE,now]] = true) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(reservoir_tracker.low_reservoir)>> -> <<M(boss.low_reservoir)>> for connection blr: reservoir_tracker.low_reservoir to boss.low_reservoir

`P implies Q` at every instant `now`.

```
P [2836] << ((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]])))
            and ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
            and (0 <= I[[reservoir_tracker::num_samples,now]])
            and (realOf(I[[upstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
            and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
            and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
            and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
            and (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) >>
S [965] ->
Q [101] << I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>
``` -/
theorem blr : holds (cond% << blr :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]))) and (0 <= I[[reservoir_tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
      and (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
    implies
    (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(reservoir_tracker.empty_reservoir)>> -> <<M(boss.empty_reservoir)>> for connection ber: reservoir_tracker.empty_reservoir to boss.empty_reservoir

`P implies Q` at every instant `now`.

```
P [2840] << ((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]])))
            and ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)
                iff (realOf(I[[reservoir_tracker::volume,now]]) <
                realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
            and (0 <= I[[reservoir_tracker::num_samples,now]])
            and (realOf(I[[upstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
            and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
            and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
            and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
            and (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>
S [966] ->
Q [105] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem ber : holds (cond% << ber :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[reservoir_tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]))) and (0 <= I[[reservoir_tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005)
      and (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(max_drug_watcher.at_max_drug_per_hour)>> -> <<M(rate_controller.at_max_drug_per_hour)>> for connection pom: max_drug_watcher.at_max_drug_per_hour to rate_controller.at_max_drug_per_hour

`P implies Q` at every instant `now`.

```
P [32] << (realOf(I[[infusion_flow_rate::itm::value,now]]) =
              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
          and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
              (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
          and (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) =
              realOf(I[[max_drug_watcher::total,now]]))
          and (0 <= I[[max_drug_watcher::num_samples,now]])
          and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
              ((if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
              or I[[rate_controller::la,now]] = LastAction::StopButton
              or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
              else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
              or I[[rate_controller::la,now]] = LastAction::KVOalarm
              or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
              then realOf(I[[iPCA_Properties::KVO_Rate,now]])
              else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
              then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
              or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
              then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
              then realOf(I[[iPCA_Properties::Prime_Rate,now]])
              else realOf(I[[rate_controller::BASAL_RATE,now]])))^0)
          and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
              (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
          and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
          and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600)
          and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
              realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>
S [982] ->
Q [479] << (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>
``` -/
theorem pom : holds (cond% << pom :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[max_drug_watcher::total,now]]))
      and (0 <= I[[max_drug_watcher::num_samples,now]]) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]])))^0)
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600) and
      (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))
    implies
    ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<ifl = value(rate_controller.infusion_flow_rate)>> -> <<ifl = value(max_drug_watcher.infusion_flow_rate)>> for connection ifl: rate_controller.infusion_flow_rate to max_drug_watcher.infusion_flow_rate

`P implies Q` at every instant `now`.

```
Values: ifl
P [407] << (I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
           and (realOf(I[[rate_controller::square_duration,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
           and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
           and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
           and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 ..
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
               realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[patient_bolus_rate::itm::value,now]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[square_bolus_rate::itm::value,now]])
           and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
           and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
               I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] =
               I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
           and (I[[rate_controller::BASAL_RATE,now]] =
               I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
           and (I[[rate_controller::PRESCRIBED_VTBI,now]] =
               I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
           and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
           and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
           and (realOf(I[[basal_rate::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
           and (realOf(I[[vtbi::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
           and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
           and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
           and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
           and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
           and (ifl = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
               or I[[rate_controller::la,now]] = LastAction::StopButton
               or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
               else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
               or I[[rate_controller::la,now]] = LastAction::KVOalarm
               or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
               then realOf(I[[iPCA_Properties::KVO_Rate,now]])
               else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
               then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
               or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
               then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]]) <=
               realOf(I[[iPCA_Properties::Max_Rate,now]])
               then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[rate_controller::square_duration,now]]) +
               realOf(I[[rate_controller::BASAL_RATE,now]])
               else realOf(I[[iPCA_Properties::Max_Rate,now]]))
               else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
               then realOf(I[[iPCA_Properties::Prime_Rate,now]])
               else realOf(I[[rate_controller::BASAL_RATE,now]]))) >>
S [989] ->
Q [45] << ifl = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
              or I[[rate_controller::la,now]] = LastAction::StopButton
              or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
              else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
              or I[[rate_controller::la,now]] = LastAction::KVOalarm
              or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
              then realOf(I[[iPCA_Properties::KVO_Rate,now]])
              else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
              then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
              or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
              then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
              then realOf(I[[iPCA_Properties::Prime_Rate,now]])
              else realOf(I[[rate_controller::BASAL_RATE,now]])) >>
``` -/
theorem ifl_value (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << ifl_value : at_max_drug_per_hour,begin_infusion,patient_request_not_too_soon~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))))
    implies
    (((I[[rate_controller::la,now]] = I[[iPCA_Assertions::LAST_ACTION_A,now]])
      and (realOf(I[[rate_controller::square_duration,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]))
      and (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[rate_controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[rate_controller::PATIENT_BOLUS_RATE,now]] =
      I[[rate_controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::SQUARE_BOLUS_RATE,now]] = I[[rate_controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[rate_controller::BASAL_RATE,now]] = I[[rate_controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[rate_controller::PRESCRIBED_VTBI,now]] = I[[rate_controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000))
      and (ifl = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]]))))
    implies
    (ifl = (if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<mdh = value(prescription_checker.max_drug_per_hour)>> -> <<mdh = value(max_drug_watcher.max_drug_per_hour)>> for connection mdh: prescription_checker.max_drug_per_hour to max_drug_watcher.max_drug_per_hour

`P implies Q` at every instant `now`.

```
Values: mdh
P [1874] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (mdh = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>
S [991] ->
Q [49] << mdh = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>
``` -/
theorem mdh_value :
    holds (cond% << mdh_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (mdh = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))
    implies
    (mdh = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<pbr = value(prescription_checker.patient_bolus_rate)>> -> <<pbr = value(rate_controller.patient_bolus_rate)>> for connection pbr: prescription_checker.patient_bolus_rate to rate_controller.patient_bolus_rate

`P implies Q` at every instant `now`.

```
Values: pbr
P [1858] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (pbr = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])) >>
S [995] ->
Q [432] << pbr = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>
``` -/
theorem pbr_value :
    holds (cond% << pbr_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (pbr = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])))
    implies
    (pbr = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<sbr = value(prescription_checker.square_bolus_rate)>> -> <<sbr = value(rate_controller.square_bolus_rate)>> for connection sbr: prescription_checker.square_bolus_rate to rate_controller.square_bolus_rate

`P implies Q` at every instant `now`.

```
Values: sbr
P [1853] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (sbr = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])) >>
S [997] ->
Q [428] << sbr = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>
``` -/
theorem sbr_value :
    holds (cond% << sbr_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (sbr = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])))
    implies
    (sbr = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<bar = value(prescription_checker.basal_rate)>> -> <<bar = value(rate_controller.basal_rate)>> for connection bar: prescription_checker.basal_rate to rate_controller.basal_rate

`P implies Q` at every instant `now`.

```
Values: bar
P [1863] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (bar = realOf(I[[iPCA_Assertions::BASAL_RATE,now]])) >>
S [999] ->
Q [436] << bar = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) >>
``` -/
theorem bar_value :
    holds (cond% << bar_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (bar = realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))
    implies
    (bar = realOf(I[[iPCA_Assertions::BASAL_RATE,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<vtb = value(prescription_checker.vtbi)>> -> <<vtb = value(rate_controller.vtbi)>> for connection vtb: prescription_checker.vtbi to rate_controller.vtbi

`P implies Q` at every instant `now`.

```
Values: vtb
P [1848] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (vtb = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>
S [1001] ->
Q [440] << vtb = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>
``` -/
theorem vtb_value :
    holds (cond% << vtb_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (vtb = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])))
    implies
    (vtb = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<mtbr = value(prescription_checker.minimum_time_between_bolus)>> -> <<mtbr = value(rate_controller.minimum_time_between_bolus)>> for connection mtbr: prescription_checker.minimum_time_between_bolus to rate_controller.minimum_time_between_bolus

`P implies Q` at every instant `now`.

```
Values: mtbr
P [1868] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (mtbr = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>
S [1002] ->
Q [445] << mtbr = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
``` -/
theorem mtbr_value :
    holds (cond% << mtbr_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (mtbr = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (mtbr = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<mtbb = value(prescription_checker.minimum_time_between_bolus)>> -> <<mtbb = value(patient_bolus_checker.minimum_time_between_bolus)>> for connection mtbb: prescription_checker.minimum_time_between_bolus to patient_bolus_checker.minimum_time_between_bolus

`P implies Q` at every instant `now`.

```
Values: mtbb
P [1868] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (mtbb = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>
S [1005] ->
Q [2396] << mtbb = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
``` -/
theorem mtbb_value :
    holds (cond% << mtbb_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (mtbb = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (mtbb = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<pvt = value(prescription_checker.vtbi)>> -> <<pvt = value(patient_bolus_checker.vtbi)>> for connection pvt: prescription_checker.vtbi to patient_bolus_checker.vtbi

`P implies Q` at every instant `now`.

```
Values: pvt
P [1848] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (pvt = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>
S [1007] ->
Q [2401] << pvt = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>
``` -/
theorem pvt_value :
    holds (cond% << pvt_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (pvt = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])))
    implies
    (pvt = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<pmd = value(prescription_checker.max_drug_per_hour)>> -> <<pmd = value(patient_bolus_checker.max_drug_per_hour)>> for connection pmd: prescription_checker.max_drug_per_hour to patient_bolus_checker.max_drug_per_hour

`P implies Q` at every instant `now`.

```
Values: pmd
P [1874] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (pmd = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>
S [1009] ->
Q [2406] << pmd = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>
``` -/
theorem pmd_value :
    holds (cond% << pmd_value : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (pmd = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))
    implies
    (pmd = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<dlh = value(max_drug_watcher.drug_in_last_hour)>> -> <<dlh = value(patient_bolus_checker.drug_in_last_hour)>> for connection dlh: max_drug_watcher.drug_in_last_hour to patient_bolus_checker.drug_in_last_hour

`P implies Q` at every instant `now`.

```
Values: dlh
P [36] << (realOf(I[[infusion_flow_rate::itm::value,now]]) =
              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
          and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
              (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
          and (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) =
              realOf(I[[max_drug_watcher::total,now]]))
          and (0 <= I[[max_drug_watcher::num_samples,now]])
          and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
              ((if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
              or I[[rate_controller::la,now]] = LastAction::StopButton
              or I[[rate_controller::la,now]] = LastAction::EndPriming) then 0
              else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
              or I[[rate_controller::la,now]] = LastAction::KVOalarm
              or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
              then realOf(I[[iPCA_Properties::KVO_Rate,now]])
              else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
              then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
              or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
              then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]]) <=
              realOf(I[[iPCA_Properties::Max_Rate,now]])
              then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) /
              realOf(I[[rate_controller::square_duration,now]]) +
              realOf(I[[rate_controller::BASAL_RATE,now]])
              else realOf(I[[iPCA_Properties::Max_Rate,now]]))
              else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
              then realOf(I[[iPCA_Properties::Prime_Rate,now]])
              else realOf(I[[rate_controller::BASAL_RATE,now]])))^0)
          and (realOf(I[[max_drug_per_hour::itm::value,now]]) =
              (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
          and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
          and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600)
          and (dlh = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])) >>
S [1012] ->
Q [2411] << dlh = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) >>
``` -/
theorem dlh_value : holds (cond% << dlh_value :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[max_drug_watcher::total,now]]))
      and (0 <= I[[max_drug_watcher::num_samples,now]]) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[rate_controller::la,now]] = LastAction::SafetyStopPump
      or I[[rate_controller::la,now]] = LastAction::StopButton or I[[rate_controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[rate_controller::la,now]] = LastAction::KVOcommand
      or I[[rate_controller::la,now]] = LastAction::KVOalarm or I[[rate_controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[rate_controller::la,now]] = LastAction::PatientButton)
      then (if realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) + realOf(I[[rate_controller::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[rate_controller::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartSquareBolus
      or I[[rate_controller::la,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[rate_controller::PRESCRIBED_VTBI,now]]) / realOf(I[[rate_controller::square_duration,now]]) +
      realOf(I[[rate_controller::BASAL_RATE,now]]) else realOf(I[[iPCA_Properties::Max_Rate,now]]))
      else if (I[[rate_controller::la,now]] = LastAction::StartPriming)
      then realOf(I[[iPCA_Properties::Prime_Rate,now]]) else realOf(I[[rate_controller::BASAL_RATE,now]])))^0)
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600) and
      (dlh = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])))
    implies
    (dlh = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])) >>) := by
  po_last

/-- Operation_Thread_Group.i: <<M(prescription_checker.prescription_okay)>> -> <<M(boss.prescription_okay)>> for connection rxok: prescription_checker.prescription_okay to boss.prescription_okay

`P implies Q` at every instant `now`.

```
P [1843] << ((I[[iPCA_Assertions::RxOKAY,now]] = true
                implies ((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
             realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
                and (((I[[prescription_checker::myRx::code,now]] =
                I[[prescription_checker::myDrugRecord::code,now]]
                and I[[prescription_checker::myRx::drug_name,now]] =
                I[[prescription_checker::myDrugRecord::name,now]]
                and I[[prescription_checker::myRx::concentration,now]] =
                I[[prescription_checker::myDrugRecord::concentration,now]])
                and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
                or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
                and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
                and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
              realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
                implies I[[iPCA_Assertions::RxOKAY,now]] = true))
            and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
                I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
                and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] =
                I[[prescription_checker::myRx::patient_bolus_rate,now]]
                and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] =
                I[[prescription_checker::myRx::max_drug_per_hour,now]]
                and I[[iPCA_Assertions::BASAL_RATE,now]] =
                I[[prescription_checker::myRx::basal_flow_rate,now]]
                and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] =
                I[[prescription_checker::myRx::vtbi,now]]
                and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
                I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
            and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
            and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]]))
            and (drug_not_in_library@now implies ((not (exists j~Nat that
                  j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
                      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                      I[[iPCA_Assertions::DRUG_CODE,now]]))))
            and (confirm_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
            and (reject_soft_limit_exception@now implies
                (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
            and (I[[iPCA_Assertions::RxOKAY,now]] = true) >>
S [1031] ->
Q [53] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem rxok :
    holds (cond% << rxok : confirm_soft_limit_exception,drug_not_in_library,reject_soft_limit_exception,the_drug_record~Occurrence :
    (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[prescription_checker::myRx::code,now]] =
      I[[prescription_checker::myDrugRecord::code,now]] and I[[prescription_checker::myRx::drug_name,now]] =
      I[[prescription_checker::myDrugRecord::name,now]] and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
      and (((I[[prescription_checker::myRx::code,now]] = I[[prescription_checker::myDrugRecord::code,now]]
      and I[[prescription_checker::myRx::drug_name,now]] = I[[prescription_checker::myDrugRecord::name,now]]
      and I[[prescription_checker::myRx::concentration,now]] =
      I[[prescription_checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[prescription_checker::myRx::vtbi,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::vtbi,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[prescription_checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[prescription_checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[prescription_checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[prescription_checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[prescription_checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[prescription_checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[prescription_checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[prescription_checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[prescription_checker::myRx::minimum_time_between_bolus,now]])
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]])
      and (I[[iPCA_Assertions::RxOKAY,now]] = true))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true) >>) := by
  po_last

end SYS_0.Operation_Thread_Group.i

namespace SYS_0.Power.i

/-- Power.i: <<bv = value(btty.Battery_Voltage)>> -> <<bv = value(pwr.Battery_Voltage)>> for connection bv: btty.Battery_Voltage to pwr.Battery_Voltage

`P implies Q` at every instant `now`.

```
Values: bv
P [116] << bv = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) >>
S [77] ->
Q [149] << bv = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) >>
``` -/
theorem bv_value : holds (cond% << bv_value :  :
    (bv = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
    implies
    (bv = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]])) >>) := by
  po_last

/-- Power.i: <<bc = value(btty.Battery_Current)>> -> <<bc = value(pwr.Battery_Current)>> for connection bc: btty.Battery_Current to pwr.Battery_Current

`P implies Q` at every instant `now`.

```
Values: bc
P [121] << bc = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) >>
S [78] ->
Q [154] << bc = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) >>
``` -/
theorem bc_value : holds (cond% << bc_value :  :
    (bc = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
    implies
    (bc = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]])) >>) := by
  po_last

/-- Power.i: <<psv = value(vcc.power_voltage)>> -> <<psv = value(pwr.Power_Voltage)>> for connection psv: vcc.power_voltage to pwr.Power_Voltage

`P implies Q` at every instant `now`.

```
Values: psv
P [351] << psv = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >>
S [80] ->
Q [188] << psv = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >>
``` -/
theorem psv_value : holds (cond% << psv_value :  :
    (psv = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
    implies
    (psv = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]])) >>) := by
  po_last

end SYS_0.Power.i

namespace SYS_0.iPCA_Safety.i

/-- iPCA_Safety.i: <<M(error_detect.illuminate)>> -> <<M(led.illuminate)>> for connection i: error_detect.illuminate to led.illuminate

`P implies Q` at every instant `now`.

```
P [215] << (I[[i::itm::value,now]] = true implies (exists t~Instant that
                 t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                     or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                     or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                     or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                     or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that
                           t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                               or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                               or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                               or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                               or I[[iPCA_Assertions::TM_FAIL,t]] = true))
                               implies I[[i::itm::value,now]] = true) >>
S [46] ->
Q [110] << (I[[i::itm::value,now]] = true implies (exists t~Instant that
                 t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                     or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                     or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                     or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                     or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that
                           t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
                               or I[[iPCA_Assertions::RAM_FAIL,t]] = true
                               or I[[iPCA_Assertions::ROM_FAIL,t]] = true
                               or I[[iPCA_Assertions::CPU_FAIL,t]] = true
                               or I[[iPCA_Assertions::TM_FAIL,t]] = true))
                               implies I[[i::itm::value,now]] = true) >>
``` -/
theorem i : holds (cond% << i :  :
    ((I[[i::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[i::itm::value,now]] = true))
    implies
    ((I[[i::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[i::itm::value,now]] = true)) >>) := by
  po_last

end SYS_0.iPCA_Safety.i

namespace SYS_0.PCA_Alarm_Process.i

/-- PCA_Alarm_Process.i: <<M(flow_rate.basal_overinfusion)>> -> <<M(alarm_thr.basal_overinfusion)>> for connection baso: flow_rate.basal_overinfusion to alarm_thr.basal_overinfusion

`P implies Q` at every instant `now`.

```
P [2204] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) >>
S [294] ->
Q [596] << I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true >>
``` -/
theorem baso : holds (cond% << baso :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(flow_rate.bolus_overinfusion)>> -> <<M(alarm_thr.bolus_overinfusion)>> for connection bolo: flow_rate.bolus_overinfusion to alarm_thr.bolus_overinfusion

`P implies Q` at every instant `now`.

```
P [2208] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true) >>
S [296] ->
Q [600] << I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true >>
``` -/
theorem bolo : holds (cond% << bolo :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(flow_rate.square_bolus_overinfusion)>> -> <<M(alarm_thr.square_bolus_overinfusion)>> for connection sbo: flow_rate.square_bolus_overinfusion to alarm_thr.square_bolus_overinfusion

`P implies Q` at every instant `now`.

```
P [2212] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true) >>
S [298] ->
Q [604] << I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true >>
``` -/
theorem sbo : holds (cond% << sbo :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(flow_rate.basal_underinfusion)>> -> <<M(alarm_thr.basal_underinfusion)>> for connection basu: flow_rate.basal_underinfusion to alarm_thr.basal_underinfusion

`P implies Q` at every instant `now`.

```
P [2216] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) >>
S [300] ->
Q [608] << I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true >>
``` -/
theorem basu : holds (cond% << basu :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(flow_rate.bolus_underinfusion)>> -> <<M(alarm_thr.bolus_underinfusion)>> for connection bolu: flow_rate.bolus_underinfusion to alarm_thr.bolus_underinfusion

`P implies Q` at every instant `now`.

```
P [2220] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) >>
S [302] ->
Q [612] << I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true >>
``` -/
theorem bolu : holds (cond% << bolu :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(flow_rate.square_bolus_underinfusion)>> -> <<M(alarm_thr.square_bolus_underinfusion)>> for connection sbu: flow_rate.square_bolus_underinfusion to alarm_thr.square_bolus_underinfusion

`P implies Q` at every instant `now`.

```
P [2224] << ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                    realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are
                      s < (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
                          implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                          I[[flow_rate::last_mode,now]]
                          and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                          realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
                                    implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                    realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                    + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                    or (((forall s~Nat are
                                            s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                + 1)
                                                implies
                                                ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                I[[flow_rate::last_mode,now]]
                                                and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                = realOf(I[[flow_rate::last_setting,now]]))))
                                                and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                * 2))))
            and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
                             implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                     ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) >
                                       realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) +
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                   + realOf(I[[flow_rate::last_setting,now]]) *
                                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 >
                                                   realOf(I[[flow_rate::last_setting,now]]) *
                                              valNat(I[[iPCA_Properties::Free_Flow_Factor,now]])))))
            and ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
                iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
                and (((forall s~Nat are
                         s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) +
                             2)) implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                             I[[flow_rate::last_mode,now]]
                             and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[flow_rate::last_setting,now]]))) and (forall s~Nat are
                                   s <
                                   ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]))
                                       + 2) implies
                                       (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) <
                                       realOf(I[[flow_rate::last_setting,now]]) -
                               (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                       + realOf(I[[flow_rate::last_setting,now]]) *
                              realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
                                       or (((forall s~Nat are
                                               s <
                                            (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]])
                                                   + 1)
                                                   implies
                                                   ((I[[flow_rate::MODE,now]])^(-(s + 0)) =
                                                   I[[flow_rate::last_mode,now]]
                                                   and
                                                   (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0))
                                                   = realOf(I[[flow_rate::last_setting,now]]))))
                                                   and (realOf(I[[flow_rate::MEASURED,now]]))^0 <=
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   and realOf(I[[flow_rate::last_setting,now]]) >
                                          realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
                                                   * 2))))
            and (0 <= realOf(I[[flow_rate::SETTING,now]]))
            and (I[[flow_rate::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
            and (I[[flow_rate::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
            and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
            and (0 <= I[[flow_rate::num_settled,now]])
            and (0 <= I[[flow_rate::num_over,now]])
            and (0 <= I[[flow_rate::num_under,now]])
            and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
            and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
            and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
            and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
                then realOf(I[[iPCA_Properties::KVO_Rate,now]])
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
                realOf(I[[iPCA_Properties::Max_Rate,now]])
                then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) +
                realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                else realOf(I[[iPCA_Properties::Max_Rate,now]]))
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then realOf(I[[iPCA_Properties::Prime_Rate,now]])
                else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0)
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) =
                (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
            and (I[[pumping_mode::itm::value,now]] =
                ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming)
                then PumpingMode::Off else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOcommand or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::KVOalarm or I[[iPCA_Assertions::LAST_ACTION_A,now]] =
                LastAction::TooMuchJuice) then PumpingMode::KVO
                else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton)
                then PumpingMode::Patient_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
                or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
                then PumpingMode::Clinician_Bolus else if
                (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming)
                then PumpingMode::Priming else PumpingMode::Basal))^0)
            and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
                (1 / 7200000000))
            and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
            and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
            and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200)
            and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
            and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
            and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
            and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
            and (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true) >>
S [304] ->
Q [616] << I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true >>
``` -/
theorem sbu : holds (cond% << sbu :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Basal and (((forall s~Nat are s <
      (((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[flow_rate::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 > realOf(I[[flow_rate::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[flow_rate::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2))
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]])))
      and (forall s~Nat are s < ((valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]])) + 2)
      implies (realOf(I[[flow_rate::MEASURED,now]]))^(-(s + 0)) < realOf(I[[flow_rate::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) + realOf(I[[flow_rate::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[flow_rate::MODE,now]])^(-(s + 0)) = I[[flow_rate::last_mode,now]]
      and (realOf(I[[flow_rate::SETTING,now]]))^(-(s + 0)) = realOf(I[[flow_rate::last_setting,now]]))))
      and (realOf(I[[flow_rate::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[flow_rate::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) * 2))))
      and (0 <= realOf(I[[flow_rate::SETTING,now]])) and (I[[flow_rate::MEASURED,now]] =
      I[[downstream_flow_rate::itm::value,now]]) and (I[[flow_rate::SETTING,now]] =
      I[[infusion_flow_rate::itm::value,now]]) and (I[[flow_rate::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[flow_rate::num_settled,now]]) and (0 <= I[[flow_rate::num_over,now]])
      and (0 <= I[[flow_rate::num_under,now]]) and (I[[flow_rate::MEASURED,now]] = (I[[flow_rate::MEASURED,now]])^0)
      and (I[[flow_rate::SETTING,now]] = (I[[flow_rate::SETTING,now]])^0)
      and (I[[flow_rate::MODE,now]] = (I[[flow_rate::MODE,now]])^0)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000)
      and (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
    implies
    (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true) >>) := by
  po_last

/-- PCA_Alarm_Process.i: <<M(sequences.alert_stop_start)>> -> <<M(alarm_thr.alert_stop_start)>> for connection sqs: sequences.alert_stop_start to alarm_thr.alert_stop_start

`P implies Q` at every instant `now`.

```
P [1976] << (realOf(I[[sequences::one_before,now]]) =
                realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
            and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0)
            and (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
                realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) >>
S [344] ->
Q [638] << (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
               realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])) >>
``` -/
theorem sqs : holds (cond% << sqs :  :
    ((realOf(I[[sequences::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0)
      and (seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))
    implies
    ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]))) >>) := by
  po_last

end SYS_0.PCA_Alarm_Process.i
