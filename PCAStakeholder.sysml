//PCAStakeholder.sysml
//the Open PCA Pump's stakeholders and their goals, from the Open PCA Pump Requirements
//(artifact-requirements:  OpenPCArequirements.tex, tex/overview.tex)
package PCAStakeholder {
  doc
  /*
   * The stakeholders of the Open PCA Pump and their goals, as concerns (SysML v2's concern def,
   * a requirement of interest to its stakeholders, about its subject, the PCA pump system).
   *
   * Stakeholders.  The pump's environment is "the patient, the clinician, the prescribing
   * physician, the hospital room, and the hospital pharmacy" (Requirements 2.4, System Context
   * and External Interactions);  the room is a setting, not a stakeholder.  The patient and the
   * clinician are the context's actors (iPCA_Context's Patient and Clinician, connected to the
   * pump in Open_PCA_Context.i);  the prescribing physician and the hospital pharmacy act on the
   * pump only through what they provide -- the prescription, the drug and the drug library --
   * and are defined here.  The network's devices (the network supervisor, the clinician console,
   * a control application) are actors of the use cases, not stakeholders.
   *
   * Goals.  G0 .. G8 are the Requirements' high-level system goals (2.8, System Goals), each a
   * concern def with its ID as its short name, its text verbatim as its doc.  The Requirements
   * do not say whose goal each is:  each concern's stakeholders are read from its text -- whom
   * it names, or whom it protects.
   */
  private import iPCA_Context::Patient;
  private import iPCA_Context::Clinician;
  private import iPCA_Medical_Device::PCA_Pump_System;

  // stakeholders not in the pump's context

  part def Prescribing_Physician {
    doc /* prescribes the drug, its basal rate, bolus dose and limits for the patient, which the
      * clinician enters into the pump (Requirements 2.4) */
  }

  part def Hospital_Pharmacy {
    doc /* dispenses the drug loaded into the pump according to the physician's prescription,
      * and determines the drug library programmed into the pump, regularly updated from the
      * pharmacy's central repository (Requirements 2.4) */
  }

  // the system goals (Requirements 2.8)

  concern def <G0> Safe_Pain_Relief {
    doc /* The pump will safely infuse drugs intravenously for pain relief. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder clinician : Clinician;
    stakeholder physician : Prescribing_Physician;
  }

  concern def <G1> Enough_Drug {
    doc /* The patient should receive enough drug to reduce his pain. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder physician : Prescribing_Physician;
  }

  concern def <G2> Not_Too_Much_Drug {
    doc /* The patient should not receive so much drug that makes him unaware, or is harmful. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder physician : Prescribing_Physician;
    stakeholder pharmacy : Hospital_Pharmacy;
  }

  concern def <G3> Hazards_Notified {
    doc /* Clinician(s) should be notified upon occurrence of hazardous conditions, unless alarms
      * have been inactivated. */
    subject pump : PCA_Pump_System;
    stakeholder clinician : Clinician;
    stakeholder patient : Patient;
  }

  concern def <G4> Air_In_Line_Halts {
    doc /* The PCA pump should detect the smallest-possible air-in-line embolism (bubble) and halt
      * the infusion drug. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
  }

  concern def <G5> Safe_On_Failure {
    doc /* The PCA pump should infuse safely when failures occur or hazards are detected.  (Some
      * failures/hazards halt pumping; others switch to keep-vein-open (KVO) rate; or continue
      * current basal or bolus rate.) */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder clinician : Clinician;
  }

  concern def <G6> As_Prescribed {
    doc /* Patients should receive the drug as prescribed by their physician, administered by
      * appropriate clinicians. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder physician : Prescribing_Physician;
    stakeholder pharmacy : Hospital_Pharmacy;
    stakeholder clinician : Clinician;
  }

  concern def <G7> Health_Information_Private {
    doc /* Patient's health information should be available to those caring for the patient, and
      * only those. */
    subject pump : PCA_Pump_System;
    stakeholder patient : Patient;
    stakeholder clinician : Clinician;
  }

  concern def <G8> Status_Visible {
    doc /* PCA pump operational status should be visible. */
    subject pump : PCA_Pump_System;
    stakeholder clinician : Clinician;
  }
}
