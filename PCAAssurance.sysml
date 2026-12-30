//PCAAssurance.sysml
//the Open PCA Pump's assurance case
package PCAAssurance {
  doc
  /*
   * The Open PCA Pump's assurance case, in the TRUST-IT style, by SFS-library's AssurancePremis,
   * from the assurance case authored in Argevide's PREMIS ("Open PCA Pump Assurance Case (Brian
   * Larson)", folder R&D / KSU, exported as JSON on 2026-12-08).  It was generated from the export
   * element for element, but since 2026-12-28 this file is the source, changed here and no longer
   * matching the export.  Each element is owned by its PREMIS parent:  its name is its PREMIS
   * title (its label, then its name, where the label is not one PREMIS made), its doc its PREMIS
   * description;  an element whose title begins with an identifier (Claim 2.2.A, Strategy 2.2.A,
   * Rationale 2.2.A, #D2.2.1) has that as its short name (C2.2.A, S2.2.A, R2.2.A, D2.2.1).  A
   * claim supported by evidence alone is a fact;  a claim with no support is one the argument has
   * yet to support;  a counter-strategy has isCounter true.  The case's subject is the pump,
   * 'PCA_Pump_System.i', in its context, 'Open_PCA_Context.i'.  PREMIS puts Claim 0 under the
   * information "An argument that ...":  here it is the case's goal, beside that information.  A
   * PREMIS link (a reference used again) is a ref bound to the reference it links.  Unless a
   * reference says otherwise, its evidence is in the repository NOR-STA SVN PCAPAC.
   *
   * What the SysML adds, most with a comment beginning SFS, for the requirements and
   * architecture since the PREMIS case was written (Requirements Draft 0.11, the AADL model):
   *   - a reference to the Requirements document is now a reference to the equivalent requirement
   *     of PCARequirements, its artifact, and has that requirement's number and name.  Its doc has
   *     the reference to the document:  the number and title it was cited by, which are Draft
   *     0.11's (where ICE is now the network:  ICE alarms is network_alarms), and where to find it;
   *   - a fact's reference to a requirement also has, as artifacts, the verification cases of
   *     PCAVerification that verify it, all of them;  a fact's reference to a test, or to proof,
   *     has the cases that carry the test out, or that cite the theorems.  They say how the fact
   *     is to be shown, not that it has been:  no test has been done, and where a case's doc has a
   *     gap in the design, the design doesn't yet support the fact (the inactivity timeout,
   *     for example, for which it has no timer);
   *   - claim 2.2.E.3 has no command to resume infusion over the network, removed from the
   *     requirements (2026-12-28);
   *   - a claim whose strategy rests on facts citing requirements requires them, so it holds
   *     when the pump meets them;  Claim 0 requires g0_safe_pain_relief, PCARequirements' root;
   *   - a reference to the AADL architecture has its counterpart in the SysML model as its
   *     artifact, and the SysML file that declares it as its location:  for a component, the
   *     pump's part (the ICE thread is the network interface thread, the ICE bus adaptor the
   *     network controller, PCA memory the CPU's RAM and ROM), or its part def, by its
   *     metaobject, where the pump has no such part;  for a package, the iPCA package, by its
   *     metaobject;
   *   - the BLESS proofs are now the SFS Proof Assistant's (PO, Lean);
   *   - the FHA, FMEA and FTA, placeholders in PREMIS, cite those in Hazards, derived from
   *     iPCA_Error_Model (2026-12-29);  the ETA and STPA are still placeholders;
   *   - where PREMIS had the placeholder Reference to requirements for mitigation, there is a
   *     reference to each requirement of PCARequirements that has the mitigation, or to the
   *     mechanical pump:  free flow, for one, is now met by the over-infusion alarms, not by the
   *     pump being incapable of it;
   *   - where PREMIS has another placeholder (Reference to AADL architecture component, Links to
   *     formal specification and proof), the reference cites what the model now has, if anything.
   * The requirements a claim requires are those PREMIS cites for it, not all that bear on it.
   * Other PREMIS text, titles included, is still as PREMIS had it.
   */

  private import AssurancePremis::*;

  case <OpenPCAPump> 'Open PCA Pump Assurance Case' : AssuranceCase {
    doc
    /*
     * This assurance case was created to be part of exemplary medical device design artifacts,
     * demonstrating application of best practices by Kansas State University for the US Food and
     * Drug Administration's Scholar-in-Residence program through the National Science Foundation
     * (#0932289, #1239543). As such, this assurance case links to the other artifacts, requirements
     * and design.
     *
     * This work is protected under the Creative Commons Attribution-Share Alike license:
     * http://creativecommons.org/licenses/by-sa/3.0
     */

    subject pump : iPCA_Medical_Device::'PCA_Pump_System.i';
    ref part context : iPCA_Context::'Open_PCA_Context.i' :> environment;

    item 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective' : Information :> information {
      doc
      /*
       * This Open PCA Pump assurance case is an exemplary medical device design artifact created as
       * part of the NSF/FDA Scholar in Residence program.  It is intended to show a convincing
       * argument that would be part of a submission for FDA medical device approval.
       *
       * An assurance case should be developed concurrently with device design, starting at the
       * beginning of the project by engineers, not thrown together by Regulatory Affairs during
       * submission preparation.
       *
       * This assurance case should be considered to be mid-project, necessarily incomplete, with
       * placeholders for test reports and clinical trials.  An actual assurance case would continue
       * to be refined and expanded until complete, with references to all the reports and data
       * needed to support asserted facts and claims.
       *
       * Ideally preparation of an assurance case would be the responsibility of a seasoned,
       * experienced system engineer, with contributions from the entire engineering team with
       * contributions from marketing, regulatory affairs, research, clinical trials, and potential
       * users.  Tracing of the argument down to facts from requirements, architecture, verification
       * and validation will be superb training for novice engineers.
       */

      item 'Subject of Assurance Case: PCA Pump' : Information :> information {
        doc
        /*
         * The scope of this Open PCA Pump Assurance Case is a hypothetical patient-controlled
         * analgesia pump, its requirements developed according to FAA's Requirements Engineering
         * Management Handbook, and its architectural model in the Architecture Analysis and Design
         * Language.
         */
      }
      item 'Requirements: PCARequirements' : Reference :> evidence {
        doc
        /*
         * Requirements document:  Draft 1.0.0, OpenPCArequirements.pdf.  The most recent version of
         * the requirements from KSU corresponding to the AADL version of the architecture.
         */

        :>> location = "PCARequirements.sysml";
        ref :>> artifacts = PCARequirements meta KerML::Element;
      }
      item 'Background Information' : Information :> information {
        item 'TRUST-IT assurance case notation' : Reference :> evidence {
          doc
          /*
           * Basics of TRUST-IT notation are explained in a document on the Argevide.com website.
           * https://www.argevide.com/documents/assurance-case-guide-part-1-argument-structure.pdf
           */

          :>> location = "assurance-case-guide-part-1-argument-structure.pdff";
        }
        item 'Conventions' : Information :> information {
          doc
          /*
           * All references placed under "Evidence" information node.  Then multiple parts of the
           * assurance case can reference the same evidence.
           */
        }
        item 'Abbreviations' : Information :> information {
          doc
          /*
           * AADL - Architecture Analysis and Design Language
           *
           * BLESS - Behavior Language for Embedded Systems with Software
           *
           * FHA - Functional Hazard Assessment
           *
           * FMEA - Failure Modes and Effects Analysis
           *
           * FTA - Fault Tree Analysis
           *
           * KVO - Keep Vein Open (rate)
           *
           * OSATE - Open-Source AADL Tool Environment
           *
           * PCA - Patient-Controlled Analgesic (pump)
           *
           * RDAL - Requirements Definition and Analysis Language
           *
           * SFT - System Feature Test
           *
           * VTBI - Volume To Be Infused
           */
        }
        item '\'Wet\' Safety vs. \'Dry\' Safety' : Information :> information {
          doc
          /*
           * 'Wet' safety concerns improper use.  'Dry' safety concerns the device itself.
           *
           * Achieving safety in practice requires both, but the skills necessary are vastly
           * different.
           *
           * Wet safety involves human factors and institutional processes that are necessarily
           * subjective.  Dry safety can be definitively engineered.
           *
           * Whenever possible, wet safety hazards should be mitigated by dry safety means.  For the
           * Open PCA Pump, hazards due to improper prescription entry are mitigated by reading the
           * prescription from the drug container with a scanner, followed by authentication.
           * Similarly, clinician authorization is enforced by authenticating clinician badges, but
           * the hospital itself must assure that those so authorized are indeed capable, competent,
           * and trained.
           *
           * Nevertheless, engineered dry safety can never overcome all wet safety hazards.  Those
           * think they're being revelatory in pointing this out become tedious and annoying.
           */
        }
      }
      item '\'Major\' Level of Concern' : Information :> information {
        item 'Guidance for the Content of Premarket Submissions for Software Contained in Medical Devices' : Reference :> evidence {
          :>> location = "FDA_Hazard_Analysis.pdf#page=8";
        }
        requirement 'PCA Pump is Major Level of Concern as defined by FDA' : Claim :> claims {
          #Strategy 'Apply criteria in Tables 1 & 2 of FDA Guidance' :> strategies {
            requirement '2. Is the Software Device intended to be used in combination with a drug or biologic? Yes.' : Rationale :> rationale {
              doc
              /*
               * Second question of Table 1 in FDA Guidance
               */
            }
          }
        }
      }
      item 'External Infusion Pumps are FDA Class II Devices' : Information :> information {
        doc
        /*
         * 19  § 880.5725 Infusion pump
         *
         * 20  (a) Identification. An infusion pump is a device used in a health care facility to
         * pump fluids
         *
         * 21  into a patient in a controlled manner. The device may use a piston pump, a roller
         * pump, or
         *
         * 22  a peristaltic pump and may be powered electrically or mechanically. The device may
         * also
         *
         * 23  operate using a constant force to propel the fluid through a narrow tube which
         * determines
         *
         * 24  the flow rate. The device may include means to detect a fault condition, such as air
         * in, or
         *
         * 25  blockage of, the infusion line and to activate an alarm.
         *
         * 26  (b) Classification. Class II (performance standards).
         */

        item '21 CFR 880.5725' : Reference :> evidence {
          :>> location = "IPGeneraGuidance.pdf#page=5";
        }
      }
      item 'Evidence' : Information :> information {
        doc
        /*
         * All evidence linked to this node
         */

        item 'System Feature Tests' : Information :> information {
          item 'Basal Rate SFT' : Reference :> evidence {
            doc
            /*
             * System feature test of basal rate infusion
             */

            :>> location = "Basal Rate SFT.txt, PCAVerification.sysml";
            ref :>> artifacts = (
              PCAVerification::verify_basal_flow_rate,
              PCAVerification::verify_basal_infusion_flow_range_low,
              PCAVerification::verify_basal_infusion_flow_range_high,
              PCAVerification::verify_basal_infusion_flow_tolerance);
          }
          item 'Patient-Bolus Request SFT' : Reference :> evidence {
            :>> location = "PCAVerification.sysml";
            ref :>> artifacts = (
              PCAVerification::verify_patient_requested_bolus,
              PCAVerification::verify_patient_requested_bolus_maximum,
              PCAVerification::verify_patient_bolus_VTBI);
          }
          item 'Clinician-Requested Bolust SFT' : Reference :> evidence {
            :>> location = "PCAVerification.sysml";
            ref :>> artifacts = (
              PCAVerification::verify_clinician_bolus_request,
              PCAVerification::verify_clinician_requested_bolus,
              PCAVerification::verify_clinician_requested_bolus_maximum,
              PCAVerification::verify_square_bolus);
          }
          item 'Stop Infusion SFT' : Reference :> evidence {
            :>> location = "PCAVerification.sysml";
            ref :>> artifacts = PCAVerification::verify_stop_infusion;
          }
          item 'KVO or Stop on Warning or Alarm SFT' : Reference :> evidence {
            :>> location = "PCAVerification.sysml";
            ref :>> artifacts = (
              PCAVerification::verify_alarm_pump_rate,
              PCAVerification::verify_alarm_stops_basal_rate,
              PCAVerification::verify_alarm_stops_patient_requested_bolus,
              PCAVerification::verify_alarm_halts_clinician_requested_bolus,
              PCAVerification::verify_minimum_KVO_flow_rate,
              PCAVerification::verify_halt_pumping);
          }
        }
        item 'Software Tests' : Information :> information;
        item 'Hardware Tests' : Information :> information;
        item 'Risk Analyses' : Information :> information {
          doc
          /*
           * FMEA, FTA, residual risk, etc.  FHA, FMEA and FTA are under Strategy 2.3
           * (2026-12-29);  no residual risk has been assessed.
           */
        }
        item 'Correctness Proofs' : Information :> information {
          item 'BLESS proof script for PCA Pump' : Reference :> evidence {
            comment
            /*
             * SFS (2026-12-16):  the BLESS proofs are now the SFS Proof Assistant's:  the proof
             * obligations in PO, from VCgen, proved in Lean (Lean, checked by lake build).
             */
          }
          item 'BLESS proof of critical thread conformance to specification' : Reference :> evidence {
            comment
            /*
             * SFS (2026-12-16):  the BLESS proofs are now the SFS Proof Assistant's:  the proof
             * obligations in PO, from VCgen, proved in Lean (Lean, checked by lake build).
             */
          }
        }
        item 'Clinical Trials' : Information :> information {
          doc
          /*
           * Clinical trials of the intended function on patients to gauge safety and effectiveness.
           */

          item 'Clinical Trial Report' : Reference :> evidence {
            doc
            /*
             * reference is to faux evidence that would be replaced by a real clinical trial report
             * for a real medical device
             */

            :>> location = "Clinical Trial Report.txt";
          }
          item 'FDA clinical trials law, regulation, and guidance' : Reference :> evidence {
            doc
            /*
             * perhaps someone who knows these can add references
             */
          }
          item 'Clinical trial design documents' : Reference :> evidence;
        }
        item 'Standards and FDA Guidance' : Information :> information {
          item 'Total Product Life Cycle: Infusion Pump - Premarket Notification [510(k)] Submissions' : Reference :> evidence {
            :>> location = "IPGeneraGuidance.pdf";
          }
          item 'Guidance for the Content of Premarket Submissions for Software Contained in Medical Devices' : Reference :> evidence {
            :>> location = "FDA_Hazard_Analysis.pdf";
          }
        }
        item 'Architecture' : Information :> information {
          item 'PCA_Alarm' : Reference :> evidence {
            :>> location = "iPCA_Safety.sysml";
            ref :>> artifacts = iPCA_Safety_Subsystem meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Alarm.aadl's PCA_Alarm is now iPCA_Safety_Subsystem
             * in SysML.
             */
          }
          item 'PCA_Assertions' : Reference :> evidence {
            :>> location = "iPCA_Assertions.sysml";
            ref :>> artifacts = iPCA_Assertions meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Assertions.aadl's PCA_Assertions is now
             * iPCA_Assertions in SysML.
             */
          }
          item 'PCA_Boss' : Reference :> evidence {
            :>> location = "iPCA_Boss.sysml";
            ref :>> artifacts = iPCA_Boss meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Boss.aadl's PCA_Boss is now iPCA_Boss in SysML.
             */
          }
          item 'PCA_Control_Panel' : Reference :> evidence {
            :>> location = "iPCA_Control_Panel.sysml";
            ref :>> artifacts = iPCA_Control_Panel meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's PCA_Control_Panel is now
             * iPCA_Control_Panel in SysML.
             */
          }
          item 'PCA_Display' : Reference :> evidence {
            :>> location = "iPCA_HMI.sysml";
            ref :>> artifacts = iPCA_HMI meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Display.aadl's PCA_Display is now iPCA_HMI in SysML.
             */
          }
          item 'PCA_Drug_Library' : Reference :> evidence {
            :>> location = "iPCA_Drug_Library.sysml";
            ref :>> artifacts = iPCA_Drug_Library meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Drug_Library.aadl's PCA_Drug_Library is now
             * iPCA_Drug_Library in SysML.
             */
          }
          item 'PCA_Error_Model' : Reference :> evidence {
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Error_Model.aadl has no counterpart in the SysML
             * model.
             */
          }
          item 'PCA_Fluid' : Reference :> evidence {
            :>> location = "iPCA_Peripherals.sysml";
            ref :>> artifacts = iPCA_Peripherals meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Fluid.aadl's PCA_Fluid is now iPCA_Peripherals in
             * SysML.
             */
          }
          item 'PCA_Mechanical' : Reference :> evidence {
            :>> location = "iPCA_Hardware.sysml";
            ref :>> artifacts = iPCA_Hardware meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Mechanical.aadl's PCA_Mechanical is now iPCA_Hardware
             * in SysML.
             */
          }
          item 'PCA_Operation' : Reference :> evidence {
            :>> location = "iPCA_Operation.sysml";
            ref :>> artifacts = iPCA_Operation meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Operation.aadl's PCA_Operation is now iPCA_Operation
             * in SysML.
             */
          }
          item 'PCA_Operation_Threads' : Reference :> evidence {
            :>> location = "iPCA_Operation_Threads.sysml";
            ref :>> artifacts = iPCA_Operation_Threads meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's PCA_Operation_Threads is now
             * iPCA_Operation_Threads in SysML.
             */
          }
          item 'PCA_Power' : Reference :> evidence {
            :>> location = "iPCA_Power.sysml";
            ref :>> artifacts = iPCA_Power meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Power.aadl's PCA_Power is now iPCA_Power in SysML.
             */
          }
          item 'PCA_Pump' : Reference :> evidence {
            :>> location = "iPCA_Hardware.sysml";
            ref :>> artifacts = iPCA_Hardware meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Pump.aadl's PCA_Pump is now iPCA_Hardware in SysML.
             */
          }
          item 'PCA_Safety' : Reference :> evidence {
            :>> location = "iPCA_Safety.sysml";
            ref :>> artifacts = iPCA_Safety_Subsystem meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Safety.aadl's PCA_Safety is now iPCA_Safety_Subsystem
             * in SysML.
             */
          }
          item 'PCA_Security' : Reference :> evidence {
            :>> location = "iPCA_Security.sysml";
            ref :>> artifacts = iPCA_Security meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Security.aadl's PCA_Security is now iPCA_Security in
             * SysML.
             */
          }
          item 'PCA_System' : Reference :> evidence {
            :>> location = "iPCA_Medical_Device.sysml";
            ref :>> artifacts = iPCA_Medical_Device meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_System.aadl's PCA_System is now iPCA_Medical_Device
             * in SysML.
             */
          }
          item 'PCA_Types' : Reference :> evidence {
            :>> location = "iPCA_Types.sysml";
            ref :>> artifacts = iPCA_Types meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL PCA_Types.aadl's PCA_Types is now iPCA_Types in SysML.
             */
          }
          item 'ICE' : Reference :> evidence {
            :>> location = "iPCA_Context.sysml";
            ref :>> artifacts = iPCA_Context meta KerML::Element;
            comment
            /*
             * SFS (2026-12-16):  the AADL ICE.aadl's ICE is now iPCA_Context in SysML.
             */
          }
        }
      }
    }

    objective 'Claim 0: PCA pump is effective in its medical function and is acceptably safe' :>> goal {
      doc
      /*
       * This is the principal claim of the assurance case.  It corresponds to evaluation criteria
       * of medical devices used by US Food and Drug Administration to determine approval.
       */

      require PCARequirements::g0_safe_pain_relief;

      #Strategy 'Strategy 0: Argue for safety and effectiveness separately, but coordinated' :> strategies {
        requirement 'Rationale 0: No medical device can be completely safety; its benefit must justify its risk' : Rationale :> rationale {
          doc
          /*
           * If you had an ailment that kills 99% of those diagnosed within a year, a drug or device
           * that kills half of those who get it, but extends normal mortality for five years for
           * the others, will be justified.
           *
           * A PCA pump cures nothing.  It merely reduces the pain caused by something else.  As
           * such, the acceptable risk of using a PCA pump is very low, but not zero.
           *
           * Therefor, PCA pump must be exceptionally safe, chasing down and mitigating every
           * possible hazard
           */

          item <'D0.0'> '#D0.0: No context specified' : Information :> information;
        }
        requirement 'Claim 1: PCA pump is effective' : Claim :> premises {
          #Strategy 'Strategy 1: PCA pump performs intended function which has been clinically verified' :> strategies {
            requirement 'Rationale 1: PCA pump must perform intended function; that function must be medically effective' : Rationale :> rationale;
            requirement 'Intended function defined in requirements document' : Assumption :> premises;
            requirement <'C1.1'> 'Claim 1.1: PCA pump performs intended function' : Claim :> premises {
              #Strategy 'Argue over all behaviors, that they are performed correctly, and their composition is the intended function' :> strategies {
                requirement 'Divide into individual behaviors, and then argue their composition has intended function' : Rationale :> rationale;
                requirement 'Individual behaviors, and intended function, as defined in Requirements' : Assumption :> premises;
                requirement <'C1.1.1'> 'Claim 1.1.1: Combination of individual behaviors is the intended function' : Claim :> premises {
                  doc
                  /*
                   * This is combination of features, not components.  For the PCA pump,
                   *
                   * ·pump drug at prescribed rate
                   *
                   * ·give extra bolus upon patient request, except if possibly unsafe
                   *
                   * ·authenticate patient, prescription, and attending clinician (the operator)
                   *
                   * ·display current pump rate
                   *
                   * ·allow clinician to administer extra bolus upon discretion, except if possibly
                   * unsafe
                   */

                  #Strategy <'S1.1.1'> 'Strategy 1.1.1: Claimed behaviors are traced to Requirements' :> strategies {
                    doc
                    /*
                     * The Requirements defines the "intended function" for the PCA pump.
                     *
                     * All this says is that, all the claims following (1.1.2 to 1.1.7+) trace to
                     * Requirements.  Therefore the behaviors claimed are indeed the intended
                     * function of the PCA pump
                     */

                    requirement <'R1.1.1'> 'Rationale 1.1.1: Requirement define intended function, tracing behavior to requirements shows it\'s part of the intended function' : Rationale :> rationale;
                    requirement 'The Requirements define intended function' : Assumption :> premises;
                    item 'Requirements Reference' : Information :> information {
                      ref item 'Requirements: PCARequirements' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Requirements: PCARequirements';
                    }
                  }
                }
                requirement <'C1.1.2'> 'Claim 1.1.2: PCA Pump infuses at basal rate' : Claim :> premises {
                  doc
                  /*
                   * When properly programmed, by authenticated clinician.
                   *
                   * Background (normal) rate of infusion.
                   */

                  require PCARequirements::basal_flow_rate;

                  #Strategy <'S1.1.2'> 'Strategy 1.1.2: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.2'> 'Rationale 1.1.2: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Basal Rate Required' : Fact :> premises {
                      item 'Requirement R4.1.0(1): basal_flow_rate' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.1.0(1) Basal Flow Rate,
                         * ICE-PCA-Requirements.pdf#nameddest=basal%20flow%20rate
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::basal_flow_rate,
                          PCAVerification::verify_basal_flow_rate);
                      }
                    }
                    requirement 'Basal Rate System Feature Test Report' : Fact :> premises {
                      ref item 'Basal Rate SFT' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'System Feature Tests'.'Basal Rate SFT';
                    }
                  }
                }
                requirement <'C1.1.3'> 'Claim 1.1.3: Upon pressing of Patient Button, a VTBI will be infused quickly, returning to basal rate' : Claim :> premises {
                  doc
                  /*
                   * This is the main function.  There are all sorts of safety limitations, but here
                   * we're arguing that it performs its normal function.
                   */

                  require PCARequirements::patient_requested_bolus;

                  #Strategy <'S1.1.3'> 'Strategy 1.1.3: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.3'> 'Rationale 1.1.3: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Patient-Bolus Request Required' : Fact :> premises {
                      item 'Requirement R4.2.0(2): patient_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.2.0(1) Patient-Requested Bolus,
                         * ICE-PCA-Requirements.pdf#nameddest=patient-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::patient_requested_bolus,
                          PCAVerification::verify_patient_requested_bolus,
                          PCAVerification::verify_patient_requested_bolus_maximum);
                      }
                    }
                    requirement 'Patient-Bolus Request System Feature Test Report' : Fact :> premises {
                      ref item 'Patient-Bolus Request SFT' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'System Feature Tests'.'Patient-Bolus Request SFT';
                    }
                  }
                }
                requirement <'C1.1.4'> 'Claim 1.1.4: Clinician may command VTBI to be infused over a specified period of time' : Claim :> premises {
                  require PCARequirements::clinician_requested_bolus;

                  #Strategy <'S1.1.4'> 'Strategy 1.1.4: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.4'> 'Rationale 1.1.4: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Clinician-Requested Bolus Required' : Fact :> premises {
                      item 'Requirement R4.3.0(2): clinician_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.3.0(2),
                         * ICE-PCA-Requirements.pdf#nameddest=clinician-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::clinician_requested_bolus,
                          PCAVerification::verify_clinician_requested_bolus,
                          PCAVerification::verify_clinician_requested_bolus_maximum);
                      }
                    }
                    requirement 'Clinician-Requested Bolus System Feature Test Report' : Fact :> premises {
                      ref item 'Clinician-Requested Bolust SFT' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'System Feature Tests'.'Clinician-Requested Bolust SFT';
                    }
                  }
                }
                requirement <'C1.1.5'> 'Claim 1.1.5: Pressing Stop Button stops pumping' : Claim :> premises {
                  require PCARequirements::stop_infusion;

                  #Strategy <'S1.1.5'> 'Strategy 1.1.5: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.5'> 'Rationale 1.1.5: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Stop Button Halts Infusion Required' : Fact :> premises {
                      item 'Requirement R5.5.0(6): stop_infusion' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R5.5.0(6) Stop Infusion,
                         * ICE-PCA-Requirements.pdf#nameddest=stop%20infusion
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::stop_infusion,
                          PCAVerification::verify_stop_infusion);
                      }
                    }
                    requirement 'Stop Infusion System Feature Test Report' : Fact :> premises {
                      ref item 'Stop Infusion SFT' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'System Feature Tests'.'Stop Infusion SFT';
                    }
                  }
                }
                requirement <'C1.1.6'> 'Claim 1.1.6: Upon detection of minor hazards, pump at KVO rate' : Claim :> premises {
                  doc
                  /*
                   * as specified in Table XX of the Requirements
                   */

                  require PCARequirements::alarm_stops_patient_requested_bolus;
                  require PCARequirements::alarm_halts_clinician_requested_bolus;
                  require PCARequirements::alarm_stops_basal_rate;

                  #Strategy <'S1.1.6'> 'Strategy 1.1.6: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.6'> 'Rationale 1.1.6: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Pump KVO upon minor hazard Required' : Fact :> premises {
                      item 'Requirement R4.2.0(6): alarm_stops_patient_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.2.0(6) Alarm Stops Patient-Requested Bolus,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20stops%20patient-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_stops_patient_requested_bolus,
                          PCAVerification::verify_alarm_stops_patient_requested_bolus);
                      }
                      item 'Requirement R4.3.0(4): alarm_halts_clinician_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.3.0(4) Alarm Halts Clinician-Requested Bolus,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20halts%20clinician-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_halts_clinician_requested_bolus,
                          PCAVerification::verify_alarm_halts_clinician_requested_bolus);
                      }
                      item 'Requirement R4.1.0(4): alarm_stops_basal_rate' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.1.0(4) Alarm Stops Basal Rate,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20stops%20basal%20rate
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_stops_basal_rate,
                          PCAVerification::verify_alarm_stops_basal_rate);
                      }
                    }
                    requirement 'KVO or Stop on Warning or Alarm System Feature Test Report' : Fact :> premises {
                      ref item 'KVO or Stop on Warning or Alarm SFT' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'System Feature Tests'.'KVO or Stop on Warning or Alarm SFT';
                    }
                  }
                }
                requirement <'C1.1.7'> 'Claim 1.1.7: Upon detection of critical hazards, stop pumping' : Claim :> premises {
                  doc
                  /*
                   * as specified in Table XX of the Requirements
                   */

                  require PCARequirements::alarm_stops_patient_requested_bolus;
                  require PCARequirements::alarm_halts_clinician_requested_bolus;
                  require PCARequirements::alarm_stops_basal_rate;

                  #Strategy <'S1.1.7'> 'Strategy 1.1.7: Trace to Requirement and System Feature Test' :> strategies {
                    requirement <'R1.1.7'> 'Rationale 1.1.7: SFT is direct confirmation of behavior defined in requirment' : Rationale :> rationale;
                    requirement 'Stop on Critical Hazard Required' : Fact :> premises {
                      item 'Requirement R4.2.0(6): alarm_stops_patient_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.2.0(6) Alarm Stops Patient-Requested Bolus,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20stops%20patient-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_stops_patient_requested_bolus,
                          PCAVerification::verify_alarm_stops_patient_requested_bolus);
                      }
                      item 'Requirement R4.3.0(4): alarm_halts_clinician_requested_bolus' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.3.0(4) Alarm Halts Clinician-Requested Bolus,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20halts%20clinician-requested%20bolus
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_halts_clinician_requested_bolus,
                          PCAVerification::verify_alarm_halts_clinician_requested_bolus);
                      }
                      item 'Requirement R4.1.0(4): alarm_stops_basal_rate' : Reference :> evidence {
                        doc
                        /*
                         * Requirements document:  R4.1.0(4) Alarm Stops Basal Rate,
                         * ICE-PCA-Requirements.pdf#nameddest=alarm%20stops%20basal%20rate
                         */

                        :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                        ref :>> artifacts = (
                          PCARequirements::alarm_stops_basal_rate,
                          PCAVerification::verify_alarm_stops_basal_rate);
                      }
                    }
                    requirement 'Patient-Bolus Request System Feature Test Report' : Fact :> premises {
                      ref item 'Requirement R4.1.0(4): alarm_stops_basal_rate' :> evidence = 'Claim 0: PCA pump is effective in its medical function and is acceptably safe'.'Strategy 0: Argue for safety and effectiveness separately, but coordinated'.'Claim 1: PCA pump is effective'.'Strategy 1: PCA pump performs intended function which has been clinically verified'.'Claim 1.1: PCA pump performs intended function'.'Argue over all behaviors, that they are performed correctly, and their composition is the intended function'.'Claim 1.1.6: Upon detection of minor hazards, pump at KVO rate'.'Strategy 1.1.6: Trace to Requirement and System Feature Test'.'Pump KVO upon minor hazard Required'.'Requirement R4.1.0(4): alarm_stops_basal_rate';
                    }
                  }
                }
                item 'Many other intended functions, left to reader to add to assurance case' : Information :> information;
              }
            }
            requirement <'C1.2'> 'Claim 1.2: Effectiveness of intended function demonstrated in clinical trials' : Claim :> premises {
              #Strategy <'S1.2'> 'Strategy 1.2: Clinical trials must be well designed, well executed, the intended function performed, and results are acceptably safe' :> strategies {
                requirement 'Rationale 4: Valid clinical trials must apply the intended function, and show it\'s acceptably safe' : Rationale :> rationale {
                  ref item 'FDA clinical trials law, regulation, and guidance' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'Clinical Trials'.'FDA clinical trials law, regulation, and guidance';
                }
                requirement 'Clinical trials are well designed' : Fact :> premises {
                  ref item 'Clinical trial design documents' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'Clinical Trials'.'Clinical trial design documents';
                }
                requirement 'Clinical trials are well executed' : Fact :> premises {
                  ref item 'Clinical Trial Report' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'Clinical Trials'.'Clinical Trial Report';
                }
                requirement 'Clinical trials apply the intended function' : Fact :> premises {
                  ref item 'Clinical Trial Report' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'Clinical Trials'.'Clinical Trial Report';
                }
                requirement 'Results of clinical trials show intended function had intended effect' : Fact :> premises {
                  ref item 'Clinical Trial Report' :> evidence = 'An argument that Kansas State University\'s Open PCA Pump design is both acceptably safe and effective'.'Evidence'.'Clinical Trials'.'Clinical Trial Report';
                }
              }
            }
          }
        }
        requirement 'Claim 2: PCA pump is acceptably safe' : Claim :> premises {
          #Strategy 'Strategy 2: Residule risk of potential hazards after mitigations is acceptable considering the theraputic value of its intended function' :> strategies {
            requirement 'Theraputic value justifies risk' : Rationale :> rationale {
              doc
              /*
               * This is the central value question to be answered:
               *
               * "Does the patient benefit warrant potential harm?"
               *
               * The risk, can (potentially) be estimated, but the benefit is inherently subjective.
               * PCA pumps are frequently used in hospice, to alleviate the suffering the last days
               * of terminal illness.  Such patients will accept much more risk than patients
               * recovering from minor surgery.
               */

              item <'D2.r'> '#D2.r: Rationale for strategy' : Information :> information {
                doc
                /*
                 * Stategy:
                 *
                 * Devide is safe when:
                 *
                 * - all the hazards are mitigated
                 *
                 * - common causes are mitigated (software)
                 *
                 * - risk analysis shows acceptable overall risk level
                 */
              }
              item <'D2.1'> '#D2.1: Incorrect accepted risk level' : Information :> information;
              item <'D2.2'> '#D2.2: Not all hazards identified' : Information :> information;
              item <'D2.3'> '#D2.3: Not all hazards successfully mitigated' : Information :> information;
              item <'D2.4'> '#D2.4: Incorrect result of risk analysis' : Information :> information;
              item <'D2.5'> '#D2.5: Unclear inference rule how software correctnes (Claim 2.4) influences pump safety' : Information :> information;
              item <'D2.6'> '#D2.6: Device used improperly by clinicians or other users' : Information :> information;
            }
            item 'Subjective argument about the value of pain relief' : Information :> information {
              doc
              /*
               * The subjective argument is unavoidable, must be made, but can be separated from
               * those parts of the assurance case for which objective facts can be ascertained.
               */
            }
            requirement 'Used properly by trained clinicians' : Assumption :> premises {
              doc
              /*
               * FDA guidance for 510(k) approval for infusion pumps was used to guide development
               * of argument that the Open PCA Pump is safe.  Many of the hazards identified are
               * errors in use (wet safety), few of which can be addressed by product design (dry
               * safety).  Therefore an assertion case about the device itself must assume that it
               * is used according to labeling.
               */
            }
            requirement <'C2.1'> 'Claim 2.1: All hazards have been identified' : Claim :> premises {
              #Strategy <'S2.1'> 'Strategy 2.1: Diligent searching by competent professionals for all possible hazards' :> strategies {
                doc
                /*
                 * There can always be hazards, as yet, unknown.  Earnestly trying to find all
                 * potential hazards is the best anyone can do.  The best companies will have
                 * process records to show that good people tried to find all hazards.
                 */

                requirement 'Diligent searching by competent professionals is the best that can be done' : Rationale :> rationale {
                  doc
                  /*
                   * Of course, hazards can be missed, but that all hazards have been identified
                   * must be one of the claims, albeit one that can never be fully assured
                   */
                }
                item 'Certification and experience of those performing hazard analysis' : Information :> information {
                  doc
                  /*
                   * List of individual's names, their degrees and relevant training courses, and
                   * summary of relevant experience.  Some of the team will be novices; others will
                   * be experts with long service.
                   */
                }
                item 'Report on process of hazard elicitation' : Information :> information {
                  doc
                  /*
                   * How was the list of potential hazards compiled?
                   */
                }
                item 'Standards and FDA guidance' : Information :> information {
                  doc
                  /*
                   * List any external references such as standards or FDA Guidance documents used
                   * to identify potential hzards.
                   */
                }
              }
            }
            requirement <'C2.2'> 'Claim 2.2: All identified hazards have been mitigated' : Claim :> premises {
              #Strategy <'S2.2'> 'Strategy 2.2: Induction over all identified hazards, by class of hazard' :> strategies {
                doc
                /*
                 * Grouping hazards makes the argument easier to understand
                 */

                requirement <'R2.2'> 'Rationale 2.2: Mitigation of each hazard adds confidence of safety' : Rationale :> rationale {
                  item <'D2.2.1'> '#D2.2.1: Incomplete list of hazards types (Claim 2.1 not satisfied)' : Information :> information;
                  item <'D2.2.2'> '#D2.2.2: Operational hazards have NOT been mitigated' : Information :> information;
                }
                requirement <'C2.2.A'> 'Claim 2.2.A: Operational hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table A in guidance
                   */

                  #Strategy <'S2.2.A'> 'Strategy 2.2.A Induction over operational hazards' :> strategies {
                    requirement <'R2.2.A'> 'Rationale 2.2.A: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale {
                      item <'D2.2.A.1'> '#D2.2.A.1: Operational hazards not mitigated when all premises satisfied' : Information :> information;
                    }
                    item 'Table 1 – Operational Hazard Examples' : Information :> information {
                      item 'Table 1 – Operational Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=12";
                      }
                    }
                    requirement <'C2.2.A.1'> 'Claim 2.2.A.1: Air in Line hazard has been mitigated' : Claim :> premises {
                      #Strategy <'S2.2.A.1'> 'Strategy 2.2.A.1: Argue for mitigation of internal and external causes of air in line separately' :> strategies {
                        requirement <'R2.2.A.1'> 'Rationale 2.2.A.1: Mitigations of external and internal hazards differ' : Rationale :> rationale {
                          item <'D2.2.A.1.1'> '#D2.2.A.1.1: Claim not satisfied when premises satisfied: air not detected' : Information :> information {
                            doc
                            /*
                             * Action: add assurance claim
                             */
                          }
                          item <'D2.2.A.1.2'> '#D2.2.A.1.2: Claim not satisfied when premises satisfied: air to be removed from line when connecting infusion set' : Information :> information {
                            doc
                            /*
                             * Action: add assurance claim
                             */
                          }
                        }
                        requirement <'C2.2.A.1.1'> 'Claim 2.2.A.1.1: Pump stopped when Internal air in line is detected' : Claim :> premises {
                          require PCARequirements::detect_air_in_line_embolism;

                          #Strategy <'S2.2.A.1.1'> 'Strategy 2.2.A.1.1: Stopping pump prevents air in line from entering patient' :> strategies {
                            requirement 'Trace mitigation to requirements, architecture, and verification artifacts' : Rationale :> rationale;
                            requirement 'Trace mitigation to requirements' : Fact :> premises {
                              item 'Requirement R5.1.0(4): detect_air_in_line_embolism' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  detect air-in-line embolism,
                                 * ICE-PCA-Requirements.pdf#nameddest=detect%20air-in-line%20embolism
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::detect_air_in_line_embolism,
                                  PCAVerification::verify_detect_air_in_line_embolism);
                              }
                            }
                            requirement 'Trace mitigation to architecture' : Fact :> premises {
                              item 'Reference to AADL architecture component' : Reference :> evidence {
                                :>> location = "iPCA_Peripherals.sysml";
                                ref :>> artifacts = pump.func.sensors_actuators.downstream;
                                comment
                                /*
                                 * SFS (2026-12-16):  detect air-in-line embolism is allocated to
                                 * the downstream monitor.
                                 */
                              }
                            }
                            requirement 'Verification of mitigation' : Claim :> premises {
                              #Strategy 'Tests and Proof' :> strategies {
                                requirement 'Each test adds some confidence; proof adds much confidence' : Rationale :> rationale;
                                requirement 'Trace mitigation to testing' : Fact :> premises {
                                  item 'Reference to test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_detect_air_in_line_embolism);
                                  }
                                  item 'Reference to another test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = PCAVerification::verify_air_in_line_alarm;
                                  }
                                }
                                requirement 'Trace mitigation to software correctness proof' : Fact :> premises {
                                  item 'Links to formal specification and proof' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = PCAVerification::verify_air_in_line_alarm;
                                    comment
                                    /*
                                     * SFS (2026-12-16):  the formal specification is now the
                                     * @Assert contracts of the SysML model (iPCA), and the proof
                                     * the SFS Proof Assistant's:  the proof obligations in PO, from
                                     * VCgen, proved in Lean (Lean).
                                     */
                                  }
                                }
                              }
                            }
                          }
                        }
                        requirement <'C2.2.A.1.2'> 'Claim 2.2.A.1.2: Clinician training mitigates external sources of air in line' : Claim :> premises {
                          doc
                          /*
                           * This claim is weak; relies on labeling/training/proper use
                           */

                          #Strategy <'S2.2.A.1.2'> 'Strategy 2.2.A.1.2: Rely on training because pump cannot detect external air in line' :> strategies {
                            requirement 'Training mitigates external sources of air in line' : Rationale :> rationale;
                            requirement 'Clinician manual and training ensures sealed delivery path' : Fact :> premises {
                              item 'Reference to clinician manual' : Reference :> evidence;
                            }
                            requirement 'Clinician manual and training ensures compatible infusion set' : Fact :> premises {
                              item 'Reference to clinician manual' : Reference :> evidence;
                            }
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.2'> 'Claim 2.2.A.2: Occlusion hazard has been mitigated' : Claim :> premises {
                      #Strategy <'S2.2.A.2'> 'Strategy 2.2.A.2: Detect occlusion; stop pump' :> strategies {
                        requirement 'Stopping pump upon occlusion is safe' : Rationale :> rationale;
                        requirement <'C2.2.A.2.1'> 'Claim 2.2.A.2.1: Occlusion is detected by up- and down-stream monitors' : Claim :> premises {
                          require PCARequirements::detect_upstream_occlusion;
                          require PCARequirements::detect_downstream_occlusion;

                          #Strategy 'Occluison is detected' :> strategies {
                            requirement 'Trace mitigation to requirements, architecture, and verification artifacts' : Rationale :> rationale;
                            requirement 'Trace mitigation to requirements' : Fact :> premises {
                              item 'Requirement R5.1.0(3): detect_upstream_occlusion' : Reference :> evidence {
                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::detect_upstream_occlusion,
                                  PCAVerification::verify_detect_upstream_occlusion);
                              }
                              item 'Requirement R5.1.0(2): detect_downstream_occlusion' : Reference :> evidence {
                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::detect_downstream_occlusion,
                                  PCAVerification::verify_detect_downstream_occlusion);
                              }
                            }
                            requirement 'Trace mitigation to architecture' : Fact :> premises {
                              item 'Reference to AADL architecture component' : Reference :> evidence {
                                :>> location = "iPCA_Peripherals.sysml";
                                ref :>> artifacts = (pump.func.sensors_actuators.upstream, pump.func.sensors_actuators.downstream);
                                comment
                                /*
                                 * SFS (2026-12-16):  detecting occlusion is allocated to the
                                 * upstream and downstream monitors.
                                 */
                              }
                            }
                            requirement 'Verification of mitigation' : Claim :> premises {
                              #Strategy 'Tests and Proof' :> strategies {
                                requirement 'Each test adds some confidence; proof adds much confidence' : Rationale :> rationale;
                                requirement 'Trace mitigation to testing' : Fact :> premises {
                                  item 'Reference to test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_detect_upstream_occlusion);
                                  }
                                  item 'Reference to another test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_detect_downstream_occlusion);
                                  }
                                }
                                requirement 'Trace mitigation to software correctness proof' : Fact :> premises {
                                  item 'Links to formal specification and proof' : Reference :> evidence {
                                    comment
                                    /*
                                     * SFS (2026-12-16):  the formal specification is now the
                                     * @Assert contracts of the SysML model (iPCA), and the proof
                                     * the SFS Proof Assistant's:  the proof obligations in PO, from
                                     * VCgen, proved in Lean (Lean).
                                     */
                                  }
                                }
                              }
                            }
                          }
                        }
                        requirement <'C2.2.A.2.2'> 'Claim 2.2.A.2.2: Pump stops' : Claim :> premises {
                          require PCARequirements::upstream_occlusion_alarm;
                          require PCARequirements::downstream_occlusion_alarm;
                          require PCARequirements::alarm_pump_rate;

                          #Strategy <'S2.2.A.2.2'> 'Strategy 2.2.A.2.2: Pump stops when commanded to do so' :> strategies {
                            requirement 'Trace mitigation to requirements, architecture, and verification artifacts' : Rationale :> rationale;
                            requirement 'Trace mitigation to requirements' : Fact :> premises {
                              item 'Requirement R6.2.0(4): upstream_occlusion_alarm' : Reference :> evidence {
                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::upstream_occlusion_alarm,
                                  PCAVerification::verify_upstream_occlusion_alarm);
                              }
                              item 'Requirement R6.2.0(5): downstream_occlusion_alarm' : Reference :> evidence {
                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::downstream_occlusion_alarm,
                                  PCAVerification::verify_downstream_occlusion_alarm);
                              }
                              item 'Requirement R5.4.1(2): alarm_pump_rate' : Reference :> evidence {
                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::alarm_pump_rate,
                                  PCAVerification::verify_alarm_pump_rate);
                                comment
                                /*
                                 * SFS (2026-12-28):  by which an occlusion alarm stops the pump.
                                 */
                              }
                            }
                            requirement 'Trace mitigation to architecture' : Fact :> premises {
                              item 'Reference to AADL architecture component' : Reference :> evidence {
                                :>> location = "iPCA_Safety.sysml, iPCA_Peripherals.sysml";
                                ref :>> artifacts = (pump.func.safety_subsystem.alarm_process.alarm_thr, pump.func.sensors_actuators.pump);
                                comment
                                /*
                                 * SFS (2026-12-16):  the occlusion alarms are allocated to the
                                 * alarm thread;  halting pumping to the pump.
                                 */
                              }
                            }
                            requirement 'Verification of mitigation' : Claim :> premises {
                              #Strategy 'Tests and Proof' :> strategies {
                                requirement 'Each test adds some confidence; proof adds much confidence' : Rationale :> rationale;
                                requirement 'Trace mitigation to testing' : Fact :> premises {
                                  item 'Reference to test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_upstream_occlusion_alarm,
                                      PCAVerification::verify_downstream_occlusion_alarm);
                                  }
                                  item 'Reference to another test demonstrating mitigation' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_occlusion_alarm,
                                      PCAVerification::verify_halt_pumping);
                                  }
                                }
                                requirement 'Trace mitigation to software correctness proof' : Fact :> premises {
                                  item 'Links to formal specification and proof' : Reference :> evidence {
                                    :>> location = "PCAVerification.sysml";
                                    ref :>> artifacts = (
                                      PCAVerification::verify_upstream_occlusion_alarm,
                                      PCAVerification::verify_downstream_occlusion_alarm,
                                      PCAVerification::verify_halt_pumping);
                                    comment
                                    /*
                                     * SFS (2026-12-16):  the formal specification is now the
                                     * @Assert contracts of the SysML model (iPCA), and the proof
                                     * the SFS Proof Assistant's:  the proof obligations in PO, from
                                     * VCgen, proved in Lean (Lean).
                                     */
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.3'> 'Claim 2.2.A.3: Free flow hazard has been mitigated' : Claim :> premises {
                      doc
                      /*
                       * This hazard only occurs in "hanging bag" infusion pumps that don't actually
                       * pump, but instead regulate gravity-fed flow.
                       */

                      require PCARequirements::basal_over_infusion_alarm;
                      require PCARequirements::bolus_over_infusion_alarm;
                      require PCARequirements::square_bolus_over_infusion_alarm;

                      #Strategy <'S2.2.A.3'> 'Strategy 2.2.A.3: Show pump is incapable of free-flow' :> strategies {
                        requirement 'Rely on mechanical design of pumping mechanism' : Rationale :> rationale;
                        requirement 'Trace mitigation to requirements' : Fact :> premises {
                          comment
                          /*
                           * SFS (2026-12-28):  no requirement now says the pump is incapable of
                           * free flow:  the over-infusion alarms are issued immediately if the pump
                           * goes into free flow.
                           */
                          item 'Requirement R5.4.0(2): basal_over_infusion_alarm' : Reference :> evidence {
                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(4): bolus_over_infusion_alarm' : Reference :> evidence {
                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(6): square_bolus_over_infusion_alarm' : Reference :> evidence {
                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate);
                          }
                        }
                        requirement 'Trace mitigation to mechanical pump design' : Fact :> premises {
                          item 'Architecture: mechanical pump' : Reference :> evidence {
                            :>> location = "iPCA_Peripherals.sysml, iPCA_Hardware.sysml";
                            ref :>> artifacts = (pump.func.sensors_actuators.pump, pump.board.pump);
                            comment
                            /*
                             * SFS (2026-12-28):  the mechanical pump's function,
                             * pump.func.sensors_actuators.pump, and its hardware, pump.board.pump.
                             */
                          }
                        }
                        requirement 'Verification of Mitigation' : Claim :> premises {
                          #Strategy 'Tests and mechanical analysis' :> strategies {
                            requirement 'Both tests and analysis needed' : Rationale :> rationale {
                              doc
                              /*
                               * Because it is impossible to prove a negative (no free flow),
                               * observation that flow never occurs must be augmented with
                               * mechanical engineering analysis.
                               */
                            }
                            requirement 'No observed free flow' : Fact :> premises {
                              item 'Attestation no free flow occurs' : Reference :> evidence;
                            }
                            requirement 'Mechanical engineering analysis that free flow is impossible' : Fact :> premises {
                              item 'Mechanical analysis' : Reference :> evidence;
                            }
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.4'> 'Claim 2.2.A.4: Reverse flow hazard has been mitigated' : Claim :> premises {
                      require PCARequirements::reverse_flow;
                      require PCARequirements::continuous_reverse_delivery;

                      #Strategy <'S2.2.A.4'> 'Strategy 2.2.A.4: Show pump is incapable of reverse flow' :> strategies {
                        requirement 'Rely on mechanical design of pumping mechanism' : Rationale :> rationale;
                        requirement 'Trace mitigation to requirements' : Fact :> premises {
                          item 'Requirement R5.2.0(3): reverse_flow' : Reference :> evidence {
                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::reverse_flow,
                              PCAVerification::verify_reverse_flow);
                          }
                          item 'Requirement R6.2.0(2): continuous_reverse_delivery' : Reference :> evidence {
                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::continuous_reverse_delivery,
                              PCAVerification::verify_continuous_reverse_delivery);
                          }
                        }
                        requirement 'Trace mitigation to mechanical pump design' : Fact :> premises {
                          item 'Architecture: mechanical pump' : Reference :> evidence {
                            :>> location = "iPCA_Peripherals.sysml, iPCA_Hardware.sysml";
                            ref :>> artifacts = (pump.func.sensors_actuators.pump, pump.board.pump);
                            comment
                            /*
                             * SFS (2026-12-28):  the mechanical pump's function,
                             * pump.func.sensors_actuators.pump, and its hardware, pump.board.pump.
                             */
                          }
                        }
                        requirement 'Verification of Mitigation' : Claim :> premises {
                          #Strategy 'Tests and mechanical analysis' :> strategies {
                            requirement 'Both tests and analysis needed' : Rationale :> rationale {
                              doc
                              /*
                               * Because it is impossible to prove a negative (no free flow),
                               * observation that flow never occurs must be augmented with
                               * mechanical engineering analysis.
                               */
                            }
                            requirement 'No observed reverse flow' : Fact :> premises {
                              item 'Attestation no reverse flow occurs' : Reference :> evidence {
                                :>> location = "PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCAVerification::verify_reverse_flow,
                                  PCAVerification::verify_continuous_reverse_delivery);
                              }
                            }
                            requirement 'Mechanical engineering analysis that reverse flow is impossible' : Fact :> premises {
                              item 'Mechanical analysis' : Reference :> evidence;
                            }
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.5'> 'Claim 2.2.A.5: Too many user boluses hazard has been mitigated' : Claim :> premises {
                      require PCARequirements::minimum_time_between_patient_requested_bolus;

                      #Strategy <'S2.2.A.5'> 'Strategy 2.2.A.5: Show minimum time between patient-requested boluses' :> strategies {
                        requirement <'R2.2.A.5'> 'Rationale 2.2.A.5: Enforcing minimum time between boluses prevents too many user boluses' : Rationale :> rationale;
                        requirement 'Paitent bolus will not be delivered until minimum time between boluses has expired' : Fact :> premises {
                          item 'Requirement R4.2.0(3): minimum_time_between_patient_requested_bolus' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R4.2.0(3) Minimum time between
                             * patient-requested bolus,
                             * ICE-PCA-Requirements.pdf#nameddest=minimum%20time%20between%20patient-requested%20bolus
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::minimum_time_between_patient_requested_bolus,
                              PCAVerification::verify_minimum_time_between_patient_requested_bolus);
                          }
                          item 'Architecture: PCA_Operation_Threads::Patient_Bolus_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Operation_Threads.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.operation_process.operation_threads.patient_bolus_checker;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::Patient_Bolus_Checker.imp is now
                             * pump.func.operation_subsystem.operation_process.operation_threads.patient_bolus_checker
                             * in SysML.
                             */
                          }
                          item 'SFT: Attempt to press patient button before minimum time between boluses expires' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_minimum_time_between_patient_requested_bolus);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.6'> 'Claim 2.2.A.6: Uneven delivery hazard has been mitigated' : Claim :> premises {
                      require PCARequirements::basal_over_infusion_alarm;
                      require PCARequirements::basal_under_infusion_warning;
                      require PCARequirements::bolus_over_infusion_alarm;
                      require PCARequirements::bolus_under_infusion_warning;
                      require PCARequirements::square_bolus_over_infusion_alarm;
                      require PCARequirements::square_bolus_under_infusion_warning;

                      #Strategy <'S2.2.A.6'> 'Strategy 2.2.A.6: Measure drug flow and alarm if measurement differs from intended pump rate by more than allowed tolerance' :> strategies {
                        requirement <'R2.2.A.6'> 'Rationale 2.2.A.6: Alarming when upon uneven delivery stops flow and hails clinician' : Rationale :> rationale;
                        requirement 'Uneven delivery detected and warning or alarm issued' : Fact :> premises {
                          item 'Requirement R5.4.0(2): basal_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(2) Basal Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(3): basal_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(3) Basal Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(4): bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(4) Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(5): bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(5) Bolus Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(6): square_bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(6) Square Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(7): square_bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(7) Square Bolus Under-Infusion
                             * Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                          item 'Architecture: PCA_Alarm::Flow_Rate_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem.alarm_process.flow_rate;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Alarm.aadl's
                             * PCA_Alarm::Flow_Rate_Checker.imp is now
                             * pump.func.safety_subsystem.alarm_process.flow_rate in SysML.
                             */
                          }
                          item 'SFT: Force variance of flow rate, check if appropriat alarm or warning is railed' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.7'> 'Claim 2.2.A.7: Drug leakage hazard has been mitigated' : Claim :> premises {
                      require PCARequirements::minimize_drug_leakage;

                      #Strategy <'S2.2.A.7'> 'Strategy 2.2.A.7: Argue drug leakage minimized by competent mechanical engineering' :> strategies {
                        requirement <'R2.2.A.7'> 'Rationale 2.2.A.7: Mechanical engineers should be able to design pumps that don\'t leak by now' : Rationale :> rationale;
                        requirement 'Pump minimizes drug leakage' : Fact :> premises {
                          item 'Requirement R6.7.0(1): minimize_drug_leakage' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.7.0(1) Minimize Drug Leakage,
                             * ICE-PCA-Requirements.pdf#nameddest=minimize%20drug%20leakage
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::minimize_drug_leakage,
                              PCAVerification::verify_minimize_drug_leakage);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.A.8'> 'Claim 2.2.A.8: Incorrect flow rate hazard has been mitigated' : Claim :> premises {
                      require PCARequirements::basal_over_infusion_alarm;
                      require PCARequirements::basal_under_infusion_warning;
                      require PCARequirements::bolus_over_infusion_alarm;
                      require PCARequirements::bolus_under_infusion_warning;
                      require PCARequirements::square_bolus_over_infusion_alarm;
                      require PCARequirements::square_bolus_under_infusion_warning;

                      #Strategy <'S2.2.A.8'> 'Strategy 2.2.A.8: Measure drug flow and alarm if measurement differs from intended pump rate by more than allowed tolerance' :> strategies {
                        requirement <'R2.2.A.8'> 'Rationale 2.2.A.8: Alarming when upon uneven delivery stops flow and hails clinician' : Rationale :> rationale;
                        requirement 'Uneven delivery detected and warning or alarm issued' : Fact :> premises {
                          item 'Requirement R5.4.0(2): basal_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(2) Basal Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(3): basal_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(3) Basal Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(4): bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(4) Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(5): bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(5) Bolus Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(6): square_bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(6) Square Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(7): square_bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(7) Square Bolus Under-Infusion
                             * Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                          item 'Architecture: PCA_Alarm::Flow_Rate_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem.alarm_process.flow_rate;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Alarm.aadl's
                             * PCA_Alarm::Flow_Rate_Checker.imp is now
                             * pump.func.safety_subsystem.alarm_process.flow_rate in SysML.
                             */
                          }
                          item 'SFT: Force variance of flow rate, check if appropriat alarm or warning is railed' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                        }
                      }
                    }
                  }
                }
                requirement <'C2.2.B'> 'Claim 2.2.B: Environmental hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table B in guidance
                   */

                  #Strategy <'S2.2.B'> 'Strategy 2.2.B: Induction over environmental hazards' :> strategies {
                    requirement <'R2.2.B'> 'Rationale 2.2.B: Mitigation of each environmental hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 2 – Environmental Hazard Examples' : Information :> information {
                      item 'Table 2 – Environmental Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=14";
                      }
                    }
                    requirement <'C2.2.B.1'> 'Claim 2.2.B.1: Failure to Operate due to Environment Mitigated' : Claim :> premises {
                      doc
                      /*
                       * Corresponding Risk(s) to Health
                       *
                       * Overdose Underdose Delay of therapy Electric shock
                       *
                       * Potential Cause(s)
                       *
                       * Temperature /Humidity/ Air pressure too high or too low
                       */

                      require PCARequirements::temperature_range;
                      require PCARequirements::labeling;
                      require PCARequirements::atmospheric_pressure;
                      require PCARequirements::relative_humidity;
                      require PCARequirements::splashing;

                      #Strategy <'S2.2.B.1'> 'Strategy 2.2.B.1: Restrict operation to safe environments' :> strategies {
                        requirement <'R2.2.B.1'> 'Rationale 2.2.B.1: Restricting to environments for which the device was designed mitigates environmental effects' : Rationale :> rationale;
                        requirement 'Restricted temperature range' : Fact :> premises {
                          item 'Requirement R2.5.0(1): temperature_range' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R2.4.0(1) Temperature Range,
                             * ICE-PCA-Requirements.pdf#nameddest=temperature%20range
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::temperature_range,
                              PCAVerification::verify_temperature_range_low,
                              PCAVerification::verify_temperature_range_high);
                          }
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Labeling,
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                        requirement 'Restricted Atmospheric Pressure' : Fact :> premises {
                          item 'Requirement R2.5.0(2): atmospheric_pressure' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R2.4.0(2) Atmospheric Pressure,
                             * ICE-PCA-Requirements.pdf#nameddest=atmospheric%20pressure
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::atmospheric_pressure,
                              PCAVerification::verify_atmospheric_pressure_low,
                              PCAVerification::verify_atmospheric_pressure_high);
                          }
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Labeling,
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                        requirement 'Restricted Relative Humidity' : Fact :> premises {
                          item 'Requirement R2.5.0(3): relative_humidity' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R2.4.0(3) Relative Humidity,
                             * ICE-PCA-Requirements.pdf#nameddest=relative%20humidity
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::relative_humidity,
                              PCAVerification::verify_relative_humidity_low,
                              PCAVerification::verify_relative_humidity_high);
                          }
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Labeling,
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                        requirement 'Splashing Resistance' : Fact :> premises {
                          item 'Requirement R2.5.0(4): splashing' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R2.4.0(4) Splashing,
                             * ICE-PCA-Requirements.pdf#nameddest=splashing
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::splashing,
                              PCAVerification::verify_splashing);
                          }
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Labeling,
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                      }
                    }
                    requirement <'C2.2.B.2'> 'Claim 2.2.B.2: Pump Exposed to Pathogens, Allergens, Hazardous Substances Mitigated' : Claim :> premises {
                      doc
                      /*
                       * Corresponding Risk(s) to Health
                       *
                       * Trauma, Infection,
                       *
                       * Allergic response
                       *
                       * Potential Cause(s)
                       *
                       * Contamination due to spillage / exposure to toxins
                       *
                       * Battery leak
                       *
                       * Potential Cause(s)
                       *
                       * Contamination due to spillage / exposure to toxins
                       */

                      require PCARequirements::component_failure;

                      #Strategy <'S2.2.B.2'> 'Strategy 2.2.B.2: Don\'t expose to hazardous subtances, limit battery leakage' :> strategies {
                        requirement <'R2.2.B.2'> 'Rationale 2.2.B.2: Prevent exposure and limiting battery leakage mitigates hazardous subtances' : Rationale :> rationale;
                        requirement 'Battery failure won\'t harm patient' : Fact :> premises {
                          item 'Requirement R6.3.0(8): component_failure' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(8) Component Failure,
                             * ICE-PCA-Requirements.pdf#nameddest=component%20failure
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::component_failure,
                              PCAVerification::verify_component_failure);
                          }
                        }
                        requirement 'Hospital procedures prevent contamination' : Fact :> premises {
                          item 'Wet safety' : Reference :> evidence;
                        }
                      }
                    }
                    requirement <'C2.2.B.3'> 'Claim 2.2.B.3: Tampering mitigated' : Claim :> premises {
                      doc
                      /*
                       * (for example, by a
                       *
                       * patient during home use to adjust
                       *
                       * drug delivery)
                       */

                      #Strategy <'S2.2.B.3'> 'Strategy 2.2.B.3: Show tampering mitigated by pump features' :> strategies {
                        requirement <'R2.2.B.3'> 'Rationale 2.2.B.3: Must mitigate each different kind of tampering' : Rationale :> rationale;
                        requirement <'C2.2.B.3.1'> 'Claim 2.2.B.3.1: Unauthorized tampering of pump settings mitigated' : Claim :> premises {
                          doc
                          /*
                           * Pump settings defined on hard-to-fake label of drug container,
                           *
                           * Authentication of Rx on label
                           *
                           * Authentication of Clinician
                           */

                          require PCARequirements::prescription_authentication;

                          #Strategy <'S2.2.B.3.1'> 'Strategy 2.2.B.3.1: Pump setting can only be read from authenticated prescription on drug container label' :> strategies {
                            requirement <'R2.2.B.3.1'> 'Rationale 2.2.B.3.1: Can\'t tamper what can\'t be changed' : Rationale :> rationale;
                            requirement 'Prescriptions are read from drug container and authenticated' : Fact :> premises {
                              item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R7.1.0(3) Prescription Authentication,
                                 * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::prescription_authentication,
                                  PCAVerification::verify_prescription_authentication);
                              }
                              item 'Architecture: PCA_Security::Security' : Reference :> evidence {
                                :>> location = "iPCA_Security.sysml";
                                ref :>> artifacts = pump.func.security_subsystem;
                                comment
                                /*
                                 * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                                 * PCA_Security::Security is now pump.func.security_subsystem in
                                 * SysML.
                                 */
                              }
                              item 'Only authenticated prescription scanned from the drug container can be used' : Reference :> evidence {
                                :>> location = "PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCAVerification::verify_prescription_authentication,
                                  PCAVerification::verify_enter_prescription);
                              }
                            }
                          }
                        }
                        requirement <'C2.2.B.3.2'> 'Claim 2.2.B.3.2: Panel lock broken mitigated by having strong lock and case' : Claim :> premises {
                          doc
                          /*
                           * Lock must be hard to pick too
                           */

                          require PCARequirements::tamper_resistant_door;
                          require PCARequirements::pump_case;

                          #Strategy <'S2.2.B.3.2'> 'Strategy 2.2.B.3.2: Argue strong lock and case mitigates breakage' :> strategies {
                            requirement <'R2.2.B.3.2'> 'Rationale 2.2.B.3.2: Strong lock and case is hard to break' : Rationale :> rationale;
                            requirement 'PCA pump has strong lock and case' : Fact :> premises {
                              item 'Requirement R6.5.0(1): tamper_resistant_door' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.5.0(1) Tamper-Resistant Door,
                                 * ICE-PCA-Requirements.pdf#nameddest=tamper-resistant%20door
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::tamper_resistant_door,
                                  PCAVerification::verify_tamper_resistant_door);
                              }
                              item 'Requirement R6.5.0(4): pump_case' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.5.0(4) Pump Case,
                                 * ICE-PCA-Requirements.pdf#nameddest=pump%20case
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::pump_case,
                                  PCAVerification::verify_pump_case);
                              }
                            }
                          }
                        }
                        requirement <'C2.2.B.3.3'> 'Claim 2.2.B.3.3: Panel/door opened during insfusion mitigated by strong lock and case' : Claim :> premises {
                          require PCARequirements::tamper_resistant_door;
                          require PCARequirements::pump_case;

                          #Strategy <'S2.2.B.3.3'> 'Strategy 2.2.B.3.3: Argue strong lock and case mitigates door opening' :> strategies {
                            requirement <'R2.2.B.3.3'> 'Rationale 2.2.B.3.3: Strong lock and case makes door hard to open inappropriately' : Rationale :> rationale;
                            requirement 'PCA pump has strong lock and case' : Fact :> premises {
                              item 'Requirement R6.5.0(1): tamper_resistant_door' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.5.0(1) Tamper-Resistant Door,
                                 * ICE-PCA-Requirements.pdf#nameddest=tamper-resistant%20door
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::tamper_resistant_door,
                                  PCAVerification::verify_tamper_resistant_door);
                              }
                              item 'Requirement R6.5.0(4): pump_case' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.5.0(4) Pump Case,
                                 * ICE-PCA-Requirements.pdf#nameddest=pump%20case
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::pump_case,
                                  PCAVerification::verify_pump_case);
                              }
                            }
                          }
                        }
                        requirement <'C2.2.B.3.4'> 'Claim 2.2.B.3.4: Infusion cannot be started with open door' : Claim :> premises {
                          doc
                          /*
                           * Trace to use case and architecture
                           */

                          require PCARequirements::door_closed_and_locked;
                          require PCARequirements::open_door_alarm;

                          #Strategy <'S2.2.B.3.4'> 'Strategy 2.2.B.3.4: Argue that requiring the door to be closed makes tampering difficult' :> strategies {
                            requirement <'R2.2.B.3.4'> 'Rationale 2.2.B.3.4: Temperis is difficult when the door is closed' : Rationale :> rationale;
                            requirement 'Infusion can be started only when door is closed' : Fact :> premises {
                              item 'Requirement R6.5.0(2): door_closed_and_locked' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.5.0(2) Door Closed and Locked,
                                 * ICE-PCA-Requirements.pdf#nameddest=door%20closed%20and%20locked
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::door_closed_and_locked,
                                  PCAVerification::verify_door_closed_and_locked);
                              }
                            }
                            requirement 'Opening the door when infusing raises alarm' : Fact :> premises {
                              item 'Requirement R6.2.0(8): open_door_alarm' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.2.0(8) Open Door Alarm,
                                 * ICE-PCA-Requirements.pdf#nameddest=open%20door%20alarm
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::open_door_alarm,
                                  PCAVerification::verify_open_door_alarm);
                              }
                            }
                          }
                        }
                      }
                    }
                    requirement <'C2.2.B.4'> 'Claim 2.2.B.4: Non-human Interference mitigated' : Claim :> premises {
                      #Strategy <'S2.2.B.4'> 'Strategy 2.2.B.4: Mandate electromagnetic compatiblity and non-interference' :> strategies {
                        requirement <'R2.2.B.4'> 'Rationale 2.2.B.4: Electromagnetic compatibility mitigates interference' : Rationale :> rationale;
                        requirement <'C2.2.B.4.1'> 'Claim 2.2.B.4.1: Electromagnetic Interference Mitigated by Shielding of Case' : Claim :> premises {
                          doc
                          /*
                           * This should be added to the requirements
                           */

                          require PCARequirements::electromagnetically_compatible;

                          #Strategy <'S2.2.B.4.1'> 'Strategy 2.2.B.4.1: Argue shielding mitigates electrical interference' :> strategies {
                            requirement <'R2.2.B.4.1'> 'Rationale 2.2.B.4.1: Shielding mitigates electrical interference' : Rationale :> rationale;
                            requirement 'Compliant with standard IEC 60601-1-2 (2001)' : Fact :> premises {
                              doc
                              /*
                               * Medical Electrical Equipment, Part 1: General Requirements for
                               * Safety, 2. Collateral Standard: Electromagnetic Compatibility -
                               * Requirements and Tests
                               */

                              item 'Requirement R6.3.0(9): electromagnetically_compatible' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.3.0(9) Electromagnetically Compatible,
                                 * ICE-PCA-Requirements.pdf#nameddest=electromagnetically%20compatible
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::electromagnetically_compatible,
                                  PCAVerification::verify_electromagnetically_compatible);
                              }
                            }
                          }
                        }
                        requirement <'C2.2.B.4.2'> 'Claim 2.2.B.4.2: Electrostatic discharge mitigated by touch-screen and case design' : Claim :> premises {
                          require PCARequirements::electrostatic_discharge;

                          #Strategy <'S2.2.B.4.2'> 'Strategy 2.2.B.4.2: Argue reducing effects of electrostatic discharge mitigate interference' :> strategies {
                            requirement <'R2.2.B.4.2'> 'Rationale 2.2.B.4.2: Reducing effects of electrostatic discharge mitigate interference' : Rationale :> rationale;
                            requirement 'Effect of electrostatic discharge limited' : Fact :> premises {
                              item 'Requirement R6.3.0(10): electrostatic_discharge' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.3.0(10) Electrostatic Discharge,
                                 * ICE-PCA-Requirements.pdf#nameddest=electrostatic%20discharge
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::electrostatic_discharge,
                                  PCAVerification::verify_electrostatic_discharge);
                              }
                            }
                          }
                        }
                        requirement <'C2.2.B.4.3'> 'Claim 2.2.B.4.3: Interference from power mitigated by ferrite filter' : Claim :> premises {
                          require PCARequirements::filter_power_interference;

                          #Strategy <'S2.2.B.4.3'> 'Strategy 2.2.B.4.3: Argue reducing interference from power mitigates interference' :> strategies {
                            requirement <'R2.2.B.4.3'> 'Rationale 2.2.B.4.3: Reducing interference from power mitigates interference' : Rationale :> rationale;
                            requirement 'Pwer interference limited by ferrite filter' : Fact :> premises {
                              item 'Requirement R6.3.0(11): filter_power_interference' : Reference :> evidence {
                                doc
                                /*
                                 * Requirements document:  R6.3.0(11) Filter Power Interference,
                                 * ICE-PCA-Requirements.pdf#nameddest=filter%20power%20interference
                                 */

                                :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                                ref :>> artifacts = (
                                  PCARequirements::filter_power_interference,
                                  PCAVerification::verify_filter_power_interference);
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
                requirement <'C2.2.C'> 'Claim 2.2.C: Electrical hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table c in guidance
                   */

                  #Strategy <'S2.2.C'> 'Strategy 2.2.C: Induction over electrical hazards' :> strategies {
                    requirement <'R2.2.C'> 'Rationale 2.2.C: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 3 – Electrical Hazard Examples' : Information :> information {
                      item 'Table 3 – Electrical Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=15";
                      }
                    }
                    requirement <'C2.2.C.1'> 'Claim 2.2.C.1: Power supply overheating mitigated by shutting down if temperature gets too high' : Claim :> premises {
                      require PCARequirements::battery_backup;

                      #Strategy <'S2.2.C.1'> 'Strategy 2.2.C.1: No power supply overheating detection' :> strategies {
                        requirement <'R2.2.C.1'> 'Rationale 2.2.C.1: Let it fail and switch to battery backup' : Rationale :> rationale;
                        requirement 'Switch to battery backup upon power supply failure' : Fact :> premises {
                          item 'Requirement R6.3.0(1): battery_backup' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(1) Battery Backup,
                             * ICE-PCA-Requirements.pdf#nameddest=battery%20backup
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::battery_backup,
                              PCAVerification::verify_battery_backup,
                              PCAVerification::verify_battery_backup_design);
                          }
                          item 'Architecture: PCA_Power::power_control.imp' : Reference :> evidence {
                            :>> location = "iPCA_Power.sysml";
                            ref :>> artifacts = pump.func.power_subsystem.pwr;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Power.aadl's
                             * PCA_Power::power_control.imp is now pump.func.power_subsystem.pwr in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.2'> 'Claim 2.2.C.2: Backup Battery Charge Fault Mitigated by Detection and Reporting' : Claim :> premises {
                      require PCARequirements::low_battery_warning;
                      require PCARequirements::battery_failure_alarm;

                      #Strategy <'S2.2.C.2'> 'Strategy 2.2.C.2: Detect and report battery failure and low battery voltage' :> strategies {
                        requirement <'R2.2.C.2'> 'Rationale 2.2.C.2: Detecting and reporting battery problems mitigates their effect' : Rationale :> rationale;
                        requirement 'Battery problems are detected and reported' : Fact :> premises {
                          item 'Requirement R6.3.0(4): low_battery_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(4) Low-Battery Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=low-battery%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::low_battery_warning,
                              PCAVerification::verify_low_battery_warning,
                              PCAVerification::verify_low_battery_warning_design);
                          }
                          item 'Requirement R6.3.0(5): battery_failure_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(5) Battery Failure Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=battery%20failure%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::battery_failure_alarm,
                              PCAVerification::verify_battery_failure_alarm);
                          }
                          item 'Architecture: PCA_Power::power_control.imp' : Reference :> evidence {
                            :>> location = "iPCA_Power.sysml";
                            ref :>> artifacts = pump.func.power_subsystem.pwr;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Power.aadl's
                             * PCA_Power::power_control.imp is now pump.func.power_subsystem.pwr in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.3'> 'Claim 2.2.C.3: Supply voltage error mitiagetd by monitoring and reporting' : Claim :> premises {
                      require PCARequirements::voltage_out_of_range_warning;

                      #Strategy <'S2.2.C.3'> 'Strategy 2.2.C.3: Detect and report power supply voltage out-of-range' :> strategies {
                        requirement <'R2.2.C.3'> 'Rationale 2.2.C.3: Detecting and reporting power supply voltage out-of-range mitigates their effect' : Rationale :> rationale;
                        requirement 'Battery problems are detected and reported' : Fact :> premises {
                          item 'Requirement R6.3.0(6): voltage_out_of_range_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(6) Voltage Out-Of-Range Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=voltage%20out-of-range%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::voltage_out_of_range_warning,
                              PCAVerification::verify_voltage_out_of_range_warning);
                          }
                          item 'Architecture: PCA_Power::power_control.imp' : Reference :> evidence {
                            :>> location = "iPCA_Power.sysml";
                            ref :>> artifacts = pump.func.power_subsystem.pwr;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Power.aadl's
                             * PCA_Power::power_control.imp is now pump.func.power_subsystem.pwr in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.4'> 'Claim 2.2.C.4: Battery failure mitigated by detection and reporting' : Claim :> premises {
                      require PCARequirements::battery_failure_alarm;

                      #Strategy <'S2.2.C.4'> 'Strategy 2.2.C.4: Detect and report battery failure' :> strategies {
                        requirement <'R2.2.C.4'> 'Rationale 2.2.C.4: Detecting and reporting battery failures mitigates their effect' : Rationale :> rationale;
                        requirement 'Battery failures are detected and reported' : Fact :> premises {
                          item 'Requirement R6.3.0(5): battery_failure_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(5) Battery Failure Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=battery%20failure%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::battery_failure_alarm,
                              PCAVerification::verify_battery_failure_alarm);
                          }
                          item 'Architecture: PCA_Power::power_control.imp' : Reference :> evidence {
                            :>> location = "iPCA_Power.sysml";
                            ref :>> artifacts = pump.func.power_subsystem.pwr;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Power.aadl's
                             * PCA_Power::power_control.imp is now pump.func.power_subsystem.pwr in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.5'> 'Claim 2.2.C.5: Leakage current mitigated by isolating mains power' : Claim :> premises {
                      require PCARequirements::leakage_current;

                      #Strategy <'S2.2.C.5'> 'Strategy 2.2.C.5: Limit leakage current' :> strategies {
                        requirement <'R2.2.C.5'> 'Rationale 2.2.C.5: Limiting leakeage current mitigates its hazard' : Rationale :> rationale;
                        requirement 'Leakage current limited to 10 mA' : Fact :> premises {
                          item 'Requirement R6.3.0(7): leakage_current' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(7) Leakage Current,
                             * ICE-PCA-Requirements.pdf#nameddest=leakage%20current
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::leakage_current,
                              PCAVerification::verify_leakage_current);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.6'> 'Claim 2.2.C.6: Power supply circuit failure mitigated by detection and shut off' : Claim :> premises {
                      require PCARequirements::battery_backup;

                      #Strategy <'S2.2.C.6'> 'Strategy 2.2.C.6: No power supply circuit failure detection' :> strategies {
                        requirement <'R2.2.C.6'> 'Rationale 2.2.C.6: Let it fail and switch to battery backup' : Rationale :> rationale;
                        requirement 'Switch to battery backup upon power supply failure' : Fact :> premises {
                          item 'Requirement R6.3.0(1): battery_backup' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(1) Battery Backup,
                             * ICE-PCA-Requirements.pdf#nameddest=battery%20backup
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::battery_backup,
                              PCAVerification::verify_battery_backup,
                              PCAVerification::verify_battery_backup_design);
                          }
                          item 'Architecture: PCA_Power::power_control.imp' : Reference :> evidence {
                            :>> location = "iPCA_Power.sysml";
                            ref :>> artifacts = pump.func.power_subsystem.pwr;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Power.aadl's
                             * PCA_Power::power_control.imp is now pump.func.power_subsystem.pwr in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.C.7'> 'Claim 2.2.C.7: EMI from pump mitiageted by design' : Claim :> premises {
                      doc
                      /*
                       * and verified by EMI lab testing.
                       *
                       * Cite FCC limits on commercial site emissions
                       */

                      require PCARequirements::electromagnetically_compatible;

                      #Strategy <'S2.2.C.7'> 'Strategy 2.2.C.7: Argue shielding mitigates electrical interference' :> strategies {
                        requirement <'R2.2.C.7'> 'Rationale 2.2.C.7: Shielding mitigates electrical interference' : Rationale :> rationale;
                        requirement 'Compliant with standard IEC 60601-1-2 (2001)' : Fact :> premises {
                          doc
                          /*
                           * Medical Electrical Equipment, Part 1: General Requirements for Safety,
                           * 2. Collateral Standard: Electromagnetic Compatibility - Requirements
                           * and Tests
                           */

                          item 'Requirement R6.3.0(9): electromagnetically_compatible' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.3.0(9) Electromagnetically Compatible,
                             * ICE-PCA-Requirements.pdf#nameddest=electromagnetically%20compatible
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::electromagnetically_compatible,
                              PCAVerification::verify_electromagnetically_compatible);
                          }
                        }
                      }
                    }
                  }
                }
                requirement <'C2.2.D'> 'Claim 2.2.D: Hardware hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * Hardware hazards are those hazards related to the failure of a hardware
                   * component of the device.
                   *
                   * following Table D in guidance
                   */

                  #Strategy <'S2.2.D'> 'Strategy 2.2.D: Induction over hardware hazards' :> strategies {
                    requirement <'R2.2.D'> 'Rationale 2.2.D: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 4 – Hardware Hazard Examples' : Information :> information {
                      item 'Table 4 – Hardware Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=17";
                      }
                    }
                    requirement <'C2.2.D.1'> 'Claim 2.2.D.1: System Failure Mitigated by Safety Architecture' : Claim :> premises {
                      doc
                      /*
                       * Underdose Delay in therapy Incorrect therapy
                       *
                       * Malfunctioning component
                       *
                       * Synchronization error between pump components Watchdog failure
                       *
                       * Reliability specification not met
                       */

                      require PCARequirements::safety_architecture;

                      #Strategy <'S2.2.D.1'> 'Strategy 2.2.D.1: Argue that separate safety architecture detects and mitigates faults in operation' :> strategies {
                        requirement <'R2.2.D.1'> 'Rationale 2.2.D.1: Separate safety architecture detects and mitigates faults in operation' : Rationale :> rationale;
                        requirement 'PCA pump safety architecture mitigates system failure' : Fact :> premises {
                          item 'Requirement R6.1.0(1): safety_architecture' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.1.0(1) Safety Architecture,
                             * ICE-PCA-Requirements.pdf#nameddest=safety%20architecture
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::safety_architecture,
                              PCAVerification::verify_safety_architecture);
                          }
                          item 'Architecture: PCA_Safety::safety.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Safety.aadl's PCA_Safety::safety.imp
                             * is now pump.func.safety_subsystem in SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.D.2'> 'Claim 2.2.D.2: Network error mitigated by switching to stand-alone mode' : Claim :> premises {
                      require PCARequirements::stand_alone;

                      #Strategy <'S2.2.D.2'> 'Strategy 2.2.D.2: Argue that witching from ICE to stand alone is always safe' :> strategies {
                        requirement <'R2.2.D.2'> 'Rationale 2.2.D.2: Switching from ICE to stand alone is always safe' : Rationale :> rationale;
                        requirement 'PCA pump act as stand-alone device when its ICE network connection fails' : Fact :> premises {
                          item 'Requirement R5.7.0(6): stand_alone' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.5.0(6) Stand-Alone,
                             * ICE-PCA-Requirements.pdf#nameddest=stand-alone
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::stand_alone,
                              PCAVerification::verify_stand_alone);
                          }
                          item 'Architecture: PCA_Operation_Threads::ICE_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller.nit;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::ICE_thread.imp is now
                             * pump.func.communication_subsystem.network_controller.nit in SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.D.3'> 'Claim 2.2.D.3: Memory failure mitigated by error correction' : Claim :> premises {
                      require PCARequirements::continuous_fault_detection;
                      require PCARequirements::single_event_upsets;
                      require PCARequirements::masked_faults;
                      require PCARequirements::hardware_detected_faults;

                      #Strategy <'S2.2.D.3'> 'Strategy 2.2.D.3: Argue that error correction masks some memory errors' :> strategies {
                        requirement <'R2.2.D.3'> 'Rationale 2.2.D.3: Error correction masks some memory errors' : Rationale :> rationale;
                        requirement 'Continuous fault detection and correction masks memory errors' : Fact :> premises {
                          item 'Requirement R6.4.0(3): continuous_fault_detection' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(3) Continuous Fault-Detection,
                             * ICE-PCA-Requirements.pdf#nameddest=continuous%20fault-detection
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::continuous_fault_detection,
                              PCAVerification::verify_continuous_fault_detection);
                          }
                          item 'Requirement R6.4.0(4): single_event_upsets' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(4) Single-Event Upsets,
                             * ICE-PCA-Requirements.pdf#nameddest=single-event%20upsets
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::single_event_upsets,
                              PCAVerification::verify_single_event_upsets);
                          }
                          item 'Requirement R6.4.0(5): masked_faults' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(5) Masked Faults,
                             * ICE-PCA-Requirements.pdf#nameddest=masked%20faults
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::masked_faults,
                              PCAVerification::verify_masked_faults);
                          }
                          item 'Requirement R6.4.0(6): hardware_detected_faults' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(6) Hardware Detected Faults,
                             * ICE-PCA-Requirements.pdf#nameddest=hardware%20detected%20faults
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::hardware_detected_faults,
                              PCAVerification::verify_hardware_detected_faults);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.D.4'> 'Claim 2.2.D.4: False alarms are not hazards' : Claim :> premises {
                      #Strategy <'S2.2.D.4'> 'Strategy 2.2.D.4: Argue that false alarms are not hazards' :> strategies {
                        requirement <'R2.2.D.4'> 'Rationale 2.2.D.4: False alarms are annoying, and may cause alarm fatigue, but are not themselves hazards' : Rationale :> rationale;
                      }
                    }
                    requirement <'C2.2.D.5'> 'Claim 2.2.D.5: Missed alarm due to sensor failure mitigated by safety architecture' : Claim :> premises {
                      require PCARequirements::safety_architecture;
                      require PCARequirements::upstream_occlusion_alarm;
                      require PCARequirements::downstream_occlusion_alarm;
                      require PCARequirements::basal_over_infusion_alarm;
                      require PCARequirements::basal_under_infusion_warning;
                      require PCARequirements::bolus_over_infusion_alarm;
                      require PCARequirements::bolus_under_infusion_warning;
                      require PCARequirements::square_bolus_over_infusion_alarm;
                      require PCARequirements::square_bolus_under_infusion_warning;

                      #Strategy <'S2.2.D.5'> 'Strategy 2.2.D.5: Argue that separate safety architecture detects and mitigates sensor failure' :> strategies {
                        requirement <'R2.2.D.5'> 'Rationale 2.2.D.5: Separate safety architecture detects and mitigates sensor failure by continuously monitoring sensors and sounding alarm upon failure' : Rationale :> rationale;
                        requirement 'PCA pump safety architecture mitigates sensor failure by monitoring and alarm if failed' : Fact :> premises {
                          item 'Requirement R6.1.0(1): safety_architecture' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.1.0(1) Safety Architecture,
                             * ICE-PCA-Requirements.pdf#nameddest=safety%20architecture
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::safety_architecture,
                              PCAVerification::verify_safety_architecture);
                          }
                          item 'Architecture: PCA_Safety::safety.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Safety.aadl's PCA_Safety::safety.imp
                             * is now pump.func.safety_subsystem in SysML.
                             */
                          }
                          item 'Requirement R6.2.0(4): upstream_occlusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.2.0(4) Upstream Occlusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=upstream%20occlusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::upstream_occlusion_alarm,
                              PCAVerification::verify_upstream_occlusion_alarm);
                          }
                          item 'Requirement R6.2.0(5): downstream_occlusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.2.0(5) Downstream Occlusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=downstream%20occlusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::downstream_occlusion_alarm,
                              PCAVerification::verify_downstream_occlusion_alarm);
                          }
                        }
                        requirement 'Flow sensor failure detected and warning or alarm issued' : Fact :> premises {
                          item 'Requirement R5.4.0(2): basal_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(2) Basal Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(3): basal_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(3) Basal Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(4): bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(4) Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(5): bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(5) Bolus Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(6): square_bolus_over_infusion_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(6) Square Bolus Over-Infusion Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20over-infusion%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate);
                          }
                          item 'Requirement R5.4.0(7): square_bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(7) Square Bolus Under-Infusion
                             * Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                          item 'Architecture: PCA_Alarm::Flow_Rate_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem.alarm_process.flow_rate;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Alarm.aadl's
                             * PCA_Alarm::Flow_Rate_Checker.imp is now
                             * pump.func.safety_subsystem.alarm_process.flow_rate in SysML.
                             */
                          }
                          item 'SFT: Force variance of flow rate, check if appropriat alarm or warning is railed' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_basal_over_infusion_alarm,
                              PCAVerification::verify_basal_over_infusion_alarm_immediate,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate,
                              PCAVerification::verify_bolus_over_infusion_alarm,
                              PCAVerification::verify_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate,
                              PCAVerification::verify_square_bolus_over_infusion_alarm,
                              PCAVerification::verify_square_bolus_over_infusion_alarm_immediate,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.D.6'> 'Claim 2.2.D.6: Incorrect dose mitigated by Rx on label, authenticated' : Claim :> premises {
                      require PCARequirements::prescription_authentication;
                      require PCARequirements::drugs_package_label;

                      #Strategy <'S2.2.D.6'> 'Strategy 2.2.D.6: Scanning and authenticating the prescription from the label on the drug container obviates many mechanical and use hazards' :> strategies {
                        requirement <'R2.2.D.6'> 'Rationale 2.2.D.6: Scanning prescription avoids entry errors; authentication mitigates hazard the label is mis-read' : Rationale :> rationale;
                        requirement 'Prescriptions are scanned from drug label' : Fact :> premises {
                          item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(3) Prescription Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::prescription_authentication,
                              PCAVerification::verify_prescription_authentication);
                          }
                          item 'Requirement R5.10.0(3): drugs_package_label' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.1.0(3) Scan Drug's Package Label,
                             * ICE-PCA-Requirements.pdf#nameddest=drug's%20package%20label
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::drugs_package_label,
                              PCAVerification::verify_drugs_package_label);
                          }
                          item 'Architecture: PCA_Mechanical::scanner.imp' : Reference :> evidence {
                            :>> location = "iPCA_Operation.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.scanner;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Mechanical.aadl's
                             * PCA_Mechanical::scanner.imp is now
                             * pump.func.operation_subsystem.scanner in SysML.
                             */
                          }
                          item 'Architecture: PCA_Security::security.imp' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security.imp is now pump.func.security_subsystem in
                             * SysML.
                             */
                          }
                          item 'SFT: read prescription from label, check authentication' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_drugs_package_label,
                              PCAVerification::verify_prescription_authentication);
                          }
                        }
                      }
                    }
                  }
                }
                requirement <'C2.2.E'> 'Claim 2.2.E: Software hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table E in guidance
                   */

                  #Strategy <'S2.2.E'> 'Strategy 2.2.E: Induction over software hazards' :> strategies {
                    requirement <'R2.2.E'> 'Rationale 2.2.E: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 5 – Software Hazard Examples' : Information :> information {
                      item 'Table 5 – Software Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=18";
                      }
                    }
                    requirement <'C2.2.E.1'> 'Claim 2.2.E.1: Data errors in event and fault logs are mitigated by fault masking and sending event reports to ICE as they occur' : Claim :> premises {
                      require PCARequirements::continuous_fault_detection;
                      require PCARequirements::single_event_upsets;
                      require PCARequirements::masked_faults;
                      require PCARequirements::hardware_detected_faults;
                      require PCARequirements::network_alarms;

                      #Strategy <'S2.2.E.1'> 'Strategy 2.2.E.1: Argue fault masking and redundant recording mitigate data errors' :> strategies {
                        requirement <'R2.2.E.1'> 'Rationale 2.2.E.1: Memory error correction masks many data errors, sending event to ICE as they occur provides redundant backup' : Rationale :> rationale;
                        requirement 'Continuous fault detection and correction masks memory errors' : Fact :> premises {
                          item 'Requirement R6.4.0(3): continuous_fault_detection' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(3) Continuous Fault-Detection,
                             * ICE-PCA-Requirements.pdf#nameddest=continuous%20fault-detection
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::continuous_fault_detection,
                              PCAVerification::verify_continuous_fault_detection);
                          }
                          item 'Requirement R6.4.0(4): single_event_upsets' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(4) Single-Event Upsets,
                             * ICE-PCA-Requirements.pdf#nameddest=single-event%20upsets
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::single_event_upsets,
                              PCAVerification::verify_single_event_upsets);
                          }
                          item 'Requirement R6.4.0(5): masked_faults' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(5) Masked Faults,
                             * ICE-PCA-Requirements.pdf#nameddest=masked%20faults
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::masked_faults,
                              PCAVerification::verify_masked_faults);
                          }
                          item 'Requirement R6.4.0(6): hardware_detected_faults' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R6.4.0(6) Hardware Detected Faults,
                             * ICE-PCA-Requirements.pdf#nameddest=hardware%20detected%20faults
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::hardware_detected_faults,
                              PCAVerification::verify_hardware_detected_faults);
                          }
                          item 'Architecture: PCA_Safety::error_detector.imp' : Reference :> evidence {
                            :>> location = "iPCA_Hardware.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem.error_detect;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Safety.aadl's
                             * PCA_Safety::error_detector.imp is now
                             * pump.func.safety_subsystem.error_detect in SysML.
                             */
                          }
                          item 'Architecture: PCA_Pump::PCA_memory.imp' : Reference :> evidence {
                            :>> location = "iPCA_Hardware.sysml";
                            ref :>> artifacts = (pump.board.cpu.ram, pump.board.cpu.rom);
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Pump.aadl's PCA_Pump::PCA_memory.imp
                             * is now pump.board.cpu.ram and pump.board.cpu.rom in SysML.
                             */
                          }
                        }
                        requirement 'Sending events to ICE provides another copy of data if corrupted or lost in device' : Fact :> premises {
                          item 'Requirement R5.7.0(2): network_alarms' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(2) ICE Alarms,
                             * ICE-PCA-Requirements.pdf#nameddest=ICE%20alarms
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_alarms,
                              PCAVerification::verify_network_alarms);
                          }
                          item 'Architecture: PCA_System::ice_bus_adaptor.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_System.aadl's
                             * PCA_System::ice_bus_adaptor.imp is now
                             * pump.func.communication_subsystem.network_controller in SysML.
                             */
                          }
                          item 'Architecture: PCA_Operation_Threads::ICE_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller.nit;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::ICE_thread.imp is now
                             * pump.func.communication_subsystem.network_controller.nit in SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.E.2'> 'Claim 2.2.E.2: Software runtime errors mitigated by proving program correctness and avoiding problematic software functions' : Claim :> premises {
                      #Strategy <'S2.2.E.2'> 'Strategy 2.2.E.2: Argue avoiding problematic software function prevents problems from them and that correctness proof enhance confidence that software meets it specification' :> strategies {
                        requirement <'R2.2.E.2'> 'Rationale 2.2.E.2: Avoiding problematic software function prevents problems from them and that correctness proof enhance confidence that software meets it specification' : Rationale :> rationale;
                        requirement 'No buffers are used so cannot overflow' : Fact :> premises {
                          item 'Can\'t reference the absence of something' : Reference :> evidence;
                        }
                        requirement 'No dynamic memory allocation or pointers are used, so the can\'t be null' : Fact :> premises {
                          item 'Can\'t reference the absence of something' : Reference :> evidence;
                        }
                        requirement 'No memory is allocated, so it can\'t leak' : Fact :> premises {
                          item 'Can\'t reference the absence of something' : Reference :> evidence;
                        }
                        requirement 'All variables are initialized in their declaration' : Fact :> premises {
                          item 'Examine variable declarations in every thread' : Reference :> evidence;
                        }
                        requirement 'No dynamic libraries are used so cannot be incorrect' : Fact :> premises {
                          item 'Can\'t reference the absence of something' : Reference :> evidence;
                        }
                      }
                    }
                    requirement <'C2.2.E.3'> 'Claim 2.2.E.3: Corrupted Infusion Commands mitigated by limiting their possible function' : Claim :> premises {
                      require PCARequirements::network_KVO_rate;
                      require PCARequirements::network_inactivate_alarms;

                      #Strategy <'S2.2.E.3'> 'Strategy 2.2.E.3: Argue limiting ICE commands to safe operations precludes their corrruption' :> strategies {
                        requirement <'R2.2.E.3'> 'Rationale 2.2.E.3: ICE can only suspend infusion or inactivate alarms which cannot cause harm' : Rationale :> rationale;
                        requirement 'ICE commands limited to suspend infusion and alarm inactivation' : Fact :> premises {
                          item 'Requirement R5.7.0(4): network_KVO_rate' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(4) ICE KVO Rate,
                             * ICE-PCA-Requirements.pdf#nameddest=cICE%20KVO%20rate
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_KVO_rate,
                              PCAVerification::verify_network_KVO_rate);
                          }
                          item 'Requirement R5.7.0(7): network_inactivate_alarms' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(7) ICE Inactivate Alarms,
                             * ICE-PCA-Requirements.pdf#nameddest=ICE%20inactivate%20alarms
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_inactivate_alarms,
                              PCAVerification::verify_network_inactivate_alarms);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.E.4'> 'Claim 2.2.E.4: Pump could not be silenced by alarm inactivation' : Claim :> premises {
                      #Strategy <'S2.2.E.4'> 'Strategy 2.2.E.4: Unplug pump from power, and defenestrate it' :> strategies {
                        requirement <'R2.2.E.4'> 'Rationale 2.2.E.4: Thowing the alarming device out the window may not silence alarms, but you won\'t hear it so louldy any more' : Rationale :> rationale;
                      }
                    }
                    requirement <'C2.2.E.5'> 'Claim 2.2.E.5: Incorrect Software mitigated by version control' : Claim :> premises {
                      #Strategy <'S2.2.E.5'> 'Strategy 2.2.E.5: Proper version control prevents incorrect software versions or updates to be fielded' :> strategies {
                        requirement <'R2.2.E.5'> 'Rationale 2.2.E.5: FDA Quality System Regulation requires proper version control' : Rationale :> rationale;
                        requirement 'Version control is a business process issue (wet safety) that cannot be mitigated by device design' : Claim :> premises;
                      }
                    }
                    requirement <'C2.2.E.6'> 'Claim 2.2.E.6: Incorrect drug library loaded mitigated by authentication' : Claim :> premises {
                      require PCARequirements::drug_library_authentication;

                      #Strategy <'S2.2.E.6'> 'Strategy 2.2.E.6: Argue that drug library authentication mitigates mistakes and deliberate forgery' :> strategies {
                        requirement <'R2.2.E.6'> 'Rationale 2.2.E.6: Drug library authentication makes it difficut to install an incorrent drug library' : Rationale :> rationale;
                        requirement 'Drug libraries are authenticated' : Fact :> premises {
                          item 'Requirement R7.1.0(4): drug_library_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(4) Drug Library Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=drug%20library%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::drug_library_authentication,
                              PCAVerification::verify_drug_library_authentication);
                          }
                          item 'Architecture: PCA_Security::security.imp' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security.imp is now pump.func.security_subsystem in
                             * SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.E.7'> 'Claim 2.2.E.7: Failure to install software updates mitigated by manufacturer and hospital process' : Claim :> premises {
                      #Strategy <'S2.2.E.7'> 'Strategy 2.2.E.7: Proper version control prevents incorrect software versions or updates to be fielded' :> strategies {
                        requirement <'R2.2.E.7'> 'Rationale 2.2.E.7: FDA Quality System Regulation requires proper version control' : Rationale :> rationale;
                        requirement 'Version control is a business process issue (wet safety) that cannot be mitigated by device design' : Claim :> premises;
                      }
                    }
                  }
                }
                requirement <'C2.2.F'> 'Claim 2.2.F: Mechanical hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table F in guidance
                   */

                  #Strategy <'S2.2.F'> 'Strategy 2.2.F: Induction over mechanical hazards' :> strategies {
                    requirement <'R2.2.F'> 'Rationale 2.2.F: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 6 – Mechanical Hazard Examples' : Information :> information {
                      item 'Table 6 – Mechanical Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=12";
                      }
                    }
                    requirement <'C2.2.F.1'> 'Claim 2.2.F.1: Unable to set dose mitigated by scanning Rx from label' : Claim :> premises {
                      require PCARequirements::prescription_authentication;
                      require PCARequirements::drugs_package_label;

                      #Strategy <'S2.2.F.1'> 'Strategy 2.2.F.1: Scanning and authenticating the prescription from the label on the drug container obviates many mechanical and use hazards' :> strategies {
                        requirement <'R2.2.F.1'> 'Rationale 2.2.F.1: Scanning prescription avoids entry errors; authentication mitigates hazard the label is mis-read' : Rationale :> rationale;
                        requirement 'Prescriptions are scanned from drug label' : Fact :> premises {
                          item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(3) Prescription Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::prescription_authentication,
                              PCAVerification::verify_prescription_authentication);
                          }
                          item 'Requirement R5.10.0(3): drugs_package_label' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.1.0(3) Scan Drug's Package Label,
                             * ICE-PCA-Requirements.pdf#nameddest=drug's%20package%20label
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::drugs_package_label,
                              PCAVerification::verify_drugs_package_label);
                          }
                          item 'Architecture: PCA_Mechanical::scanner.imp' : Reference :> evidence {
                            :>> location = "iPCA_Operation.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.scanner;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Mechanical.aadl's
                             * PCA_Mechanical::scanner.imp is now
                             * pump.func.operation_subsystem.scanner in SysML.
                             */
                          }
                          item 'Architecture: PCA_Security::security.imp' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security.imp is now pump.func.security_subsystem in
                             * SysML.
                             */
                          }
                          item 'SFT: read prescription from label, check authentication' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_drugs_package_label,
                              PCAVerification::verify_prescription_authentication);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.F.2'> 'Claim 2.2.F.2: Failure to alarm by broken speaker mitigated by alarm through ICE and audible test' : Claim :> premises {
                      require PCARequirements::sound_of_audible_alarm;
                      require PCARequirements::network_alarms;

                      #Strategy 'Argue that audible test ensures speaker works when beginning infusion, and that alarms through ICE mitigate sound failure during operation' :> strategies {
                        requirement 'Audible test ensure initially working speaker; ICE alarm mitigates failure during operation' : Rationale :> rationale;
                        requirement 'Audible test ensures working speaker when starting infusion' : Fact :> premises {
                          item 'Requirement R5.5.0(19): sound_of_audible_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(19) Confirm Sound of Audible Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=sound%20of%20audible%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::sound_of_audible_alarm,
                              PCAVerification::verify_sound_of_audible_alarm);
                          }
                        }
                        requirement 'Redundant alarm when connected to ICE' : Fact :> premises {
                          item 'Requirement R5.7.0(2): network_alarms' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(2) ICE alarms,
                             * ICE-PCA-Requirements.pdf#nameddest=ICE%20alarms
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_alarms,
                              PCAVerification::verify_network_alarms);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.F.3'> 'Claim 2.2.F.3: Broken power cord mitigated by eletrocuting users' : Claim :> premises {
                      #Strategy 'Argue dead users won\'t use PCA Pump with broken power cord again' :> strategies {
                        doc
                        /*
                         * Yes, this is a joke.
                         */

                        requirement 'Dead men infuse no drug' : Rationale :> rationale;
                      }
                    }
                    requirement <'C2.2.F.4'> 'Claim 2.2.F.4: Pump motor failure mitigated by alarm upon pump stopping' : Claim :> premises {
                      require PCARequirements::basal_under_infusion_warning;
                      require PCARequirements::bolus_under_infusion_warning;
                      require PCARequirements::square_bolus_under_infusion_warning;

                      #Strategy <'S2.2.F.5'> 'Strategy 2.2.F.5 Argue that alarm mitigates failure' :> strategies {
                        requirement <'R2.2.F.5'> 'Rationale 2.2.F.5 When notified of pump failure by alarm, clinician can substitute working pump' : Rationale :> rationale;
                        requirement 'Under-infusion warning when pump stops' : Fact :> premises {
                          item 'Requirement R5.4.0(3): basal_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(3) Basal Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=basal%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning,
                              PCAVerification::verify_basal_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(5): bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(5) Bolus Under-Infusion Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate);
                          }
                          item 'Requirement R5.4.0(7): square_bolus_under_infusion_warning' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(7) Square Bolus Under-Infusion
                             * Warning,
                             * ICE-PCA-Requirements.pdf#nameddest=square%20bolus%20under-infusion%20warning
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                          item 'Architecture: PCA_Alarm::Flow_Rate_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Safety.sysml";
                            ref :>> artifacts = pump.func.safety_subsystem.alarm_process.flow_rate;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Alarm.aadl's
                             * PCA_Alarm::Flow_Rate_Checker.imp is now
                             * pump.func.safety_subsystem.alarm_process.flow_rate in SysML.
                             */
                          }
                          item 'SFT: artificially force pump stoppage, check for warning(s)' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_basal_under_infusion_warning_immediate,
                              PCAVerification::verify_bolus_under_infusion_warning_immediate,
                              PCAVerification::verify_square_bolus_under_infusion_warning_immediate);
                          }
                        }
                      }
                    }
                  }
                }
                requirement <'C2.2.G'> 'Claim 2.2.G: Biological and chemical hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table G in guidance
                   */

                  #Strategy <'S2.2.G'> 'Strategy 2.2.G: Biological and chemical hazards are mitigated by using biocompatible materials, and proper procedure' :> strategies {
                    requirement <'R2.2.G'> 'Rationale 2.2.G: These are mostly \'wet\' safety hazards, or material issues unrelated to system design' : Rationale :> rationale {
                      doc
                      /*
                       * Wet safety hazards arise from human misuse of the product, few of which can
                       * be mitigated by dry safety features.  Therefore, mitigation of many misuse
                       * hazards can only be procedural, addressed by clinician training and
                       * restriction to authenticated users.
                       *
                       * The exception is reminding to flush, and adapt priming functionality to do
                       * something similar with cleaning fluid after use.
                       */
                    }
                    item 'Table 7 – Biological and Chemical Hazard Examples' : Information :> information {
                      item 'Table 7 – Biological and Chemical Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=20";
                      }
                    }
                    requirement <'C2.2.G.1'> 'Claim 2.2.G.1: Hazard of inadequate device cleaning mitigated by user training and certification' : Claim :> premises;
                    requirement <'C2.2.G.2'> 'Claim 2.2.G.2: Hazard of contamination by blood or leaking fluid mitigated by proper cleaning' : Claim :> premises;
                    requirement <'C2.2.G.3'> 'Claim 2.2.G.3: Hazard of failure to flush mitigated by control panel message reminder' : Claim :> premises;
                    requirement <'C2.2.G.4'> 'Claim 2.2.G.4: Hazard of pump connected to non-sterile infusion sets mitigated by training and certification' : Claim :> premises;
                    requirement <'C2.2.G.5'> 'Claim 2.2.G.5: Hazard of packaging of the pump is damaged prior to its use mitigated by receiving inspection' : Claim :> premises;
                    requirement <'C2.2.G.6'> 'Claim 2.2.G.6: Hazard of patient allergy to the infusion set or infusion set adhesive by knowing allergies of patient and comparing with material of infusion set' : Claim :> premises;
                    requirement <'C2.2.G.7'> 'Claim 2.2.G.7: Hazard of clinician fails to rotate infusion sites as recommended mitigated by training and certification' : Claim :> premises;
                    requirement <'C2.2.G.8'> 'Claim 2.2.G.8: Hazard of chemical precipitation inside the delivery path mitigated by cleaning and material compatibility' : Claim :> premises;
                    requirement <'C2.2.G.9'> 'Claim 2.2.G.9: Hazard of physical damage to pump from Inadequate device cleaning or disinfection mitigated by user training' : Claim :> premises;
                  }
                }
                requirement <'C2.2.H'> 'Claim 2.2.H: Use hazards have been mitigated' : Claim :> premises {
                  doc
                  /*
                   * following Table H in FDA guidance
                   */

                  #Strategy <'S2.2.H'> 'Strategy 2.2.H: Induction over use hazards' :> strategies {
                    requirement <'R2.2.H'> 'Rationale 2.2.H: Mitigation of each hazard adds confidence to safety' : Rationale :> rationale;
                    item 'Table 8 – Use Hazard Examples' : Information :> information {
                      item 'Table 8 – Use Hazard Examples' : Reference :> evidence {
                        :>> location = "IPGeneraGuidance.pdf#page=22";
                      }
                    }
                    requirement <'C2.2.H.1'> 'Claim 2.2.H.1: The hazard of user not understanding how to initiate pump operation is mitigated by clinician authentication and training' : Claim :> premises {
                      require PCARequirements::clinician_authentication;
                      require PCARequirements::labeling;

                      #Strategy 'Mitigation 2.2.H.1: Clinician authentication and clinician training' :> strategies {
                        requirement <'R2.2.H.1'> 'Rationale 2.2.H.1: Authentication prevents use by untrained persons' : Rationale :> rationale;
                        requirement 'Clinicians are authenticated before use allowed' : Fact :> premises {
                          item 'Requirement R7.1.0(1): clinician_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(1) Clinician Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=clinician%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::clinician_authentication,
                              PCAVerification::verify_clinician_authentication);
                          }
                          item 'Architecture: PCA_Security::Security' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::Security is now pump.func.security_subsystem in SysML.
                             */
                          }
                          item 'System Feture Test: Pump can only be operated by authenticated clinician' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_clinician_authentication;
                          }
                        }
                        requirement 'Clinicians are properly trained' : Fact :> premises {
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Labeling: Clinicians using the device must be
                             * trained; only trained clinicians may be authenticated.
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.2'> 'Claim 2.2.H.2: Incorrect prescription mitigated by prescription authentication' : Claim :> premises {
                      require PCARequirements::prescription_authentication;

                      #Strategy <'S2.2.H.2'> 'Strategy 2.2.H.2: Having prescription electronically read from drug container, and authenticated ensures the prescription from the pharmacy is used during operation' :> strategies {
                        requirement <'R2.2.H.2'> 'Rationale 2.2.H.2: Reading Rx from drug container precludes mistakes in entry, and authentication precludes deliberate mis-entry' : Rationale :> rationale;
                        requirement 'Prescriptions are read from drug container and authenticated' : Fact :> premises {
                          item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(3) Prescription Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::prescription_authentication,
                              PCAVerification::verify_prescription_authentication);
                          }
                          item 'Architecture: PCA_Security::Security' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::Security is now pump.func.security_subsystem in SysML.
                             */
                          }
                          item 'SFT 2.2.H.2: Only authenticated prescription scanned from the drug container can be used' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_prescription_authentication,
                              PCAVerification::verify_enter_prescription);
                          }
                        }
                        requirement 'Physician prescribes correctly' : Fact :> premises {
                          item 'Physician education, experience, and judgement' : Reference :> evidence;
                        }
                        requirement 'Pharmacy fills prescription correctly, and attaches correct label' : Fact :> premises {
                          item 'Pharmacist education, training, and judgement' : Reference :> evidence;
                          item 'Hospital procedures for prescribing, transmitting and filling prescriptions' : Reference :> evidence;
                        }
                      }
                    }
                    requirement <'C2.2.H.3'> 'Claim 2.2.H.3: The hazard that infusion is stopped prematurely can only be mitigated by proper procedure' : Claim :> premises {
                      require PCARequirements::stop_button;
                      require PCARequirements::stop_infusion;
                      require PCARequirements::start_button;
                      require PCARequirements::resume_infusion;

                      #Strategy <'S2.2.H.3'> 'Strategy 2.2.H.3: Anyone can press the Stop Button to halt infusion' :> strategies {
                        requirement <'R2.2.H.3'> 'Rationale 2.2.H.3: Necessity to allow halting of infusion when (possibly) unsafe make the risk that infusion is stopped prematurely unpreventable' : Rationale :> rationale;
                        requirement 'Stop button halts infusion' : Fact :> premises {
                          item 'Requirement R5.5.0(5): stop_button' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(6) Stop Button,
                             * ICE-PCA-Requirements.pdf#nameddest=stop%20button
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::stop_button,
                              PCAVerification::verify_stop_button);
                          }
                          item 'Requirement R5.5.0(6): stop_infusion' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(7) Stop Infusion,
                             * ICE-PCA-Requirements.pdf#nameddest=stop%20infusion
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::stop_infusion,
                              PCAVerification::verify_stop_infusion);
                          }
                          item 'PCA_Control_Panel::ui_thread' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::ui_thread is now
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                        }
                        requirement 'Start button resumes infusion' : Fact :> premises {
                          item 'Requirement R5.5.0(2): start_button' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(2) Start Button,
                             * ICE-PCA-Requirements.pdf#nameddest=start%20button
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::start_button,
                              PCAVerification::verify_start_button);
                          }
                          item 'Requirement R5.5.0(22): resume_infusion' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(22) Resume Infusion,
                             * ICE-PCA-Requirements.pdf#nameddest=resume%20infusion
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::resume_infusion,
                              PCAVerification::verify_resume_infusion);
                          }
                          item 'PCA_Control_Panel::ui_thread' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::ui_thread is now
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.4'> 'Claim 2.2.H.4: The hazard that the user fails to detect notifications is mitigated' : Claim :> premises {
                      require PCARequirements::sound_of_audible_alarm;
                      require PCARequirements::issue_alarms_and_warnings;
                      require PCARequirements::sound_alarm;
                      require PCARequirements::inactivate_audible_alarms_indefinitely;
                      require PCARequirements::inactivate_audible_alarms_temporarily;
                      require PCARequirements::auditory_volume;

                      #Strategy <'S2.2.H.4'> 'Strategy 2.2.H.4: Pump makes audible alarms, which are heard by clinician(s), and not ignored' :> strategies {
                        requirement <'R2.2.H.4'> 'Rationale 2.2.H.4: To detect audible notification they must be heard and not ignored' : Rationale :> rationale;
                        requirement <'C2.2.H.4.1'> 'Claim 2.2.H.4.1: Alarm fatigue is avoided by only raising necessary alarms' : Claim :> premises {
                          #Strategy <'S2.2.H.1'> 'Strategy 2.2.H.1: This is an unverifiable claim' :> strategies {
                            :>> isCounter = true;

                            requirement 'Definition of necessary alarm is inherently subjective, and alarm fatigue can only be judged by those who hear the alarms' : Rationale :> rationale;
                          }
                        }
                        requirement 'Audio test ensures pump can sound alarms' : Fact :> premises {
                          item 'Requirement R5.5.0(19): sound_of_audible_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(19) Sound of Audible Alarm Test,
                             * ICE-PCA-Requirements.pdf#nameddest=sound%20of%20audible%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::sound_of_audible_alarm,
                              PCAVerification::verify_sound_of_audible_alarm);
                          }
                          item 'Architecture: PCA_Control_Panel::pca_speaker' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.audible;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::pca_speaker is now
                             * pump.func.gui_subsystem.control_panel.audible in SysML.
                             */
                          }
                          item 'Architecture: PCA_Boss::Boss_Thread.imp => UC1_2_make_sound EC17_audio_fail' : Reference :> evidence {
                            :>> location = "iPCA_Boss.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.operation_process.operation_threads.boss;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Boss.aadl's PCA_Boss::Boss_Thread.imp
                             * => UC1_2_make_sound EC17_audio_fail is now
                             * pump.func.operation_subsystem.operation_process.operation_threads.boss
                             * in SysML.
                             */
                          }
                        }
                        requirement 'Issues alarms and warnings' : Fact :> premises {
                          item 'Requirement R5.4.0(1): issue_alarms_and_warnings' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.0(1) Issue Alarms and Warnings,
                             * ICE-PCA-Requirements.pdf#nameddest=issue%20alarms%20and%20warnings
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::issue_alarms_and_warnings,
                              PCAVerification::verify_issue_alarms_and_warnings);
                          }
                        }
                        requirement 'Audibly sounds alarms' : Fact :> premises {
                          item 'Requirement R5.5.0(12): sound_alarm' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(12) Sound Alarm,
                             * ICE-PCA-Requirements.pdf#nameddest=sound%20alarm
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::sound_alarm,
                              PCAVerification::verify_sound_alarm);
                          }
                          item 'Architecture: PCA_Control_Panel::pca_speaker' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.audible;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::pca_speaker is now
                             * pump.func.gui_subsystem.control_panel.audible in SysML.
                             */
                          }
                        }
                        requirement 'Alarms can be inactivated' : Fact :> premises {
                          doc
                          /*
                           * Because alarms can be inactivated, they may not be heard.
                           */

                          item 'Requirement R5.5.0(14): inactivate_audible_alarms_indefinitely' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R4.4.0(14) Inactivate Audible Alarms
                             * Indefinitely,
                             * ICE-PCA-Requirements.pdf#nameddest=inactivate%20audible%20alarms%20indefinitely
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::inactivate_audible_alarms_indefinitely,
                              PCAVerification::verify_inactivate_audible_alarms_indefinitely);
                          }
                          item 'Requirement R5.5.0(15): inactivate_audible_alarms_temporarily' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R4.4.0(15) Inactivate Audible Alarms
                             * Temporarily,
                             * ICE-PCA-Requirements.pdf#nameddest=inactivate%20audible%20alarms%20temporarily
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::inactivate_audible_alarms_temporarily,
                              PCAVerification::verify_inactivate_audible_alarms_temporarily);
                          }
                        }
                        requirement <'C2.2.H.4.2'> 'Claim 2.2.H.4.2: Background noise will not cause user(s) to fail to detect notification(s)' : Claim :> premises {
                          #Strategy <'S2.2.H.4.2'> 'Strategy 2.2.H.4.2: Background noise is a function of place of use' :> strategies {
                            :>> isCounter = true;

                            requirement <'R2.2.H.4.2'> 'Rationale 2.2.H.4.2: This claim is unverifiable' : Rationale :> rationale;
                          }
                        }
                        requirement 'Alarms will be loud enough' : Fact :> premises {
                          item 'Requirement R5.4.3(2): auditory_volume' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(2) Auditory Volume,
                             * ICE-PCA-Requirements.pdf#nameddest=auditory%20volume
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::auditory_volume,
                              PCAVerification::verify_auditory_volume);
                          }
                          item 'Architecture: PCA_Control_Panel::pca_speaker' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.audible;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::pca_speaker is now
                             * pump.func.gui_subsystem.control_panel.audible in SysML.
                             */
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.5'> 'Claim 2.2.H.5: The wrong drug hazard has been mitigated by authenticating Rx.' : Claim :> premises {
                      require PCARequirements::prescription_authentication;

                      #Strategy 'Trace mitigation to requirements, architecture, SFT' :> strategies {
                        requirement 'Tracing is how the fact of mitigation is established' : Rationale :> rationale;
                        requirement 'Trace Mitigation to Architecture' : Fact :> premises {
                          item 'PCA_Security::security' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security is now pump.func.security_subsystem in SysML.
                             */
                          }
                        }
                        requirement 'Trace Mitigation to Test' : Fact :> premises {
                          item 'Prescription Authentication Test' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_prescription_authentication;
                          }
                        }
                        requirement 'Trace Mitigation to Requirements' : Fact :> premises {
                          item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(3) Prescription Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::prescription_authentication,
                              PCAVerification::verify_prescription_authentication);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.6'> 'Claim 2.2.H.6: Physical set up is correct' : Claim :> premises {
                      require PCARequirements::clinician_authentication;
                      require PCARequirements::labeling;

                      #Strategy 'Mitigation 2.2.H.6: Physical set up, such as routing of tubing or selection of appropriate tubing set cannot be assured' :> strategies {
                        :>> isCounter = true;

                        requirement <'R2.2.H.6'> 'Rationale 2.2.H.6: Clinicians administering PCA must do it right; nothing in pump design can help' : Rationale :> rationale;
                        requirement 'Clinicians are authenticated before use allowed' : Fact :> premises {
                          item 'Requirement R7.1.0(1): clinician_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Clinician Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=clinician%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::clinician_authentication,
                              PCAVerification::verify_clinician_authentication);
                          }
                          item 'PCA_Security::Security' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::Security is now pump.func.security_subsystem in SysML.
                             */
                          }
                          item 'Pump can only be operated by authenticated clinician' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_clinician_authentication;
                          }
                        }
                        requirement 'Clinicians are properly trained' : Fact :> premises {
                          item 'Requirement: labeling' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  Clinicians using the device must be trained;
                             * only trained clinicians may be authenticated.
                             * ICE-PCA-Requirements.pdf#nameddest=labeling
                             */

                            :>> location = "PCARequirements.sysml";
                            ref :>> artifacts = PCARequirements::labeling;
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.7'> 'Claim 2.2.H.7: Users cannot "work around" or "bypass" software limits on drug/dose paprameters' : Claim :> premises {
                      require PCARequirements::prescription_authentication;
                      require PCARequirements::drug_library_checking;

                      #Strategy <'S2.2.H.7'> 'Strategy 2.2.H.7: Authenticated prescription and drug library hard/soft limits preclude work arounds' :> strategies {
                        requirement <'R2.2.H.7'> 'Rationale 2.2.H.7: PCA Pump features prevent anything other than correct prescription use' : Rationale :> rationale;
                        requirement 'Prescriptions are authenticated' : Fact :> premises {
                          item 'Requirement R7.1.0(3): prescription_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(3) Prescription Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=prescription%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::prescription_authentication,
                              PCAVerification::verify_prescription_authentication);
                          }
                          item 'Architecture: PCA_Security::Security' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::Security is now pump.func.security_subsystem in SysML.
                             */
                          }
                          item 'SFT: Only authenticated prescription scanned from the drug container can be used' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_prescription_authentication,
                              PCAVerification::verify_enter_prescription);
                          }
                        }
                        requirement 'Drug library enforces hard/soft limits' : Fact :> premises {
                          item 'Requirement R5.9.0(3): drug_library_checking' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.9.0(3) Drug Library Checking,
                             * ICE-PCA-Requirements.pdf#nameddest=drug%20library%20checking
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::drug_library_checking,
                              PCAVerification::verify_drug_library_checking);
                          }
                          item 'Architecture: PCA_Drug_Library::drug_library_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Drug_Library.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.operation_process.drug_library;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Drug_Library.aadl's
                             * PCA_Drug_Library::drug_library_thread.imp is now
                             * pump.func.operation_subsystem.operation_process.drug_library in
                             * SysML.
                             */
                          }
                          item 'Architecture: PCA_Operation_Threads::Prescription_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Operation_Threads.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::Prescription_Checker.imp is now
                             * pump.func.operation_subsystem.operation_process.operation_threads.prescription_checker
                             * in SysML.
                             */
                          }
                          item 'SFT: Drug library is accessed for drug prescribed and hard/soft limits checked' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_drug_in_library,
                              PCAVerification::verify_drug_library_checking,
                              PCAVerification::verify_soft_limit_confirmation,
                              PCAVerification::verify_hard_limit);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.8'> 'Claim 2.2.H.8: The hazard that clinicians ignore warnings and alarms is mitigated' : Claim :> premises {
                      require PCARequirements::audible_alarms_signals;
                      require PCARequirements::auditory_volume;
                      require PCARequirements::alarm_melody;
                      require PCARequirements::network_alarms;

                      #Strategy <'S2.2.H.8'> 'Strategy 2.2.H.8: Make alarms/warnings loud, distinctive, and redundant' :> strategies {
                        requirement <'R2.2.H.8'> 'Rationale 2.2.H.8: Loud, distinctive alarms/warnings are hard to ignore, minimizing false alarms reduces alarm fatigue, rendundant alarms make it more likely that someone will hear/see them' : Rationale :> rationale;
                        requirement 'Fact 2.2.H.8.1: Alarm/warning tone and volume follow IEC 60601-1-8 1.3.1' : Fact :> premises {
                          item 'Requirement R5.4.3(1): audible_alarms_signals' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(1) Audible Alarm Signals,
                             * ICE-PCA-Requirements.pdf#nameddest=audible%20alarms%20signals
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::audible_alarms_signals,
                              PCAVerification::verify_audible_alarms_signals);
                          }
                          item 'Requirement R5.4.3(2): auditory_volume' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(2) Auditory Volume,
                             * ICE-PCA-Requirements.pdf#nameddest=auditory%20volume
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::auditory_volume,
                              PCAVerification::verify_auditory_volume);
                          }
                          item 'Requirement R5.4.3(3): alarm_melody' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(1) Alarm Melody,
                             * ICE-PCA-Requirements.pdf#nameddest=alarm%20melody
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::alarm_melody,
                              PCAVerification::verify_alarm_melody);
                          }
                          item 'Architecture: PCA_Control_Panel::pca_speaker.imp and PCA_Control_Panel.ui_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = (pump.func.gui_subsystem.control_panel.audible, pump.func.gui_subsystem.control_panel.ui_process.ui_thread);
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::pca_speaker.imp and
                             * PCA_Control_Panel.ui_thread.imp is now
                             * pump.func.gui_subsystem.control_panel.audible and
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                          item 'SFT: Measure alarm/warning volume and tone' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_audible_alarms_signals,
                              PCAVerification::verify_auditory_volume,
                              PCAVerification::verify_alarm_melody,
                              PCAVerification::verify_harmonic_components);
                          }
                        }
                        requirement <'C2.2.H.8.1'> 'Claim 2.2.H.8.1: False alarms/warnings are minimized to reduce alarm fatigue' : Claim :> premises {
                          #Strategy <'S2.2.H.8.1'> 'Strategy 2.2.H.8.1: No way to verify that alarms/warnings are minimized, or that alarm fatigue is reduced.' :> strategies {
                            :>> isCounter = true;

                            requirement <'R2.2.H.8.1'> 'Rationale 2.2.H.8.1: This is \'wet\' safety' : Rationale :> rationale;
                          }
                        }
                        requirement 'Fact 2.2.H.8.2: Alarms/warnings sounded and displayed on control panel and ICE console' : Fact :> premises {
                          item 'Requirement R5.7.0(2): network_alarms' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(2) ICE Alarms,
                             * ICE-PCA-Requirements.pdf#nameddest=ICE%20alarms
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_alarms,
                              PCAVerification::verify_network_alarms);
                          }
                          item 'Architecture: PCA_Operation_Threads::ICE_Thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller.nit;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::ICE_Thread.imp is now
                             * pump.func.communication_subsystem.network_controller.nit in SysML.
                             */
                          }
                          item 'Architecture: PCA_System::ice_bus_adaptor.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_System.aadl's
                             * PCA_System::ice_bus_adaptor.imp is now
                             * pump.func.communication_subsystem.network_controller in SysML.
                             */
                          }
                          item 'SFT: Alarms/warning relayed to ICE console' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_network_alarms;
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.9'> 'Claim 2.2.H.9: Clinicians do not misinterpret alarms/warnings' : Claim :> premises {
                      require PCARequirements::audible_alarms_signals;
                      require PCARequirements::auditory_volume;
                      require PCARequirements::alarm_melody;
                      require PCARequirements::helpful_messages;

                      #Strategy <'S2.2.H.9'> 'Strategy 2.2.H.9: Use standard symbols and sounds; meaningful, unambiguous messages' :> strategies {
                        requirement <'R2.2.H.9'> 'Rationale 2.2.H.9: Standard symbols are commonly understood; meaningful, unambiguous messages are understood' : Rationale :> rationale;
                        requirement <'C2.2.H.9.1'> 'Claim 2.2.H.9.1: Standard symbols and sounds reduce misinterpretation' : Claim :> premises {
                          #Strategy <'S2.2.H.9.1'> 'Strategy 2.2.H.9.1: Make unsupported claim' :> strategies {
                            requirement <'R2.2.H.9.1'> 'Rationale 2.2.H.9.1: Presume that standard sounds and symbols are commonly, and unambiguously understood' : Rationale :> rationale;
                          }
                        }
                        requirement 'Fact 2.2.H.9.1: Alarm/warning tone and volume follow IEC 60601-1-8 1.3.1' : Fact :> premises {
                          item 'Requirement R5.4.3(1): audible_alarms_signals' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(1) Audible Alarm Signals,
                             * ICE-PCA-Requirements.pdf#nameddest=audible%20alarms%20signals
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::audible_alarms_signals,
                              PCAVerification::verify_audible_alarms_signals);
                          }
                          item 'Requirement R5.4.3(2): auditory_volume' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(2) Auditory Volume,
                             * ICE-PCA-Requirements.pdf#nameddest=auditory%20volume
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::auditory_volume,
                              PCAVerification::verify_auditory_volume);
                          }
                          item 'Requirement R5.4.3(3): alarm_melody' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.4.3(1) Alarm Melody,
                             * ICE-PCA-Requirements.pdf#nameddest=alarm%20melody
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::alarm_melody,
                              PCAVerification::verify_alarm_melody);
                          }
                          item 'Architecture: PCA_Control_Panel::pca_speaker.imp and PCA_Control_Panel.ui_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = (pump.func.gui_subsystem.control_panel.audible, pump.func.gui_subsystem.control_panel.ui_process.ui_thread);
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::pca_speaker.imp and
                             * PCA_Control_Panel.ui_thread.imp is now
                             * pump.func.gui_subsystem.control_panel.audible and
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                          item 'SFT: Measure alarm/warning volume and tone' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_audible_alarms_signals,
                              PCAVerification::verify_auditory_volume,
                              PCAVerification::verify_alarm_melody,
                              PCAVerification::verify_harmonic_components);
                          }
                        }
                        requirement <'C2.2.H.9.2'> 'Claim 2.2.H.9.2: Messages are meaningful and unambiguous' : Claim :> premises {
                          #Strategy <'S2.2.H.9.2'> 'Strategy 2.2.H.9.2: Test focus group of clinicians for their understanding of messages' :> strategies {
                            requirement <'R2.2.H.9.2'> 'Rationale 2.2.H.9.2: Asking users is the only way to assess understanding' : Rationale :> rationale;
                            requirement 'Fact 2.2.H.9.2.1: Clinician focus groups understand messages' : Fact :> premises {
                              item 'Focus group summary' : Reference :> evidence;
                            }
                          }
                        }
                        requirement 'Fact 2.2.H.9.2: Control panel displays helpful messages' : Fact :> premises {
                          item 'Requirement R5.5.0(4): helpful_messages' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(4) Helpful messages,
                             * ICE-PCA-Requirements.pdf#nameddest=helpful%20messages
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::helpful_messages,
                              PCAVerification::verify_helpful_messages);
                          }
                          item 'Architecture: PCA_Control_Panel.ui_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel.ui_thread.imp is now
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                          item 'SFT: Verify helpful messages' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_helpful_messages;
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.10'> 'Claim 2.2.H.10: Users understand pump status and operational modes' : Claim :> premises {
                      require PCARequirements::display_infusion_rate;
                      require PCARequirements::network_operating_status;

                      #Strategy <'S2.2.H.10'> 'Strategy 2.2.H.10: Test focus group of clinicians for their understanding of status and modes' :> strategies {
                        requirement <'R2.2.H.10'> 'Rationale 2.2.H.10: Asking users is the only way to assess understanding' : Rationale :> rationale;
                        requirement 'Fact 2.2.H.10.1: Clinician focus groups understand status and modes' : Fact :> premises {
                          item 'Focus group summary' : Reference :> evidence;
                        }
                        requirement 'Fact 2.2.H.10.2: Infusion rate displayed on control panel and ICE console' : Fact :> premises {
                          item 'Requirement R5.5.0(23): display_infusion_rate' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.5.0(23) Display Infusion Rate,
                             * ICE-PCA-Requirements.pdf#nameddest=display%20infusion%20rate
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::display_infusion_rate,
                              PCAVerification::verify_display_infusion_rate);
                          }
                          item 'Architecture: PCA_Control_Panel::ui_thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Control_Panel.sysml";
                            ref :>> artifacts = pump.func.gui_subsystem.control_panel.ui_process.ui_thread;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Control_Panel.aadl's
                             * PCA_Control_Panel::ui_thread.imp is now
                             * pump.func.gui_subsystem.control_panel.ui_process.ui_thread in SysML.
                             */
                          }
                          item 'Requirement R5.7.0(1): network_operating_status' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R5.7.0(1) ICE Operating Status,
                             * ICE-PCA-Requirements.pdf#nameddest=ICE%20operating%20status
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::network_operating_status,
                              PCAVerification::verify_network_operating_status);
                          }
                          item 'Architecture: PCA_Operation_Threads::ICE_Thread.imp' : Reference :> evidence {
                            :>> location = "iPCA_Communication.sysml";
                            ref :>> artifacts = pump.func.communication_subsystem.network_controller.nit;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::ICE_Thread.imp is now
                             * pump.func.communication_subsystem.network_controller.nit in SysML.
                             */
                          }
                          item 'SFT: Check that infusion rate/operating status displayed on control panel and ICE console' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_display_infusion_rate,
                              PCAVerification::verify_network_operating_status);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.11'> 'Claim 2.2.H.11: The user\'s motion cause motion causes the pump to be disconnected from the user.' : Claim :> premises {
                      doc
                      /*
                       * This is a 'wet' safety hazard that pump design can do nothing about
                       */
                    }
                    requirement <'C2.2.H.12'> 'Claim 2.2.H.12: The self over-medication hazard has been mitigated by requiring a minimum time between patient boluses.' : Claim :> premises {
                      require PCARequirements::minimum_time_between_patient_requested_bolus;

                      #Strategy 'Trace mitigation to requirements, architecture, SFT' :> strategies {
                        requirement 'Tracing is how the fact of mitigation is established' : Rationale :> rationale;
                        requirement 'Trace Mitigation to Requirements' : Fact :> premises {
                          item 'Requirement R4.2.0(3): minimum_time_between_patient_requested_bolus' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R4.2.0(3) Minimum Time Between
                             * Patient-Requested Bolus,
                             * ICE-PCA-Requirements.pdf#nameddest=minimum%20time%20between%20patient-requested%20bolus
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::minimum_time_between_patient_requested_bolus,
                              PCAVerification::verify_minimum_time_between_patient_requested_bolus);
                          }
                        }
                        requirement 'Trace Mitigation to Architecture' : Fact :> premises {
                          item 'Architecture: PCA_Operation_Threads::Patient_Bolus_Checker.imp' : Reference :> evidence {
                            :>> location = "iPCA_Operation_Threads.sysml";
                            ref :>> artifacts = pump.func.operation_subsystem.operation_process.operation_threads.patient_bolus_checker;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Operation_Threads.aadl's
                             * PCA_Operation_Threads::Patient_Bolus_Checker.imp is now
                             * pump.func.operation_subsystem.operation_process.operation_threads.patient_bolus_checker
                             * in SysML.
                             */
                          }
                        }
                        requirement 'Trace Mitigation to Test' : Fact :> premises {
                          item 'SFT: Show that no patient bolus delivered before minimum time between bolus' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCAVerification::verify_minimum_time_between_patient_requested_bolus);
                          }
                        }
                      }
                    }
                    requirement <'C2.2.H.13'> 'Claim 2.2.H.13: The clinician follows instructions to disconnect the pump' : Claim :> premises {
                      #Strategy <'S2.2.H.13'> 'Strategy 2.2.H.13: Clinician training to disconnect pump' :> strategies {
                        requirement <'R2.2.H.13'> 'Rationale 2.2.H.13: Wet safety that cannot be accomplished by pump (Use Case 1 step 17)' : Rationale :> rationale;
                      }
                    }
                    requirement <'C2.2.H.14'> 'Claim 2.2.H.14: The hazard of giving the drug to the wrong patient has been mitigated by patient authentication.' : Claim :> premises {
                      require PCARequirements::patient_authentication;

                      #Strategy <'S2.2.H.14'> 'Strategy 2.2.H.14: Require patient authentication before operation' :> strategies {
                        requirement <'R2.2.H.14'> 'Rationale 2.2.H.14: Substantially reduce mistakes, and inhibit deliberate misuse' : Rationale :> rationale;
                        requirement 'Trace to Requirements' : Fact :> premises {
                          item 'Requirement R7.1.0(2): patient_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  R7.1.0(2) Patient Authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=patient%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::patient_authentication,
                              PCAVerification::verify_patient_authentication);
                          }
                        }
                        requirement 'Trace to Architecture' : Fact :> premises {
                          item 'Architecture: PCA_Security::security.imp' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security.imp is now pump.func.security_subsystem in
                             * SysML.
                             */
                          }
                        }
                        requirement 'SFT: Show only authenticated patient can get infusion' : Claim :> premises;
                      }
                    }
                    requirement <'C2.2.H.15'> 'Claim 2.2.H.15: The use by unauthorized persons hazard has been mitigated by clinician authentication.' : Claim :> premises {
                      require PCARequirements::clinician_authentication;

                      #Strategy 'Trace mitigation to requirements, architecture, SFT' :> strategies {
                        requirement 'Tracing is how the fact of mitigation is established' : Rationale :> rationale;
                        requirement 'Requirement: R7.1.0(1) Clinician Authentication' : Fact :> premises {
                          item 'Requirement R7.1.0(1): clinician_authentication' : Reference :> evidence {
                            doc
                            /*
                             * Requirements document:  clinician authentication,
                             * ICE-PCA-Requirements.pdf#nameddest=clinician%20authentication
                             */

                            :>> location = "PCARequirements.sysml, PCAVerification.sysml";
                            ref :>> artifacts = (
                              PCARequirements::clinician_authentication,
                              PCAVerification::verify_clinician_authentication);
                          }
                        }
                        requirement 'Architecture: PCA_Security::security.imp' : Fact :> premises {
                          item 'Architecture: PCA_Security::security.imp' : Reference :> evidence {
                            :>> location = "iPCA_Security.sysml";
                            ref :>> artifacts = pump.func.security_subsystem;
                            comment
                            /*
                             * SFS (2026-12-16):  the AADL PCA_Security.aadl's
                             * PCA_Security::security.imp is now pump.func.security_subsystem in
                             * SysML.
                             */
                          }
                        }
                        requirement 'Trace Mitigation to Test' : Fact :> premises {
                          item 'Reference to test demonstrating mitigation' : Reference :> evidence {
                            :>> location = "PCAVerification.sysml";
                            ref :>> artifacts = PCAVerification::verify_clinician_authentication;
                          }
                        }
                      }
                    }
                  }
                }
              }
              item 'Device Hazard Analysis Guidance By FDA' : Information :> information {
                item 'Guidance for the Content of Premarket Submissions for Software Contained in Medical Devices' : Reference :> evidence {
                  :>> location = "FDA_Hazard_Analysis.pdf";
                }
              }
            }
            requirement <'C2.3'> 'Claim 2.3: Risk analysis shows fewer than one death or permanent injury in a million hours of operation due to malfunction' : Claim :> premises {
              doc
              /*
               * This claim concerns physical malfunction, including electronics and radiation
               * effects, but not software
               */

              #Strategy <'S2.3'> 'Strategy 2.3: Medical device risk analyses' :> strategies {
                requirement 'FDA Guidance on Risk Analyses' : Rationale :> rationale {
                  doc
                  /*
                   * FDA currently has no published guidance for risk analyses of medical devices.
                   *
                   * The following are standard risk analyses performed by other safety-critical
                   * industries:
                   *
                   * FHA - Functional Hazard Assessment
                   *
                   * FMEA - Failure Modes and Effects Analysis
                   *
                   * FTA - Fault Tree Analysis
                   */

                  item <'D2.3.1'> '#D2.3.1: No facts !!!' : Information :> information;
                  item <'D2.3.2'> '#D2.3.2: incorrect risk analysis' : Information :> information;
                  item <'D2.3.3'> '#D2.3.3: Inadequate model' : Information :> information;
                  item <'D2.3.4'> '#D2.3.4: Incomplete / incorrect set of analysis methods' : Information :> information;
                }
                requirement 'Analyses of model apply to actual devices' : Assumption :> premises {
                  doc
                  /*
                   * Necessarily, only models can be analyzed.
                   *
                   * Consequently, the question of how accurately the model abstracts error behavior
                   * arises.
                   */
                }
                item 'Functional Hazard Assessment (FHA)' : Information :> information {
                  doc
                  /*
                   * Derived from the pump's error model (2026-12-29), and not reviewed:  the severities are the
                   * AADL model's, and two are unassigned.  Neither it nor the next two shows Claim 2.3, which
                   * counts deaths in a million hours:  the failure rates in iPCA_Properties were chosen
                   * arbitrarily, so no probability is computed.
                   */
                  item 'Hazards: functional hazard assessment' : Reference :> evidence {
                    :>> location = "Hazards/README.md, iPCA_Error_Model.sysml";
                    ref :>> artifacts = iPCA_Error_Model meta KerML::Element;
                  }
                }
                item 'Failure Modes and Effects Analysis (FMEA)' : Information :> information {
                  doc
                  /*
                   * Derived from the pump's error model (2026-12-29), and not reviewed:  each failure of a
                   * component or a person, what comes of it, where the design is told of it, what it then does,
                   * and the theorems that it does.
                   */
                  item 'Hazards: failure modes and effects analysis' : Reference :> evidence {
                    :>> location = "Hazards/README.md, iPCA_Error_Model.sysml";
                    ref :>> artifacts = iPCA_Error_Model meta KerML::Element;
                  }
                }
                item 'Fault Tree Analysis (FTA)' : Information :> information {
                  doc
                  /*
                   * Derived from the pump's error model (2026-12-29), and not reviewed:  a tree and its minimal
                   * cut sets for each hazard, without probabilities.  Two failures of the mechanical pump, that it
                   * does not obey or lets drug flow freely, suffice for an overdose.
                   */
                  item 'Hazards: fault trees' : Reference :> evidence {
                    :>> location = "Hazards/README.md, iPCA_Error_Model.sysml";
                    ref :>> artifacts = iPCA_Error_Model meta KerML::Element;
                  }
                }
                item 'Event Tree Analysis (ETA)' : Information :> information {
                  doc
                  /*
                   * Placeholder for actual analysis.
                   */
                }
                item 'System Theoretic Process Analysis (STPA)' : Information :> information {
                  doc
                  /*
                   * Placeholder for actual analysis.
                   */
                }
              }
            }
            requirement <'C2.4'> 'Claim 2.4: Software correctly performs intended function' : Claim :> premises {
              #Strategy 'Transitivity' :> strategies {
                requirement 'Requirement -> specification -> behavior' : Rationale :> rationale;
                requirement 'Requirements define intended function' : Assumption :> premises;
                requirement <'C2.4.1'> 'Claim 2.4.1: Software specification reflects requirements (validation)' : Claim :> premises {
                  #Strategy 'Validation by inspection and system feature tests' :> strategies {
                    requirement 'Boundary of formalism must be human judged' : Rationale :> rationale {
                      doc
                      /*
                       * Software requirements are written in natural language of domain experts.
                       */
                    }
                  }
                }
                requirement <'C2.4.2'> 'Claim 2.4.2: Software conforms to its specification (verification)' : Claim :> premises {
                  #Strategy <'S2.4.2'> 'Strategy 2.4.2: Use tests and formal correctness proofs to argue that software conforms to its specifcation' :> strategies {
                    requirement <'R2.4.2'> 'Rationale 2.4.2: Tests and proofs together provide greater confidence that software meets its specificaiton than either alone' : Rationale :> rationale;
                    requirement 'Tests can show that a tiny fraction of the overall state space is safe and effective' : Fact :> premises {
                      item 'Software Tests' : Reference :> evidence;
                    }
                    requirement 'Proofs can show that the entire state space of critical software meets its specificaiton' : Claim :> premises;
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}
