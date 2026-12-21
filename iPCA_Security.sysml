//iPCA_Security.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Security.aadl
package iPCA_Security {
  doc
  /*
   * iPCA_Security
   */
  private import AADLpp::*;
  private import ScalarValues::*;

  #blackbox part def Security_System_iPCA :> Security::Security_System {
    port crypto_control : iPCA_Feature_Groups::Crypto_Control_iPCA :>> crypto_control;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'Security_System_iPCA.i' :> Security_System_iPCA, Security::'Security_System.i' {
    part security_process : 'Security_Process_iPCA.i' :>> security_process;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> cont : iPCA_Feature_Groups::Crypto_Control_iPCA_ConnectionIn
        connect crypto_control to security_process.crypto_control;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_crypto_control_authenticate_clinician : Forward {
      in :>> port_item = crypto_control.authenticate_clinician.itm;
    }
    action forward_crypto_control_authenticate_patient : Forward {
      in :>> port_item = crypto_control.authenticate_patient.itm;
    }
    action forward_crypto_control_authenticate_prescription : Forward {
      in :>> port_item = crypto_control.authenticate_prescription.itm;
    }
    action forward_crypto_control_authentication_fail : Forward {
      in :>> port_item = crypto_control.authentication_fail.itm;
    }
    action forward_crypto_control_authentication_pass : Forward {
      in :>> port_item = crypto_control.authentication_pass.itm;
    }
    action forward_crypto_control_clinician_name : Forward {
      in :>> port_item = crypto_control.clinician_name.itm;
    }
    action forward_crypto_control_patient_name : Forward {
      in :>> port_item = crypto_control.patient_name.itm;
    }
    action forward_crypto_control_prescription : Forward {
      in :>> port_item = crypto_control.prescription.itm;
    }
    action forward_crypto_control_scan_data : Forward {
      in :>> port_item = crypto_control.scan_data.itm;
    }
    action forward_crypto_control_security_fault : Forward {
      in :>> port_item = crypto_control.security_fault.itm;
    }
  }

  #blackbox part def Security_Process_iPCA :> Security::Security_Process {
    port crypto_control : iPCA_Feature_Groups::Crypto_Control_iPCA :>> crypto_control;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  #whitebox part def 'Security_Process_iPCA.i' :> Security_Process_iPCA, Security::'Security_Process.i' {
    part controller : 'Security_Controller_iPCA.i' :>> controller;
    // inherited feature-group connections, typed with iPCA ones (their members' flows)
    interface :>> contol : iPCA_Feature_Groups::Crypto_Control_iPCA_ConnectionIn
        connect crypto_control to controller.crypto_control;
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_crypto_control_authenticate_clinician : Forward {
      in :>> port_item = crypto_control.authenticate_clinician.itm;
    }
    action forward_crypto_control_authenticate_patient : Forward {
      in :>> port_item = crypto_control.authenticate_patient.itm;
    }
    action forward_crypto_control_authenticate_prescription : Forward {
      in :>> port_item = crypto_control.authenticate_prescription.itm;
    }
    action forward_crypto_control_authentication_fail : Forward {
      in :>> port_item = crypto_control.authentication_fail.itm;
    }
    action forward_crypto_control_authentication_pass : Forward {
      in :>> port_item = crypto_control.authentication_pass.itm;
    }
    action forward_crypto_control_clinician_name : Forward {
      in :>> port_item = crypto_control.clinician_name.itm;
    }
    action forward_crypto_control_patient_name : Forward {
      in :>> port_item = crypto_control.patient_name.itm;
    }
    action forward_crypto_control_prescription : Forward {
      in :>> port_item = crypto_control.prescription.itm;
    }
    action forward_crypto_control_scan_data : Forward {
      in :>> port_item = crypto_control.scan_data.itm;
    }
    action forward_crypto_control_security_fault : Forward {
      in :>> port_item = crypto_control.security_fault.itm;
    }
  }

  #blackbox part def Security_Controller_iPCA :> Security::Security_Controller {
    port crypto_control : iPCA_Feature_Groups::Crypto_Control_iPCA :>> crypto_control;
    //Classifier_Substitution_Rule => Type_Extension;
  }

  //custom security controller here
  #whitebox part def 'Security_Controller_iPCA.i' :> Security_Controller_iPCA, Security::'Security_Controller.i';

  //feature group tpm_signals
  //  features
  //  --see Atmel AT97SC3204 table 1.1 for TPM signal definitions
  //    lpc : in out event data port;  --33MHz Low Pin Count bus
  //end tpm_signals;
  //
  //system security
  //  features
  //    encrypt : in event data port text_key_pair;
  //    decrypt: in event data port text_key_pair;
  //    sign: in event data port text_key_pair;
  //    verify : in event data port text_signature_key;
  //    verified : out event port;
  //    result :out event data port Base_Types::String;
  //    security_fault: out event port;
  //	--provisioning channel
  //	Security_Provisioning : in event data port;  --type T.B.D.
  //    --key management T.B.D.
  //    Stand_Alone: in event port;
  //end security;
  //
  //system implementation security.imp
  //  subcomponents
  //    tp: device tpm.imp;
  //    cp: process crypto_process.imp;
  //    pp: device personal_presence.imp;
  //  connections
  //  --connection to TPM chip
  //    tpmt: feature group cp.tpm_control_inv<->tp.tpm_control;
  //  --personal presence
  //    ppb: port pp.present->tp.present;
  //  --from operations
  //    ens: port encrypt->cp.encrypt;
  //    des: port decrypt->cp.decrypt;
  //    sis: port sign->cp.sign;
  //    ves: port verify->cp.verify;
  //    ieds: port cp.verified->verified;
  //    re: port cp.verified->verified;
  //  --fault
  //    sf: port cp.security_fault->security_fault;
  //  --provisioning
  //    pro: port Security_Provisioning->cp.Security_Provisioning;
  //  annex EMV2
  //  {**
  //  use types ErrorLibrary, PCA_Error_Model;
  //  use behavior PCA_Error_Model::CompositeFailStop;
  //  error propagations
  //    encrypt : in propagation {ItemOmission,ValueError};
  //    decrypt: in propagation {ItemOmission,ValueError};
  //    sign: in propagation {ItemOmission,ValueError};
  //    verify : in propagation {ItemOmission,ValueError};
  //    verified : out propagation {ItemOmission};
  //    result : out propagation {ItemOmission,ValueError};
  //    --feature groups send errors both ways
  //    security_fault : out propagation {ItemOmission};
  //    --security provisioning must not introduce errors, need confirmation process
  //    Security_Provisioning : not in propagation {CommonErrors};
  //  end propagations;
  //  composite error behavior
  //    states
  //     [tp.failed or cp.failed]->failed;
  //     [tp.working and cp.working]->working;
  //  end composite;
  //  **};  --end of EMV2
  //end security.imp;
  //
  //device tpm
  //  features
  //    tpm_control: feature group tpm_signals;
  //    present: in data port Base_Types::Boolean;
  //end tpm;
  //
  //device implementation tpm.imp
  //  annex EMV2
  //  {**
  //  use types ErrorLibrary, PCA_Error_Model;
  //  use behavior PCA_Error_Model::FailStop;
  //  error propagations
  //      --feature groups send errors both ways
  //    tpm_control : out propagation {EarlyServiceTermination,ValueError};
  //    tpm_control : in propagation {EarlyServiceTermination,ValueError};
  //      --must never get false personal presence
  //    present: not in propagation{ItemCommission};
  //  end propagations;
  //
  //  properties
  //    EMV2::OccurrenceDistribution => #iPCA_Properties::TPMFailureRate
  //      applies to fail;
  //  **};  --end of EMV2
  //end tpm.imp;
  //
  //device personal_presence
  //  features
  //    present: out data port Base_Types::Boolean;
  //end personal_presence;
  //
  //device implementation personal_presence.imp
  //  annex EMV2
  //  {**
  //  use types ErrorLibrary;
  //  error propagations
  //    --no false positives; never fails
  //    present: not out propagation {ItemCommission};
  //  end propagations;
  //  **};  --end of EMV2
  //end personal_presence.imp;
  //
  //data text_key_pair
  //  properties
  //    Data_Model::Data_Representation => struct;
  //    Data_Model::Element_Names => ("text","key_index");
  //    Data_Model::Base_Type => (classifier(Base_Types::String),classifier(Base_Types::Integer));
  //end text_key_pair;
  //
  //data text_signature_key
  //  properties
  //    Data_Model::Data_Representation => struct;
  //    Data_Model::Element_Names => ("text","signature","key_index");
  //    Data_Model::Base_Type =>
  //(classifier(Base_Types::String),classifier(Base_Types::String),classifier(Base_Types::Integer));
  //end text_signature_key;
  //
  //process crypto_process
  //  features
  //    encrypt : in event data port text_key_pair;
  //    decrypt: in event data port text_key_pair;
  //    sign: in event data port text_key_pair;
  //    verify : in event data port text_signature_key;
  //    verified : out event port;
  //    result :out event data port Base_Types::String;
  //    tpm_control_inv: feature group inverse of tpm_signals;
  //    security_fault: out event port;
  //	--provisioning channel
  //	  Security_Provisioning : in event data port;  --type T.B.D.
  //end crypto_process;
  //
  //process implementation crypto_process.imp
  //  subcomponents
  //    ct: thread crypto_thread.imp;
  //  connections
  //    en: port encrypt->ct.encrypt;
  //    de: port decrypt->ct.decrypt;
  //    si: port sign->ct.sign;
  //    ve: port verify->ct.verify;
  //    ied: port ct.verified->verified;
  //    re: port ct.verified->verified;
  //    tpmt: feature group tpm_control_inv<->ct.tpm_control_inv;
  //  --fault
  //    sf: port ct.security_fault->security_fault;
  //  --provisioning
  //    pro: port Security_Provisioning->ct.Security_Provisioning;
  //  annex EMV2
  //  {**
  //  use types ErrorLibrary, PCA_Error_Model;
  //  use behavior PCA_Error_Model::CompositeFailStop;
  //  error propagations
  //    encrypt : in propagation {ItemOmission,ValueError};
  //    decrypt: in propagation {ItemOmission,ValueError};
  //    sign: in propagation {ItemOmission,ValueError};
  //    verify : in propagation {ItemOmission,ValueError};
  //    verified : out propagation {ItemOmission};
  //    result : out propagation {ItemOmission,ValueError};
  //    --feature groups send errors both ways
  //    tpm_control_inv : out propagation {EarlyServiceTermination,ValueError};
  //    tpm_control_inv : in propagation {EarlyServiceTermination,ValueError};
  //    security_fault : out propagation {ItemOmission};
  //    --security provisioning must not introduce errors, need confirmation process
  //    Security_Provisioning : not in propagation {CommonErrors};
  //  end propagations;
  //  composite error behavior
  //    states
  //     [ct.failed]->failed;
  //     [ct.working]->working;
  //  end composite;
  //  **};  --end of EMV2
  //end crypto_process.imp;
  //
  //
  //thread crypto_thread
  //  features
  //    encrypt : in event data port text_key_pair;
  //    decrypt: in event data port text_key_pair;
  //    sign: in event data port text_key_pair;
  //    verify : in event data port text_signature_key;
  //    verified : out event port;
  //    result :out event data port Base_Types::String;
  //    tpm_control_inv: feature group inverse of tpm_signals;
  //    security_fault: out event port;
  //	--provisioning channel
  //	Security_Provisioning : in event data port;  --type T.B.D.
  //end crypto_thread;
  //
  //thread implementation crypto_thread.imp
  //  annex EMV2
  //  {**
  //  use types ErrorLibrary, PCA_Error_Model;
  //  use behavior PCA_Error_Model::FailStop;
  //  error propagations
  //    encrypt : in propagation {ItemOmission,ValueError};
  //    decrypt: in propagation {ItemOmission,ValueError};
  //    sign: in propagation {ItemOmission,ValueError};
  //    verify : in propagation {ItemOmission,ValueError};
  //    verified : out propagation {EarlyServiceTermination};
  //    result : out propagation {EarlyServiceTermination,ValueError};
  //    --feature groups send errors both ways
  //    tpm_control_inv : out propagation {EarlyServiceTermination,ValueError};
  //    security_fault : out propagation {EarlyServiceTermination};
  //    --security provisioning must not introduce errors, need confirmation process
  //    Security_Provisioning : not in propagation {CommonErrors};
  //  flows
  //    dead1: error source verified{EarlyServiceTermination} when failed;
  //    dead2: error source tpm_control_inv{EarlyServiceTermination} when failed;
  //    dead3: error source security_fault{EarlyServiceTermination} when failed;
  //    dead4: error source result{EarlyServiceTermination} when failed;
  //  end propagations;
  //  properties
  //    EMV2::OccurrenceDistribution => #iPCA_Properties::ThreadFailureRate
  //      applies to fail;
  //  **};  --end of EMV2
  //end crypto_thread.imp;
}
