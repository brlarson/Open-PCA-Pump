//Security.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/packages/Security.aadl
package Security {
  doc
  /*
   * Security.aadl
   * this contains security services like encrypt, decrypt, and authenticate
   * they will live in the Platform service layer, and require access to the cryptoprocessor
   * there are a fixed set of keys defined by the data component "Keys" which is an enumeration type
   * substituting for the number of the key inside the cryptoprocessor
   * no creation of keys on the fly, the medical device will extend the Keys data type with additional keys
   * all keys are loaded or generated during provisioning
   * there is no "sign" operation, use Encrypt_Decrypt instead
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  //flag renames data Base_Types::Boolean;

  //AADL data modeling annex
  //platform feature groups
  //key record
  attribute def Key {
    //	  secret_or_symmetric_key : in data port Base_Types::String;
    //	  public_key : in data port Base_Types::String;
    //	  alogorithm_parameters : in data port Base_Types::String;
    //		key_label : in data port Base_Types::String;
  }
  item def KeyItem :> AadlData { attribute value : Key :>> value; }
  item def KeyEvent :> AadlEventData { attribute value : Key :>> value; }
  port def KeyPort :> DataPort { out item itm : KeyItem :>> itm; }
  port def '~KeyPort' :> KeyPort::'~KeyPort', AADLpp::'~DataPort';
  port def KeyEventPort :> EventDataPort { out item itm : KeyEvent :>> itm; }
  port def '~KeyEventPort' :> KeyEventPort::'~KeyEventPort',
      AADLpp::'~EventDataPort';

  attribute def 'Key.i' :> Key;

  enum def Algorithms {
    doc /* labels of algorithms supported by Platform (AADL Data_Representation Enum;  BLESS
      * cypto_algorithms) */
    enum blowfish { doc /* symmetric cipher */ }
    enum ecc { doc /* elliptic curve asymmetric cipher */ }
    enum sha3 { doc /* hash function */ }
    enum dsa { doc /* asymmetric authentication */ }
    enum hmac { doc /* symmetric authentication */ }
  }
  item def AlgorithmsItem :> AadlData { attribute value : Algorithms :>> value; }
  item def AlgorithmsEvent :> AadlEventData { attribute value : Algorithms :>> value; }
  port def AlgorithmsPort :> DataPort { out item itm : AlgorithmsItem :>> itm; }
  port def '~AlgorithmsPort' :> AlgorithmsPort::'~AlgorithmsPort', AADLpp::'~DataPort';
  port def AlgorithmsEventPort :> EventDataPort { out item itm : AlgorithmsEvent :>> itm; }
  port def '~AlgorithmsEventPort' :> AlgorithmsEventPort::'~AlgorithmsEventPort',
      AADLpp::'~EventDataPort';

  attribute def 'Algorithms.i' :> Algorithms;

  #blackbox part def Security_System :> System {
    port crypto_control : FG::Crypto_Control;
  }

  #whitebox part def 'Security_System.i' :> Security_System {
    part security_process : 'Security_Process.i';
    interface cont : FG::Crypto_Control_ConnectionIn
        connect crypto_control to security_process.crypto_control {
      //AADL:  feature group crypto_control <-> security_process.crypto_control
    }
  }

  //if a cryptoprocesor is used to hold/generate keys or help
  //perform security algorithms, extend this system
  //to add the hardware; you may also want to bind the threads to
  //the cryptoporcessor, here, too
  #graybox part def 'Security_System.cp' :> Security_System, 'Security_System.i' {
    part security_processor : Crypto_Processor;
    //	    {Implemented_As => (classifier(Hardware::PCB.i.sp));};
  }

  #blackbox part def Crypto_Processor :> Processor;

  #whitebox part def 'Crypto_Processor.i' :> Crypto_Processor;

  #blackbox part def Security_Process :> Process {
    port crypto_control : FG::Crypto_Control;
  }

  #whitebox part def 'Security_Process.i' :> Security_Process {
    part algorithms : 'Security_Threads.i';
    part controller : 'Security_Controller.i';
    interface contol : FG::Crypto_Control_ConnectionIn
        connect crypto_control to controller.crypto_control {
      //AADL:  feature group crypto_control -> controller.crypto_control
    }
    // response:  merged into contol (the feature groups merged again)
    interface algo : FG::'~Security_Interface_Connection'
        connect controller.security_interface to algorithms.security_interface {
      //AADL:  feature group controller.security_interface <-> algorithms.security_interface
    }
  }

  #blackbox part def Security_Controller :> Thread {
    port crypto_control : FG::Crypto_Control;
    port security_interface : FG::'~Security_Interface';
  }

  #whitebox part def 'Security_Controller.i' :> Security_Controller;

  #blackbox part def Security_Threads :> ThreadGroup {
    port security_interface : FG::Security_Interface;
  }

  #blackbox part def Sign_Message :> Thread {
    port sign_message : '~EventPort' { doc /* asymmetric authentication tag generation */ }
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port nonce_in : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port result_text : BLESS_Types::StringEventPort;
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'Sign_Message.i' :> Sign_Message;

  #blackbox part def MAC_Message :> Thread {
    port mac_message : '~EventPort' { doc /* symmetric authentication tag generation */ }
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port nonce_in : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port result_text : BLESS_Types::StringEventPort;
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'MAC_Message.i' :> MAC_Message;

  #blackbox part def Verify_Signature :> Thread {
    port verify_signature : '~EventPort' { doc /* check asymmetric authentication */ }
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port tag : BLESS_Types::'~StringPort' { doc /* authentication tag */ }
    port nonce_in : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port okay : BLESS_Types::BooleanEventPort { doc /* verified, yes */ }
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'Verify_Signature.i' :> Verify_Signature;

  #blackbox part def Verify_MAC :> Thread {
    port verify_mac : '~EventPort' { doc /* check symmetric authentication */ }
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port tag : BLESS_Types::'~StringPort' { doc /* authentication tag */ }
    port nonce_in : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port okay : BLESS_Types::BooleanEventPort { doc /* verified, yes */ }
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'Verify_MAC.i' :> Verify_MAC;

  #blackbox part def Encrypt :> Thread {
    port encrypt : '~EventPort';
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port nonce_in : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port result_text : BLESS_Types::StringEventPort;
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'Encrypt.i' :> Encrypt {
    //check Key.algorithm_parameters (of Key retrieved from Key_Store)
  }

  #blackbox part def Decrypt :> Thread {
    port decrypt : '~EventPort';
    port algorithm : '~AlgorithmsPort';
    port source_text : BLESS_Types::'~StringPort';
    port key_label : BLESS_Types::'~StringPort' { doc /* just the name of the key to be used */ }
    port result_text : BLESS_Types::StringEventPort;
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port bad_format : EventPort {
      doc /* somehow the stuff you sent was not in the form demanded by the algorithm */
    }
    port fetch_key : BLESS_Types::StringEventPort;
    port retreived_key : '~KeyEventPort';
  }

  #whitebox part def 'Decrypt.i' :> Decrypt;

  //currently no sigcryption supported directly
  //can be implemented internally by using a known-safe composition of authentication and encryption
  //(e.g. encrypt-then-MAC)
  //will likely require double-length keys, or double-labels
  //thread Authenticate_Encrypt
  //	features
  //		algorithm : in data port Algorithms;
  //    source_text : in data port Base_Types::String;
  //    nonce_in :  in data port Base_Types::String;
  //		key_label : in data port Base_Types::String;  --just the name of the key to be used
  //    result_text : out event data port Base_Types::String;
  //                operation_failed : out event port;  --something bad happened during execution,
  //result is invalid!!!!!
  //                bad_format : out event port;  --somehow the stuff you sent was not in the form
  //demanded by the algorithm
  //	  fetch_key : out event data port Base_Types::String;
  //	  retreived_key : in event data port Key;
  //end Authenticate_Encrypt;
  //currently no sigcryption supported directly
  //can be implemented internally by using a known-safe composition of authentication and encryption
  //(e.g. encrypt-then-MAC)
  //will likely require double-length keys, or double-labels
  //thread Verify_Decrypt
  //	features
  //		algorithm : in data port Algorithms;
  //    source_text : in data port Base_Types::String;
  //		tag : in data port  Base_Types::String;  --authentication tag
  //		key_label : in data port Base_Types::String;  --just the name of the key to be used
  //    result_text : out event data port Base_Types::String;
  //                operation_failed : out event port;  --something bad happened during execution,
  //result is invalid!!!!!
  //                bad_format : out event port;  --somehow the stuff you sent was not in the form
  //demanded by the algorithm
  //	  fetch_key : out event data port Base_Types::String;
  //	  retreived_key : in event data port Key;
  //end Verify_Decrypt;
  #blackbox part def Generate_Key :> Thread {
    port generate_key : '~EventPort';
    port algorithm : '~AlgorithmsPort';
    port requested_key_label : BLESS_Types::'~StringPort' { doc /* optional */ }
    port key_label : BLESS_Types::StringPort { doc /* just the name of the key to be used */ }
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
    port store_key : KeyEventPort { doc /* Key contains its own label */ }
  }

  #whitebox part def 'Generate_Key.i' :> Generate_Key;

  #blackbox part def Generate_Random_Number :> Thread {
    port generate_random_number : '~EventPort';
    port result_text : BLESS_Types::StringEventPort;
    port operation_failed : EventPort {
      doc /* something bad happened during execution, result is invalid!!!!! */
    }
  }

  #whitebox part def 'Generate_Random_Number.i' :> Generate_Random_Number;

  #blackbox part def Key_Store :> Thread {
    port fetch_key : BLESS_Types::'~StringEventPort';
    port retreived_key : KeyEventPort;
    port store_key : '~KeyEventPort' { doc /* Key contains its own label */ }
  }

  #whitebox part def 'Key_Store.i' :> Key_Store;

  #whitebox part def 'Security_Threads.i' :> Security_Threads {
    part signer : Sign_Message;
    part mac : MAC_Message;
    part verifier : Verify_Signature;
    part mac_verifier : Verify_MAC;
    part encryptor : 'Encrypt.i';
    part decryptor : 'Decrypt.i';
    //		auth_en : thread Authenticate_Encrypt;
    //		ver_de : thread Verify_Decrypt;
    part key_gen : Generate_Key;
    part random : Generate_Random_Number;
    part key_store : Key_Store;
    //sign
    interface sign : EventConnectionIn
        connect security_interface.sign_message to signer.sign_message {
      //AADL:  port security_interface.sign_message -> signer.sign_message
    }
    interface s_alg : DataConnectionIn connect security_interface.algorithm to signer.algorithm {
      //AADL:  port security_interface.algorithm -> signer.algorithm
    }
    interface s_source : DataConnectionIn
        connect security_interface.source_text to signer.source_text {
      //AADL:  port security_interface.source_text -> signer.source_text
    }
    interface s_nonce : DataConnectionIn connect security_interface.nonce_in to signer.nonce_in {
      //AADL:  port security_interface.nonce_in -> signer.nonce_in
    }
    interface s_key : DataConnectionIn connect security_interface.key_label to signer.key_label {
      //AADL:  port security_interface.key_label -> signer.key_label
    }
    interface s_result : EventDataConnectionOut
        connect signer.result_text to security_interface.result_text {
      //AADL:  port signer.result_text -> security_interface.result_text
    }
    interface s_fail : EventConnectionOut
        connect signer.operation_failed to security_interface.operation_failed {
      //AADL:  port signer.operation_failed -> security_interface.operation_failed
    }
    interface s_bad : EventConnectionOut
        connect signer.bad_format to security_interface.bad_format {
      //AADL:  port signer.bad_format -> security_interface.bad_format
    }
    interface s_fetch : EventDataConnection connect signer.fetch_key to key_store.fetch_key;
    interface s_ret : EventDataConnection connect key_store.retreived_key to signer.retreived_key;
    //MAC sign
    interface mac_sign : EventConnectionIn
        connect security_interface.mac_message to mac.mac_message {
      //AADL:  port security_interface.mac_message -> mac.mac_message
    }
    interface m_alg : DataConnectionIn connect security_interface.algorithm to mac.algorithm {
      //AADL:  port security_interface.algorithm -> mac.algorithm
    }
    interface m_source : DataConnectionIn
        connect security_interface.source_text to mac.source_text {
      //AADL:  port security_interface.source_text -> mac.source_text
    }
    interface m_nonce : DataConnectionIn connect security_interface.nonce_in to mac.nonce_in {
      //AADL:  port security_interface.nonce_in -> mac.nonce_in
    }
    interface m_key : DataConnectionIn connect security_interface.key_label to mac.key_label {
      //AADL:  port security_interface.key_label -> mac.key_label
    }
    interface m_result : EventDataConnectionOut
        connect mac.result_text to security_interface.result_text {
      //AADL:  port mac.result_text -> security_interface.result_text
    }
    interface m_fail : EventConnectionOut
        connect mac.operation_failed to security_interface.operation_failed {
      //AADL:  port mac.operation_failed -> security_interface.operation_failed
    }
    interface m_bad : EventConnectionOut connect mac.bad_format to security_interface.bad_format {
      //AADL:  port mac.bad_format -> security_interface.bad_format
    }
    interface m_fetch : EventDataConnection connect mac.fetch_key to key_store.fetch_key;
    interface m_ret : EventDataConnection connect key_store.retreived_key to mac.retreived_key;
    //verify
    interface 'verify' : EventConnectionIn
        connect security_interface.verify_signature to verifier.verify_signature {
      //AADL:  port security_interface.verify_signature -> verifier.verify_signature
    }
    interface v_alg : DataConnectionIn connect security_interface.algorithm to verifier.algorithm {
      //AADL:  port security_interface.algorithm -> verifier.algorithm
    }
    interface v_source : DataConnectionIn
        connect security_interface.source_text to verifier.source_text {
      //AADL:  port security_interface.source_text -> verifier.source_text
    }
    interface v_nonce : DataConnectionIn connect security_interface.nonce_in to verifier.nonce_in {
      //AADL:  port security_interface.nonce_in -> verifier.nonce_in
    }
    interface v_key : DataConnectionIn connect security_interface.key_label to verifier.key_label {
      //AADL:  port security_interface.key_label -> verifier.key_label
    }
    interface v_tag : DataConnectionIn connect security_interface.tag to verifier.tag {
      //AADL:  port security_interface.tag -> verifier.tag
    }
    interface v_okay : EventDataConnectionOut connect verifier.okay to security_interface.okay {
      //AADL:  port verifier.okay -> security_interface.okay
    }
    interface v_fail : EventConnectionOut
        connect verifier.operation_failed to security_interface.operation_failed {
      //AADL:  port verifier.operation_failed -> security_interface.operation_failed
    }
    interface v_bad : EventConnectionOut
        connect verifier.bad_format to security_interface.bad_format {
      //AADL:  port verifier.bad_format -> security_interface.bad_format
    }
    interface v_fetch : EventDataConnection connect verifier.fetch_key to key_store.fetch_key;
    interface v_ret : EventDataConnection connect key_store.retreived_key to verifier.retreived_key;
    //verify MAC
    interface mverify : EventConnectionIn
        connect security_interface.verify_mac to mac_verifier.verify_mac {
      //AADL:  port security_interface.verify_mac -> mac_verifier.verify_mac
    }
    interface vm_alg : DataConnectionIn
        connect security_interface.algorithm to mac_verifier.algorithm {
      //AADL:  port security_interface.algorithm -> mac_verifier.algorithm
    }
    interface vm_source : DataConnectionIn
        connect security_interface.source_text to mac_verifier.source_text {
      //AADL:  port security_interface.source_text -> mac_verifier.source_text
    }
    interface vm_nonce : DataConnectionIn
        connect security_interface.nonce_in to mac_verifier.nonce_in {
      //AADL:  port security_interface.nonce_in -> mac_verifier.nonce_in
    }
    interface vm_key : DataConnectionIn
        connect security_interface.key_label to mac_verifier.key_label {
      //AADL:  port security_interface.key_label -> mac_verifier.key_label
    }
    interface vm_tag : DataConnectionIn connect security_interface.tag to mac_verifier.tag {
      //AADL:  port security_interface.tag -> mac_verifier.tag
    }
    interface vm_okay : EventDataConnectionOut
        connect mac_verifier.okay to security_interface.okay {
      //AADL:  port mac_verifier.okay -> security_interface.okay
    }
    interface vm_fail : EventConnectionOut
        connect mac_verifier.operation_failed to security_interface.operation_failed {
      //AADL:  port mac_verifier.operation_failed -> security_interface.operation_failed
    }
    interface vm_bad : EventConnectionOut
        connect mac_verifier.bad_format to security_interface.bad_format {
      //AADL:  port mac_verifier.bad_format -> security_interface.bad_format
    }
    interface vm_fetch : EventDataConnection connect mac_verifier.fetch_key to key_store.fetch_key;
    interface vm_ret : EventDataConnection
        connect key_store.retreived_key to mac_verifier.retreived_key;
    //encrypt
    interface en : EventConnectionIn connect security_interface.encrypt to encryptor.encrypt {
      //AADL:  port security_interface.encrypt -> encryptor.encrypt
    }
    interface en_alg : DataConnectionIn
        connect security_interface.algorithm to encryptor.algorithm {
      //AADL:  port security_interface.algorithm -> encryptor.algorithm
    }
    interface en_source : DataConnectionIn
        connect security_interface.source_text to encryptor.source_text {
      //AADL:  port security_interface.source_text -> encryptor.source_text
    }
    interface en_nonce : DataConnectionIn
        connect security_interface.nonce_in to encryptor.nonce_in {
      //AADL:  port security_interface.nonce_in -> encryptor.nonce_in
    }
    interface en_key : DataConnectionIn
        connect security_interface.key_label to encryptor.key_label {
      //AADL:  port security_interface.key_label -> encryptor.key_label
    }
    interface en_result : EventDataConnectionOut
        connect encryptor.result_text to security_interface.result_text {
      //AADL:  port encryptor.result_text -> security_interface.result_text
    }
    interface en_fail : EventConnectionOut
        connect encryptor.operation_failed to security_interface.operation_failed {
      //AADL:  port encryptor.operation_failed -> security_interface.operation_failed
    }
    interface en_bad : EventConnectionOut
        connect encryptor.bad_format to security_interface.bad_format {
      //AADL:  port encryptor.bad_format -> security_interface.bad_format
    }
    interface en_fetch : EventDataConnection connect encryptor.fetch_key to key_store.fetch_key;
    interface en_ret : EventDataConnection
        connect key_store.retreived_key to encryptor.retreived_key;
    //decrypt
    interface de : EventConnectionIn connect security_interface.decrypt to decryptor.decrypt {
      //AADL:  port security_interface.decrypt -> decryptor.decrypt
    }
    interface de_alg : DataConnectionIn
        connect security_interface.algorithm to decryptor.algorithm {
      //AADL:  port security_interface.algorithm -> decryptor.algorithm
    }
    interface de_source : DataConnectionIn
        connect security_interface.source_text to decryptor.source_text {
      //AADL:  port security_interface.source_text -> decryptor.source_text
    }
    interface de_key : DataConnectionIn
        connect security_interface.key_label to decryptor.key_label {
      //AADL:  port security_interface.key_label -> decryptor.key_label
    }
    interface de_result : EventDataConnectionOut
        connect decryptor.result_text to security_interface.result_text {
      //AADL:  port decryptor.result_text -> security_interface.result_text
    }
    interface de_fail : EventConnectionOut
        connect decryptor.operation_failed to security_interface.operation_failed {
      //AADL:  port decryptor.operation_failed -> security_interface.operation_failed
    }
    interface de_bad : EventConnectionOut
        connect decryptor.bad_format to security_interface.bad_format {
      //AADL:  port decryptor.bad_format -> security_interface.bad_format
    }
    interface de_fetch : EventDataConnection connect decryptor.fetch_key to key_store.fetch_key;
    interface de_ret : EventDataConnection
        connect key_store.retreived_key to decryptor.retreived_key;
    //key generation
    interface gen_key : EventConnectionIn
        connect security_interface.generate_key to key_gen.generate_key {
      //AADL:  port security_interface.generate_key -> key_gen.generate_key
    }
    interface gk_alg : DataConnectionIn connect security_interface.algorithm to key_gen.algorithm {
      //AADL:  port security_interface.algorithm -> key_gen.algorithm
    }
    interface gk_rkey : DataConnectionIn
        connect security_interface.key_label to key_gen.requested_key_label {
      //AADL:  port security_interface.key_label -> key_gen.requested_key_label
    }
    connection gk_key connect key_gen.key_label to security_interface.result_text {
      //AADL:  port key_gen.key_label -> security_interface.result_text
    }
    interface gk_fail : EventConnectionOut
        connect key_gen.operation_failed to security_interface.operation_failed {
      //AADL:  port key_gen.operation_failed -> security_interface.operation_failed
    }
    interface gk_store : EventDataConnection connect key_gen.store_key to key_store.store_key;
    //random number
    interface rand : EventConnectionIn
        connect security_interface.generate_random_number to random.generate_random_number {
      //AADL:  port security_interface.generate_random_number -> random.generate_random_number
    }
    interface rand_result : EventDataConnectionOut
        connect random.result_text to security_interface.result_text {
      //AADL:  port random.result_text -> security_interface.result_text
    }
    interface rand_fail : EventConnectionOut
        connect random.operation_failed to security_interface.operation_failed {
      //AADL:  port random.operation_failed -> security_interface.operation_failed
    }
    // forwarding (IPI::Forward):  ports with connections on both sides, here and outside
    action forward_security_interface_algorithm : Forward {
      in :>> port_item = security_interface.algorithm.itm;
    }
    action forward_security_interface_bad_format : Forward {
      in :>> port_item = security_interface.bad_format.itm;
    }
    action forward_security_interface_decrypt : Forward {
      in :>> port_item = security_interface.decrypt.itm;
    }
    action forward_security_interface_encrypt : Forward {
      in :>> port_item = security_interface.encrypt.itm;
    }
    action forward_security_interface_generate_key : Forward {
      in :>> port_item = security_interface.generate_key.itm;
    }
    action forward_security_interface_generate_random_number : Forward {
      in :>> port_item = security_interface.generate_random_number.itm;
    }
    action forward_security_interface_key_label : Forward {
      in :>> port_item = security_interface.key_label.itm;
    }
    action forward_security_interface_mac_message : Forward {
      in :>> port_item = security_interface.mac_message.itm;
    }
    action forward_security_interface_nonce_in : Forward {
      in :>> port_item = security_interface.nonce_in.itm;
    }
    action forward_security_interface_okay : Forward {
      in :>> port_item = security_interface.okay.itm;
    }
    action forward_security_interface_operation_failed : Forward {
      in :>> port_item = security_interface.operation_failed.itm;
    }
    action forward_security_interface_result_text : Forward {
      in :>> port_item = security_interface.result_text.itm;
    }
    action forward_security_interface_sign_message : Forward {
      in :>> port_item = security_interface.sign_message.itm;
    }
    action forward_security_interface_source_text : Forward {
      in :>> port_item = security_interface.source_text.itm;
    }
    action forward_security_interface_tag : Forward {
      in :>> port_item = security_interface.tag.itm;
    }
    action forward_security_interface_verify_mac : Forward {
      in :>> port_item = security_interface.verify_mac.itm;
    }
    action forward_security_interface_verify_signature : Forward {
      in :>> port_item = security_interface.verify_signature.itm;
    }
  }
}
