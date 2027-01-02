//iPCA_Drug_Library.sysml
//converted from
//artifact-open-pca-aadl/AADL-workspace/Functional_PCA/packages/iPCA_Drug_Library.aadl
package iPCA_Drug_Library {
  doc
  /*
   * iPCA_Drug_Library.aadl
   * holds drug library contain in the PCA pump
   */
  private import AADLpp::*;
  private import ScalarValues::*;
  private import iPCA_Assertions::*;  // its labelled assertions, which this package's call
  private import Assert::*;
  private import AssertKinds::*;
  private import Domain::*;

  //    EMV2,
  //THE DRUG LIBRARY PROCESS IS NOT USED AS THE DRUG LIBRARY THREAD IS
  //USED IN Operation_Threads::Operation_Process
  //--this represents the process that holds the drug Library
  //process Drug_Library_Process
  //  features
  //   --pharmacy loads drug library
  //    load_drug_library : in event data port iPCA_Types::Drug_Library
  //      {BLESS::Assertion=>"<<:=DRUG_LIBRARY>>";};
  //    --ask for record for a drug code
  //    get_drug_record : in event data port iPCA_Types::Drug_Code
  //      {BLESS::Assertion=>"<<:=DRUG_CODE>>";};
  //    --fetched drug record, if given drug code is in drug library
  //    the_drug_record : out event data port iPCA_Types::Drug_Record
  //      {BLESS::Assertion=>"<<exists k:integer --there is some entry
  //         in 0 .. (iPCA_Properties::Drug_Library_Size-1)  --in the array of drug library
  //         that DRUG_LIBRARY[k].code=DRUG_CODE  --having the given drug code
  //         and the_drug_record=DRUG_LIBRARY[k]>>";};  --which is also the event data payload
  //    --no library entry for given drug code
  //    no_drug_found : out event port  --no drug found having the given drug code
  //      {BLESS::Assertion=>"<<NDF(iPCA_Properties::Drug_Library_Size)>>";};
  //end Drug_Library_Process;
  //
  //--this represents the process implementation that holds the drug Library
  //process implementation Drug_Library_Process.i
  //  subcomponents
  //    dlt : thread Drug_Library_Thread.i;
  //  connections
  //    ldl : port load_drug_library->dlt.load_drug_library;
  //    gdr : port get_drug_record->dlt.get_drug_record;
  //    dr : port dlt.the_drug_record->the_drug_record;
  //    ndf : port dlt.no_drug_found->no_drug_found;
  //--the drug library process is working if the drug library thread is working
  //--annex EMV2
  //--  {**
  //--  --the drug library process is working when the drug library thread is
  //--  use types ErrorLibrary, PCA_Error_Model;
  //--  --when the drug library thread fails, it stops
  //--  use behavior PCA_Error_Model::CompositeFailStop;
  //--  --same error propagations as drug library thread
  //--  error propagations
  //--  --loading the drug library is priviledged and presumed error-free
  //--    load_drug_library: not in propagation {CommonErrors};
  //--  -- *not* expecting any errors in the command to get a drug record
  //--    get_drug_record: not in propagation {CommonErrors};
  //--  -- fetched drug record could not be returned at all
  //--    the_drug_record: out propagation {EarlyServiceTermination,ValueError};
  //--  -- may fail to indicate when the drug was not found, but this could be checked by looking at
  //the drug record returned
  //--    no_drug_found: out propagation {ItemOmission};
  //--  end propagations;
  //--  composite error behavior
  //--    states
  //--     [dlt.failed]->failed;
  //--     [dlt.working]->working;
  //--  end composite;
  //--  **};  --end of EMV2
  //end Drug_Library_Process.i;
  //this represents the thread that stores & retrieves drug Library
  #blackbox part def Drug_Library_Thread :> Thread {
    //pharmacy loads drug library
    port load_drug_library : iPCA_Types::'~DrugLibraryEventPort' {
      @Assert{k=AssertKind::value; f="<< load_drug_libraryValue : := "+
        "I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";}
    }
    //ask for record for a drug code
    port get_drug_record : iPCA_Types::'~DrugCodeEventPort' {
      @Assert{k=AssertKind::value; f="<< get_drug_recordValue : := "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
    }
    //fetched drug record, if given drug code is in drug library
    port the_drug_record : iPCA_Types::DrugRecordEventPort {
      @Assert{k=AssertKind::guaranty; f="<< I[[the_drug_record::itm::value::code,now]] = "+
        "I[[iPCA_Assertions::DRUG_CODE,now]] >>";}
    }
    //no library entry for given drug code
    port no_drug_found : EventPort {
      doc /* no drug found having the given drug code */
      @Assert{k=AssertKind::guaranty; f="<< NDF(DLS()) >>";}
    }
    //FOR SOME REASON THE ANTLR3 PARSER RECOGNIZES TWO COLONs RATHER THAN ONE DOUBLE_COLON
    //  {BLESS::Assertion=>"<< NDF(iPCA_Properties::Drug_Library_Size) >>";};
    port quit : '~EventPort' { doc /* replace "stop" for parent halting of thread */ }
    attribute :>> Dispatch_Protocol = new Thread_Properties::Dispatch_Protocol(Sporadic);
    //annex EMV2
    //  {**
    //  use types iPCA_Error_Model,ErrorLibrary;
    //  --drug library stops upon failure
    //  use behavior iPCA_Error_Model::FailStop;
    //  error propagations
    //  --loading the drug library is priviledged and presumed error-free
    //    load_drug_library: not in propagation {CommonErrors};
    //  -- *not* expecting any errors in the command to get a drug record
    //    get_drug_record: not in propagation {CommonErrors};
    //  -- fetched drug record could not be returned at all
    //    the_drug_record: out propagation {EarlyServiceTermination,ValueError};
    //  -- may fail to indicate when the drug was not found, but this could be checked by looking at
    //the drug record returned
    //--BRL removed
    //--    no_drug_found: out propagation {ItemOmission};
    //  flows  --three different log fault behaviors:  complete failure, corruption, and truncation
    //  --nothing returned from library when failed
    //    no_record_returned: error source the_drug_record{EarlyServiceTermination} when failed;
    //  --no no drug found
    //    no_confirm: error source the_drug_record{EarlyServiceTermination} when failed;
    //  end propagations;
    //  properties
    //  --how often does the drug library fail completely?
    //    EMV2::OccurrenceDistribution => iPCA_Properties::DrugLibraryFailureRate
    //      applies to fail;
    //  **};  --end of EMV2

    @Assert{n="DLL"; f="<< DLL : : I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";
      doc /* drug library loaded */}
    @Assert{n="NDF"; f="<< NDF : k~Nat : not (exists j~Nat that j < k and "+
      "I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = "+
      "I[[iPCA_Assertions::DRUG_CODE,now]]) >>";
      doc /* there is NO entry in the first k of the drug library having the drug code
        * (iPCA_Assertions' NDF) */}
    @Assert{n="INVW"; f="<< INVW : : I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and "+
      "NDF(valNat(I[[Drug_Library_Thread::k,now]])) >>";
      doc /* while loop invariant (BLESS INVW(dc:dc, k:k)) */}
    @Assert{n="DRUG_RECORD_HAS_CODE"; f="<< DRUG_RECORD_HAS_CODE : : "+
      "I[[Drug_Library_Thread::dr::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";
      doc /* the drug record dr has the drug code (iPCA_Assertions' DRUG_RECORD_HAS_CODE) */}
    @Assert{k=AssertKind::invariant; n="INV_DL"; f="<< INV_DL : : DLL() or "+
      "not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) >>";
      doc /* BLESS invariant <<DLL() or (dl=null)>>:  dl null, no value, is its value set
        * empty (null, an element, is not a value set) */}
    @Assert{k=AssertKind::'assume'; f="<< DLL() implies (forall j~Nat are "+
      "I[[Drug_Library_Thread::dl::records::code,now]]#(j) = "+
      "I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)) >>";
      doc /* the library loaded has DRUG_LIBRARY's records:  BLESS's value semantics, where
        * dl = DRUG_LIBRARY gives dl[j].code = DRUG_LIBRARY[j].code;  SFS's featureAccess has no
        * such law, equal values not making their features equal */}
    @Assert{k=AssertKind::'assume'; f="<< NDF(DLS()) implies "+
      "I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true >>";
      doc /* what the ghost DRUG_NOT_IN_LIBRARY is, which Alarm_Thread assumes when told:  no record
        * of the library has the drug code (2027-01-01) */}

    // BLESS variables
    attribute dl : iPCA_Types::DrugLibrary { doc /* the drug library;  BLESS := null */ }
    attribute dc : iPCA_Types::DrugCode {
      doc /* the requested drug code (BLESS's declare in dlt3) */ }
    attribute k : Natural { doc /* drug library index (BLESS's declare in dlt3) */ }
    attribute dr : iPCA_Types::DrugRecord {
      doc /* the drug record found (BLESS's declare in dlt3) */ }
  }

  //this represents the thread implementation that stores & retreives drug Library
  #whitebox part def 'Drug_Library_Thread.i' :> Drug_Library_Thread {
    attribute props : iPCA_Properties::iPCA_Properties { doc /* the pump's properties */ }
    state Drug_Library_Thread_States : StateMachine {
      doc
      /*
       * Changes from Drug_Library_Thread.i's BLESS annex:  the state machine is in the
       * implementation, where the AADL has the annex (2026-12-18), its variables the thread type's
       * attributes;  dlt3's local variables (declare dc, k, dr) are the thread's;  BLESS's arrays
       * are 0-based, dl[k] is dl.records#(k + 1) (KerML's seq#, 1-based);  BLESS's alternative (if
       * c1 ~> A [] c2 ~> B fi) is if c1 ... else if c2;  reading an event data port
       * (load_drug_library?(dl)) assigns its item's value;  initial state start is powerOn, done
       * is done_;  dlt3's while loop and if are not yet reduced by the SFS Proof Assistant;
       * "null" is the formula language's.  AXIOM_NDF (Size = k iff Size - k <= 0) is arithmetic,
       * left out.
       */
      state powerOn : InitialState {  /* BLESS start */
        @Assert{k=AssertKind::stateAssertion; f="<< not (exists v~Item that "+
          "v in I[[Drug_Library_Thread::dl,now]]) >>";} }
      state wait : CompleteState {  /* wait until first drug library is loaded */
        @Assert{k=AssertKind::stateAssertion; f="<< not (exists v~Item that "+
          "v in I[[Drug_Library_Thread::dl,now]]) >>";} }
      state run : CompleteState {  /* fetch record when asked */
        @Assert{k=AssertKind::stateAssertion; f="<< DLL() >>";} }
      state done_ : FinalState;  /* BLESS done */

      // powerOn, the InitialState, is entered at start

      transition dlt0 : Transition  // wait until first drug library is loaded
        first powerOn
        then wait;

      transition dlt1 : DispatchTransition  // load first drug library in dl
        first wait
        if Arrived(load_drug_library)
        do action {
          first start;
          then accept AadlEvent via load_drug_library {
            @Assert{k=AssertKind::post; f="<< not (exists v~Item that "+
              "v in I[[Drug_Library_Thread::dl,now]]) and "+
              "load_drug_library@now and "+
              "I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";} }
          then assign dl := load_drug_library.itm.value;
          then done;
        }
        then run;

      transition dlt2 : DispatchTransition  // put new drug library in dl
        first run
        if Arrived(load_drug_library)
        do action {
          first start;
          then accept AadlEvent via load_drug_library {
            @Assert{k=AssertKind::post; f="<< DLL() and load_drug_library@now and "+
              "I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >>";} }
          then assign dl := load_drug_library.itm.value;
          then done;
        }
        then run;

      transition dlt3 : DispatchTransition  // service drug look-up
        first run
        if Arrived(get_drug_record)
        do action {
          first start;
          then accept AadlEvent via get_drug_record {
            @Assert{k=AssertKind::post; f="<< DLL() and get_drug_record@now and "+
              "I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
          // read drug code from in port queue
          then assign dc := get_drug_record.itm.value {
            @Assert{k=AssertKind::pre; f="<< DLL() >>";}
            @Assert{k=AssertKind::post; f="<< I[[Drug_Library_Thread::dc,now]] = "+
              "I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>";} }
          then assign k := 0 {
            @Assert{k=AssertKind::post; f="<< I[[Drug_Library_Thread::dc,now]] = "+
              "I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and I[[Drug_Library_Thread::k,now]] "+
              "= 0 >>";} }
          // look through all records in the drug library
          then while dc != (dl.records#(k + 1)).code and
              props.Drug_Library_Size - k > 0 {
            @Assert{k=AssertKind::invariant; f="<< INVW() and "+
              "valNat(I[[Drug_Library_Thread::k,now]]) <= "+
              "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>";
              doc /* k <= the library's size:  so the search ending without the code gives k
                * equal to it (no_drug_found's precondition) */}
            @Assert{k=AssertKind::bound; f="<< V : := "+
              "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) - "+
              "valNat(I[[Drug_Library_Thread::k,now]]) >>";}
            assign k := k + 1;
          }
          // check whether drug code found
          then if (dl.records#(k + 1)).code == dc {
            // found drug with requested code:  return drug record
            assign dr := dl.records#(k + 1) {
              @Assert{k=AssertKind::post; f="<< DLL() and DRUG_RECORD_HAS_CODE() >>";} }
            then assign the_drug_record.itm.value := dr {
              @Assert{k=AssertKind::post; f="<< DLL() and "+
                "I[[the_drug_record::itm::value::code,now]] = "+
                "I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
            then send the_drug_record.itm via the_drug_record;
          } else if props.Drug_Library_Size - k <= 0 {
            // drug with code not found
            send new AadlEvent() via no_drug_found {
              @Assert{k=AssertKind::pre; f="<< INVW() and "+
                "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = "+
                "valNat(I[[Drug_Library_Thread::k,now]]) >>";}
              @Assert{k=AssertKind::post; f="<< DLL() >>";} }
          }
          then done;
        }
        then run;

      transition dlt4 : DispatchTransition  // stop thread
        first run
        if Arrived(quit)
        do action {
          first start;
          then accept AadlEvent via quit {
            @Assert{k=AssertKind::post; f="<< DLL() and quit@now >>";} }
          then done;
        }
        then done_;
    }
  }
}
