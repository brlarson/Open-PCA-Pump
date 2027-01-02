import PO
import DL_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# DL:  Drug_Library_Thread.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `DL_0.po` .. `DL_2.po`, its obligations
proved in `DL_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Drug_Library_Thread.i's state machine as `PO.Machine` sees it:  4 states, 2 of them complete,
  and 5 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `DL_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace DL

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Drug_Library_Thread.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  dl : KerML.Root.Element
  Drug_Library_Thread : Occurrence
  DRUG_LIBRARY : KerML.Root.Element
  iPCA_Assertions : Occurrence
  records : KerML.Root.Element
  code : KerML.Root.Element
  Drug_Library_Size : KerML.Root.Element
  iPCA_Properties : Occurrence
  DRUG_CODE : KerML.Root.Element
  DRUG_NOT_IN_LIBRARY : KerML.Root.Element
  dc : KerML.Root.Element
  k : KerML.Root.Element
  load_drug_library : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  get_drug_record : Occurrence
  quit : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  dr : KerML.Root.Element
  the_drug_record : Occurrence
  no_drug_found : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Drug_Library_Thread dl condNow) (Get iPCA_Assertions
    DRUG_LIBRARY condNow) → ∀ (j : ℕ), Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess Drug_Library_Thread dl) records) code) condNow) j) (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess iPCA_Assertions DRUG_LIBRARY) records) code)
    condNow) j)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get iPCA_Properties Drug_Library_Size condNow))) (Assert.DSLEq.eq
    (seqIndex (seqAt (featureAccess (featureAccess (featureAccess iPCA_Assertions DRUG_LIBRARY)
    records) code) condNow) (j + (1 : ℕ))) (Get iPCA_Assertions DRUG_CODE condNow))) →
    Assert.DSLEq.eq (Get iPCA_Assertions DRUG_NOT_IN_LIBRARY condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (0 : Set Item) (Get Drug_Library_Thread dc condNow)) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (0 : Set Item) (Get Drug_Library_Thread k condNow)) (Assert.DSLEq.eq (Get
    iPCA_Properties Drug_Library_Size condNow) (500 : Set Item)))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (∃ (v : Item), Assert.DSLMem.mem v (Get e.Drug_Library_Thread e.dl condNow))

/-- `M_run`:  << DLL() >> -/
def M_run (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY
    condNow)

/-- `Inv`:  << DLL() or not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) >> -/
def Inv (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLNot.neg (∃ (v : Item), Assert.DSLMem.mem v
    (Get e.Drug_Library_Thread e.dl condNow)))

/-- `dlt1`'s condition (its source's occurrence `o`). -/
def X_dlt1 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.load_drug_library e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.load_drug_library) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.load_drug_library e.incomingBuffer e.elements u))))

/-- `dlt2`'s condition (its source's occurrence `o`). -/
def X_dlt2 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.load_drug_library e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.load_drug_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.get_drug_record e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))

/-- `dlt3`'s condition (its source's occurrence `o`). -/
def X_dlt3 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.get_drug_record e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.load_drug_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.load_drug_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_drug_record) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.get_drug_record e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))

/-- `dlt4`'s condition (its source's occurrence `o`). -/
def X_dlt4 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.load_drug_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.load_drug_library e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.get_drug_record) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.get_drug_record e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u))))))

/-- `dlt1.1/R`:  << (not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]])) and load_drug_library@now >> -/
def «dlt1.1/R» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (v : Item), Assert.DSLMem.mem v (Get
    e.Drug_Library_Thread e.dl condNow))) (interpAt (Assert.DSLCond.toCond e.load_drug_library)
    condNow)

/-- `dlt1.1/Q`:  << not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now and I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >> -/
def «dlt1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (∃ (v : Item), Assert.DSLMem.mem v (Get
    e.Drug_Library_Thread e.dl condNow))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.load_drug_library) condNow) (Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow)
    (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)))

/-- `V_load_drug_library`:  << I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >> -/
def V_load_drug_library (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow)

/-- `dlt1.2/W`:  << (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) >> -/
def «dlt1.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_LIBRARY condNow)

/-- `dlt2.1/R`:  << DLL() and load_drug_library@now >> -/
def «dlt2.1/R» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (interpAt (Assert.DSLCond.toCond e.load_drug_library)
    condNow)

/-- `dlt2.1/Q`:  << DLL() and load_drug_library@now and I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]] >> -/
def «dlt2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.load_drug_library) condNow) (Assert.DSLEq.eq (GetIn e.load_drug_library e.itm e.value condNow)
    (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)))

/-- `dlt3.1/R`:  << DLL() and get_drug_record@now >> -/
def «dlt3.1/R» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (interpAt (Assert.DSLCond.toCond e.get_drug_record)
    condNow)

/-- `dlt3.1/Q`:  << (DLL() and get_drug_record@now and I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) and DLL() >> -/
def «dlt3.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow)
    (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.get_drug_record) condNow) (Assert.DSLEq.eq (GetIn e.get_drug_record
    e.itm e.value condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)))) (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))

/-- `V_get_drug_record`:  << I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >> -/
def V_get_drug_record (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value condNow) (Get e.iPCA_Assertions
    e.DRUG_CODE condNow)

/-- `dlt3.2/Q`:  << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >> -/
def «dlt3.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl
    condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))

/-- `dlt3.2/W`:  << I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >> -/
def «dlt3.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl
    condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))

/-- `dlt3.3/Q`:  << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and I[[Drug_Library_Thread::k,now]] = 0 >> -/
def «dlt3.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))
    (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.k condNow) (0 : Set Item)))

/-- `dlt3.3/W`:  << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and 0 = 0 >> -/
def «dlt3.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))
    (Assert.DSLEq.eq (0 : ℕ) (0 : ℕ)))

/-- `dlt3.4/Q`:  << (INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) and (not ((not (I[[Drug_Library_Thread::dc,now]] = I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1))) and (500 - I[[Drug_Library_Thread::k,now]] >  ... >> -/
def «dlt3.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dc condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))
    (Assert.DSLLe.le (valNat (Get e.Drug_Library_Thread e.k condNow)) (valNat (Get e.iPCA_Properties
    e.Drug_Library_Size condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat
    (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))))) (Assert.DSLLt.lt (0 : Set Item) ((500 :
    Set Item) - Get e.Drug_Library_Thread e.k condNow))))

/-- `dlt3.4/I`:  << INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >> -/
def «dlt3.4/I» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow)
    (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))
    (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get
    e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j +
    (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow)))))) (Assert.DSLLe.le (valNat (Get
    e.Drug_Library_Thread e.k condNow)) (valNat (Get e.iPCA_Properties e.Drug_Library_Size
    condNow)))

/-- `dlt3.4`'s test. -/
def «dlt3.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow)
    (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.Drug_Library_Thread e.dl)
    e.records) e.code) condNow) (valNat (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ)))))
    (Assert.DSLLt.lt (0 : Set Item) ((500 : Set Item) - Get e.Drug_Library_Thread e.k condNow))

/-- `dlt3.4.2/P`:  << (INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) and ((not (I[[Drug_Library_Thread::dc,now]] = I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0)) >> -/
def «dlt3.4.2/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dc condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))
    (Assert.DSLLe.le (valNat (Get e.Drug_Library_Thread e.k condNow)) (valNat (Get e.iPCA_Properties
    e.Drug_Library_Size condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dc condNow) (seqIndex (seqAt (featureAccess (featureAccess
    (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat (Get
    e.Drug_Library_Thread e.k condNow) + (1 : ℕ))))) (Assert.DSLLt.lt (0 : Set Item) ((500 : Set
    Item) - Get e.Drug_Library_Thread e.k condNow)))

/-- `dlt3.4.2/W`:  << (I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and (not (exists j~Nat that j < valNat((I[[Drug_Library_Thread::k,now]] + 1)) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))) and valNat((I[[Drug_Library_Threa ... >> -/
def «dlt3.4.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow)
    (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))
    (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get
    e.Drug_Library_Thread e.k condNow + (1 : Set Item)))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))
    (Assert.DSLLe.le (valNat (Get e.Drug_Library_Thread e.k condNow + (1 : Set Item))) (valNat (Get
    e.iPCA_Properties e.Drug_Library_Size condNow)))

/-- `dlt3.5`'s test. -/
def «dlt3.5/B» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess
    e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat (Get e.Drug_Library_Thread e.k
    condNow) + (1 : ℕ))) (Get e.Drug_Library_Thread e.dc condNow)

/-- `dlt3.5.1/P`:  << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) and (not ((not (I[[Drug_Library_Thread::dc,now]] = I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > ... >> -/
def «dlt3.5.1/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Drug_Library_Thread e.dc condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))
    (Assert.DSLLe.le (valNat (Get e.Drug_Library_Thread e.k condNow)) (valNat (Get e.iPCA_Properties
    e.Drug_Library_Size condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat
    (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))))) (Assert.DSLLt.lt (0 : Set Item) ((500 :
    Set Item) - Get e.Drug_Library_Thread e.k condNow))))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code)
    condNow) (valNat (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))) (Get e.Drug_Library_Thread
    e.dc condNow))

/-- `dlt3.5.1.1/Q`:  << DLL() and DRUG_RECORD_HAS_CODE() >> -/
def «dlt3.5.1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLEq.eq (GetIn e.Drug_Library_Thread e.dr
    e.code condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `dlt3.5.1.1/W`:  << DLL() and (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]) >> -/
def «dlt3.5.1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat
    (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `dlt3.5.1.2/Q`:  << DLL() and I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >> -/
def «dlt3.5.1.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLEq.eq (interpValAt (featureAccess
    (featureAccess (featureAccess e.the_drug_record e.itm) e.value) e.code).valueAt condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `dlt3.5.1.2/W`:  << DLL() and I[[Drug_Library_Thread::dr::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >> -/
def «dlt3.5.1.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLEq.eq (GetIn e.Drug_Library_Thread e.dr
    e.code condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `dlt3.5.2/P`:  << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) and (not ((not (I[[Drug_Library_Thread::dc,now]] = I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > ... >> -/
def «dlt3.5.2/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Drug_Library_Thread e.dc condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dl condNow) (Get
    e.iPCA_Assertions e.DRUG_LIBRARY condNow)) (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj
    (Assert.DSLLt.lt j (valNat (Get e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex
    (seqAt (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))))
    (Assert.DSLLe.le (valNat (Get e.Drug_Library_Thread e.k condNow)) (valNat (Get e.iPCA_Properties
    e.Drug_Library_Size condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow) (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.Drug_Library_Thread e.dl) e.records) e.code) condNow) (valNat
    (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))))) (Assert.DSLLt.lt (0 : Set Item) ((500 :
    Set Item) - Get e.Drug_Library_Thread e.k condNow))))) (Assert.DSLNot.neg (Assert.DSLEq.eq
    (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.Drug_Library_Thread e.dl)
    e.records) e.code) condNow) (valNat (Get e.Drug_Library_Thread e.k condNow) + (1 : ℕ))) (Get
    e.Drug_Library_Thread e.dc condNow)))

/-- `dlt3.5.2`'s test. -/
def «dlt3.5.2/B» (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le ((500 : Set Item) - Get e.Drug_Library_Thread e.k condNow) (0 : Set Item)

/-- `dlt3.5.2.1/Q`:  << INVW() and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = valNat(I[[Drug_Library_Thread::k,now]]) >> -/
def «dlt3.5.2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Drug_Library_Thread e.dc condNow)
    (Get e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Drug_Library_Thread e.dl condNow) (Get e.iPCA_Assertions e.DRUG_LIBRARY condNow))
    (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat (Get
    e.Drug_Library_Thread e.k condNow))) (Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records) e.code) condNow) (j +
    (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow)))))) (Assert.DSLEq.eq (valNat (Get
    e.iPCA_Properties e.Drug_Library_Size condNow)) (valNat (Get e.Drug_Library_Thread e.k
    condNow)))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `dlt1.1`:  `accept AadlEvent via load_drug_library` does. -/
def «sem:dlt1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt1.1/R» e) (birth a) → («dlt1.1/R» e) (effectiveEnd a)) ∧ (V_load_drug_library e) (effectiveEnd a)

/-- What a performance `a` of `dlt1.2`:  `assign dl := load_drug_library.itm.value` does. -/
def «sem:dlt1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt1.2/W» e) (birth a) → (M_run e) (effectiveEnd a))

/-- What a performance `a` of `dlt1`:  `first start; then accept AadlEvent via load_drug_library { @Assert{k=AssertKind:` does. -/
def «sem:dlt1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («dlt1.1/R» e) a a1 ∧ Carry («dlt1.1/Q» e) a1 a2 ∧ CarryDone (M_run e) a2 a ∧
    «sem:dlt1.1» e a1 ∧ «sem:dlt1.2» e a2

/-- What a performance `a` of `dlt2.1`:  `accept AadlEvent via load_drug_library` does. -/
def «sem:dlt2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt2.1/R» e) (birth a) → («dlt2.1/R» e) (effectiveEnd a)) ∧ (V_load_drug_library e) (effectiveEnd a)

/-- What a performance `a` of `dlt2.2`:  `assign dl := load_drug_library.itm.value` does. -/
def «sem:dlt2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt1.2/W» e) (birth a) → (M_run e) (effectiveEnd a))

/-- What a performance `a` of `dlt2`:  `first start; then accept AadlEvent via load_drug_library { @Assert{k=AssertKind:` does. -/
def «sem:dlt2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («dlt2.1/R» e) a a1 ∧ Carry («dlt2.1/Q» e) a1 a2 ∧ CarryDone (M_run e) a2 a ∧
    «sem:dlt2.1» e a1 ∧ «sem:dlt2.2» e a2

/-- What a performance `a` of `dlt3.1`:  `accept AadlEvent via get_drug_record` does. -/
def «sem:dlt3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.1/R» e) (birth a) → («dlt3.1/R» e) (effectiveEnd a)) ∧ (V_get_drug_record e) (effectiveEnd a)

/-- What a performance `a` of `dlt3.2`:  `assign dc := get_drug_record.itm.value` does. -/
def «sem:dlt3.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.2/W» e) (birth a) → («dlt3.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dlt3.3`:  `assign k := 0` does. -/
def «sem:dlt3.3» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.3/W» e) (birth a) → («dlt3.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dlt3.4.2`:  `assign k := k + 1` does. -/
def «sem:dlt3.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.4.2/W» e) (birth a) → («dlt3.4/I» e) (effectiveEnd a))

/-- What a performance `a` of `dlt3.4`:  `while dc != (dl.records#(k + 1)).code and props.Drug_Library_Size - k > 0 { @Ass` does. -/
def «sem:dlt3.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ (n : ℕ) (iter : ℕ → Occurrence),
    (n = 0 → ¬ («dlt3.4/W» e) (birth a) ∧ birth a = effectiveEnd a) ∧ (0 < n → birth (iter 0) = birth a) ∧
    (∀ k, k < n → («dlt3.4/W» e) (birth (iter k))) ∧
    (0 < n → effectiveEnd (iter (n - 1)) = effectiveEnd a ∧ (False ∨ ¬ («dlt3.4/W» e) (effectiveEnd (iter (n - 1))))) ∧
    (∀ k, Carry («dlt3.4/I» e) (iter k) (iter (k + 1))) ∧ (∀ k, «sem:dlt3.4.2» e (iter k))

/-- What a performance `a` of `dlt3.5.1.1`:  `assign dr := dl.records#(k + 1)` does. -/
def «sem:dlt3.5.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.5.1.1/W» e) (birth a) → («dlt3.5.1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dlt3.5.1.2`:  `assign the_drug_record.itm.value := dr` does. -/
def «sem:dlt3.5.1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.5.1.2/W» e) (birth a) → («dlt3.5.1.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dlt3.5.1.3`:  `send the_drug_record.itm via the_drug_record` does. -/
def «sem:dlt3.5.1.3» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.5.1.2/Q» e) (birth a) → («dlt3.5.1.2/Q» e) (effectiveEnd a)) ∧ Occurs e.the_drug_record (effectiveEnd a)

/-- What a performance `a` of `dlt3.5.1`:  `first start; // found drug with requested code: return drug record then assign d` does. -/
def «sem:dlt3.5.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («dlt3.5.1/P» e) a a1 ∧ Carry («dlt3.5.1.1/Q» e) a1 a2 ∧ Carry («dlt3.5.1.2/Q» e) a2 a3 ∧ CarryDone (M_run e) a3 a ∧
    «sem:dlt3.5.1.1» e a1 ∧ «sem:dlt3.5.1.2» e a2 ∧ «sem:dlt3.5.1.3» e a3

/-- What a performance `a` of `dlt3.5.2.2`:  `send new AadlEvent() via no_drug_found` does. -/
def «sem:dlt3.5.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«dlt3.5.2.1/Q» e) (birth a) → («dlt3.5.2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.no_drug_found (effectiveEnd a)

/-- What a performance `a` of `dlt3.5.2`:  `if props.Drug_Library_Size - k <= 0 { // drug with code not found send new AadlE` does. -/
def «sem:dlt3.5.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ th : Occurrence, IfThenSemantics («dlt3.5.2/B» e) a th ∧ CarryTest («dlt3.5.2.1/Q» e) a th ∧ «sem:dlt3.5.2.2» e th

/-- What a performance `a` of `dlt3.5`:  `if (dl.records#(k + 1)).code == dc { // found drug with requested code: return d` does. -/
def «sem:dlt3.5» (e : Env) (a : Occurrence) : Prop :=
  ∃ th el : Occurrence, IfThenElseSemantics («dlt3.5/B» e) a th el ∧ CarryTest («dlt3.5.1/P» e) a th ∧
    CarryTest («dlt3.5.2/P» e) a el ∧ «sem:dlt3.5.1» e th ∧ «sem:dlt3.5.2» e el

/-- What a performance `a` of `dlt3`:  `first start; then accept AadlEvent via get_drug_record { @Assert{k=AssertKind::p` does. -/
def «sem:dlt3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («dlt3.1/R» e) a a1 ∧ Carry («dlt3.1/Q» e) a1 a2 ∧ Carry («dlt3.2/Q» e) a2 a3 ∧ Carry («dlt3.3/Q» e) a3 a4 ∧ Carry («dlt3.4/Q» e) a4 a5 ∧ CarryDone (M_run e) a5 a ∧
    «sem:dlt3.1» e a1 ∧ «sem:dlt3.2» e a2 ∧ «sem:dlt3.3» e a3 ∧ «sem:dlt3.4» e a4 ∧ «sem:dlt3.5» e a5

/-- What a performance `a` of `dlt4`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:dlt4» (e : Env) (a : Occurrence) : Prop :=
  True

open DL_2.Drug_Library_Thread.i in
section
theorem «tri:dlt1.1» (e : Env) (a : Occurrence) (h : «sem:dlt1.1» e a) :
    Triple («dlt1.1/R» e) a («dlt1.1/Q» e) :=
  fun hp => («dlt1.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) ⟨h.1 hp, h.2⟩)

theorem «tri:dlt1.2» (e : Env) (a : Occurrence) (h : «sem:dlt1.2» e a) :
    Triple («dlt1.1/Q» e) a (M_run e) :=
  reduce_assignment h (fun t h => («dlt1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt1» (e : Env) (a : Occurrence) (h : «sem:dlt1» e a) :
    Triple («dlt1.1/R» e) a (M_run e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:dlt1.1» e a1 hs1)) hc1 («tri:dlt1.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:dlt2.1» (e : Env) (a : Occurrence) (h : «sem:dlt2.1» e a) :
    Triple («dlt2.1/R» e) a («dlt2.1/Q» e) :=
  fun hp => («dlt2.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) ⟨h.1 hp, h.2⟩)

theorem «tri:dlt2.2» (e : Env) (a : Occurrence) (h : «sem:dlt2.2» e a) :
    Triple («dlt2.1/Q» e) a (M_run e) :=
  reduce_assignment h (fun t h => («dlt2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt2» (e : Env) (a : Occurrence) (h : «sem:dlt2» e a) :
    Triple («dlt2.1/R» e) a (M_run e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:dlt2.1» e a1 hs1)) hc1 («tri:dlt2.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:dlt3.1» (e : Env) (a : Occurrence) (h : «sem:dlt3.1» e a) :
    Triple («dlt3.1/R» e) a («dlt3.1/Q» e) :=
  fun hp => («dlt3.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) ⟨h.1 hp, h.2⟩)

theorem «tri:dlt3.2» (e : Env) (a : Occurrence) (h : «sem:dlt3.2» e a) :
    Triple («dlt3.1/Q» e) a («dlt3.2/Q» e) :=
  reduce_assignment h (fun t h => («dlt3.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.3» (e : Env) (a : Occurrence) (h : «sem:dlt3.3» e a) :
    Triple («dlt3.2/Q» e) a («dlt3.3/Q» e) :=
  reduce_assignment h (fun t h => («dlt3.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.4.2» (e : Env) (a : Occurrence) (h : «sem:dlt3.4.2» e a) :
    Triple («dlt3.4.2/P» e) a («dlt3.4/I» e) :=
  reduce_assignment h (fun t h => («dlt3.4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.4» (e : Env) (a : Occurrence) (h : «sem:dlt3.4» e a) :
    Triple («dlt3.3/Q» e) a («dlt3.4/Q» e) :=
  by obtain ⟨n, iter, hnone, hfirst, hrun, hlast, hc, hb⟩ := h
     exact triple_while (I := («dlt3.4/I» e)) (J := («dlt3.4/I» e)) (W := («dlt3.4/W» e)) (U := fun _ => False) hnone hfirst hrun
       (fun _ _ h => h) hlast (fun t h => («dlt3.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
       (fun t h => by show («dlt3.4.2/P» e) t; (dsimp only [Inv, M_powerOn, M_run, V_get_drug_record, V_load_drug_library, «dlt1.1/Q», «dlt1.1/R», «dlt1.2/W», «dlt2.1/Q», «dlt2.1/R», «dlt3.1/Q», «dlt3.1/R», «dlt3.2/Q», «dlt3.2/W», «dlt3.3/Q», «dlt3.3/W», «dlt3.4.2/P», «dlt3.4.2/W», «dlt3.4/I», «dlt3.4/Q», «dlt3.4/W»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption))
       (fun k => «tri:dlt3.4.2» e (iter k) (hb k)) (fun _ h => h.1)
       (fun t h => by show («dlt3.4/Q» e) t; (dsimp only [Inv, M_powerOn, M_run, V_get_drug_record, V_load_drug_library, «dlt1.1/Q», «dlt1.1/R», «dlt1.2/W», «dlt2.1/Q», «dlt2.1/R», «dlt3.1/Q», «dlt3.1/R», «dlt3.2/Q», «dlt3.2/W», «dlt3.3/Q», «dlt3.3/W», «dlt3.4.2/P», «dlt3.4.2/W», «dlt3.4/I», «dlt3.4/Q», «dlt3.4/W»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption))
       (fun _ h => h.2.elim) hc

theorem «tri:dlt3.5.1.1» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.1.1» e a) :
    Triple («dlt3.5.1/P» e) a («dlt3.5.1.1/Q» e) :=
  reduce_assignment h (fun t h => («dlt3.5.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.5.1.2» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.1.2» e a) :
    Triple («dlt3.5.1.1/Q» e) a («dlt3.5.1.2/Q» e) :=
  reduce_assignment h (fun t h => («dlt3.5.1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.5.1.3» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.1.3» e a) :
    Triple («dlt3.5.1.2/Q» e) a (M_run e) :=
  (reduce_send_event_port (M := («dlt3.5.1.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («dlt3.5.1.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:dlt3.5.1» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.1» e a) :
    Triple («dlt3.5.1/P» e) a (M_run e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:dlt3.5.1.1» e a1 hs1)) hc1 («tri:dlt3.5.1.2» e a2 hs2)) hc2 («tri:dlt3.5.1.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:dlt3.5.2.2» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.2.2» e a) :
    Triple («dlt3.5.2.1/Q» e) a (M_run e) :=
  (reduce_send_event_port (M := («dlt3.5.2.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («dlt3.5.2.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:dlt3.5.2» (e : Env) (a : Occurrence) (h : «sem:dlt3.5.2» e a) :
    Triple («dlt3.5.2/P» e) a (M_run e) :=
  by obtain ⟨th, hsem, hct, hst⟩ := h
     exact reduce_if_then hsem (fun t h => («dlt3.5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) hct (triple_consequence (fun _ h => h) («tri:dlt3.5.2.2» e th hst) (fun _ h => h))
       (fun t h => («dlt3.5.2.3» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:dlt3.5» (e : Env) (a : Occurrence) (h : «sem:dlt3.5» e a) :
    Triple («dlt3.4/Q» e) a (M_run e) :=
  by obtain ⟨th, el, hsem, hct, hce, hst, hse⟩ := h
     exact reduce_if_then_else hsem (fun _ h => h) hct (triple_consequence (fun _ h => h) («tri:dlt3.5.1» e th hst) (fun _ h => h))
       (fun _ h => h) hce (triple_consequence (fun _ h => h) («tri:dlt3.5.2» e el hse) (fun _ h => h))

theorem «tri:dlt3» (e : Env) (a : Occurrence) (h : «sem:dlt3» e a) :
    Triple («dlt3.1/R» e) a (M_run e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:dlt3.1» e a1 hs1)) hc1 («tri:dlt3.2» e a2 hs2)) hc2 («tri:dlt3.3» e a3 hs3)) hc3 («tri:dlt3.4» e a4 hs4)) hc4 («tri:dlt3.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:dlt4» (e : Env) (a : Occurrence) (h : «sem:dlt4» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

end

/-! ## Its state machine -/

inductive State | powerOn | wait | run | done_

inductive Trans
  | dlt0
  | dlt1
  | dlt2
  | dlt3
  | dlt4

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .wait => (M_powerOn e)
  | .run => (M_run e)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .dlt0 => .powerOn
  | .dlt1 => .wait
  | .dlt2 => .run
  | .dlt3 => .run
  | .dlt4 => .run

def target : Trans → State
  | .dlt0 => .wait
  | .dlt1 => .run
  | .dlt2 => .run
  | .dlt3 => .run
  | .dlt4 => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .dlt0, _ => (fun _ => True)
  | .dlt1, o => (X_dlt1 e o)
  | .dlt2, o => (X_dlt2 e o)
  | .dlt3, o => (X_dlt3 e o)
  | .dlt4, o => (X_dlt4 e o)

def complete : State → Prop
  | .powerOn => False
  | .wait => True
  | .run => True
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .wait => False
  | .run => False
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .dlt0, _, a => (M_powerOn e) (birth a) → (M_powerOn e) (effectiveEnd a)
  | .dlt1, _, a => ∃ eff : Occurrence, CarryTest («dlt1.1/R» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dlt1» e eff
  | .dlt2, _, a => ∃ eff : Occurrence, CarryTest («dlt2.1/R» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dlt2» e eff
  | .dlt3, _, a => ∃ eff : Occurrence, CarryTest («dlt3.1/R» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dlt3» e eff
  | .dlt4, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dlt4» e eff

/-- Drug_Library_Thread.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := assertion e
  invariant := (Inv e)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open DL_2.Drug_Library_Thread.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- dlt0:  powerOn -> wait
    exact triple_no_effect hp (fun t h => (dlt0 _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.1))
  · -- dlt1:  wait -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dlt1 o t → («dlt1.1/R» e) t := fun t h => («dlt1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:dlt1» e eff hs (hc (hpre _ hP))
  · -- dlt2:  run -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dlt2 o t → («dlt2.1/R» e) t := fun t h => («dlt2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:dlt2» e eff hs (hc (hpre _ hP))
  · -- dlt3:  run -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dlt3 o t → («dlt3.1/R» e) t := fun t h => («dlt3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:dlt3» e eff hs (hc (hpre _ hP))
  · -- dlt4:  run -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dlt4 o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:dlt4» e eff hs (hc (hpre _ hP))

open DL_2.Drug_Library_Thread.i in
/-- Drug_Library_Thread.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · exact (wait_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
    · exact (run_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.dlt0, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- **Drug_Library_Thread.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem DL_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0))) :
    Correct (machine e) r :=
  machine_correct _ (vcs e) r fun h0 => by
    obtain ⟨hs, ha⟩ := hinit h0
    show assertion e (r.state 0) _
    rw [hs]
    exact ha

/-! ## Its sends

Whenever a transition is taken in a run as above, each send in its effect (by succession and
fork) is performed:  via an event port, its event, with the port's guaranty, if it has one,
true when it starts;  via a data port, with the port's guaranties and value true when it
starts.  What a receiver connected to the port may assume (`PO.Composite`).
Not covered:  `dlt3.5.1.3` (via `the_drug_record`):  in an `if` or a loop; `dlt3.5.2.2` (via `no_drug_found`):  in
an `if` or a loop.
-/

end DL
