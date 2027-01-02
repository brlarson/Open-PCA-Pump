import PO
import EL_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# EL:  Event_Logger_Thread.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `EL_0.po` .. `EL_2.po`, its obligations
proved in `EL_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Event_Logger_Thread.i's state machine as `PO.Machine` sees it:  3 states, 1 of them complete,
  and 5 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `EL_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace EL

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Event_Logger_Thread.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  pending : KerML.Root.Element
  Event_Logger_Thread : Occurrence
  EVENT_LOG : KerML.Root.Element
  records : KerML.Root.Element
  iPCA_Assertions : Occurrence
  overwritten : KerML.Root.Element
  event_count : KerML.Root.Element
  an_event : KerML.Root.Element
  Event_Log_Size : KerML.Root.Element
  iPCA_Properties : Occurrence
  log : KerML.Root.Element
  get_event_log : Occurrence
  log_event : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  NEW_EVENT_RECORD : KerML.Root.Element
  the_event_log : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Event_Logger_Thread pending condNow) trueItem →
    Assert.DSLEq.eq (seqIndex (GetSeqIn iPCA_Assertions EVENT_LOG records condNow) (valNat (Get
    Event_Logger_Thread overwritten condNow) + valNat (Get Event_Logger_Thread event_count condNow)
    + (1 : ℕ))) (Get Event_Logger_Thread an_event condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le (0
    : Set Item) (Get Event_Logger_Thread event_count condNow)) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (0 : Set Item) (Get Event_Logger_Thread overwritten condNow)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Event_Logger_Thread pending condNow) trueItem)
    (Assert.DSLEq.eq (Get Event_Logger_Thread pending condNow) falseItem)) (Assert.DSLEq.eq (Get
    iPCA_Properties Event_Log_Size condNow) (1500 : Set Item)))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]] = ... >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) falseItem)))

/-- `M_received`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]] = ... >> -/
def M_received (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) trueItem)))

/-- `Inv`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >> -/
def Inv (e : Env) : Condition := fun condNow =>
    (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count condNow)),
    Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex (GetSeqIn
    e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k)))

/-- `append`s guard. -/
def X_append (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (Get e.Event_Logger_Thread e.event_count condNow) (1500 : Set Item)

/-- `overwrite`s guard. -/
def X_overwrite (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Event_Logger_Thread e.event_count condNow) (1500 : Set Item)

/-- `elt1`'s condition (its source's occurrence `o`). -/
def X_elt1 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.log_event) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.log_event e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.log_event) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.log_event
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.get_event_log) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.get_event_log e.incomingBuffer
    e.elements u)))))

/-- `elt2`'s condition (its source's occurrence `o`). -/
def X_elt2 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.get_event_log)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.get_event_log e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.log_event) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.log_event e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.get_event_log) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.get_event_log e.incomingBuffer e.elements u)))))

/-- `received/serban`:  << (I[[Event_Logger_Thread::event_count,now]] < 1500) or (I[[Event_Logger_Thread::event_count,now]] = 1500) >> -/
def «received/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLt.lt (Get e.Event_Logger_Thread e.event_count condNow) (1500 : Set
    Item)) (Assert.DSLEq.eq (Get e.Event_Logger_Thread e.event_count condNow) (1500 : Set Item))

/-- `elt1.1/R`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and (size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])) and (valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])) and log_event@now >> -/
def «elt1.1/R» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (interpAt (Assert.DSLCond.toCond
    e.log_event) condNow)))

/-- `elt1.1/Q`:  << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and log_event@now and I[[log_event::itm::v ... >> -/
def «elt1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread
    e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow)
    k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.log_event) condNow) (Assert.DSLEq.eq (GetIn e.log_event e.itm
    e.value condNow) (Get e.iPCA_Assertions e.NEW_EVENT_RECORD condNow)))))) (Assert.DSLAnd.conj (∀
    k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count condNow)), Assert.DSLEq.eq
    (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions
    e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread e.overwritten condNow) + k)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread e.log condNow).length (valNat
    (Get e.Event_Logger_Thread e.event_count condNow))) (Assert.DSLLe.le (valNat (Get
    e.Event_Logger_Thread e.event_count condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size
    condNow)))))

/-- `V_log_event`:  << I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >> -/
def V_log_event (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.log_event e.itm e.value condNow) (Get e.iPCA_Assertions
    e.NEW_EVENT_RECORD condNow)

/-- `elt1.2/Q`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::an_event,now]]  ... >> -/
def «elt1.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.an_event condNow) (Get e.iPCA_Assertions e.NEW_EVENT_RECORD condNow))))

/-- `elt1.2/W`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[log_event::itm::value,now]] = I[[iPC ... >> -/
def «elt1.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (GetIn e.log_event
    e.itm e.value condNow) (Get e.iPCA_Assertions e.NEW_EVENT_RECORD condNow))))

/-- `elt1.3/W`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and true = true >> -/
def «elt1.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq trueItem trueItem)))

/-- `append/P`:  << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]]  ... >> -/
def «append/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread
    e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow)
    k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) trueItem)))) (Assert.DSLLt.lt (Get
    e.Event_Logger_Thread e.event_count condNow) (1500 : Set Item))

/-- `append.1/Q`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >> -/
def «append.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k)
    (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ))) (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow)
    + (1 : ℕ)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))))

/-- `append.1/W`:  << (forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are (if (k) = size(I[[Event_Logger_Thread::log,now]]) + 1 then I[[Event_Logger_Thread::an_event,now]] else I[[Event_Logger_Thread::log,now]]#(k)) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Threa ... >> -/
def «append.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ)), Assert.DSLEq.eq (if Assert.DSLEq.eq k ((GetSeq e.Event_Logger_Thread e.log
    condNow).length + (1 : ℕ)) then Get e.Event_Logger_Thread e.an_event condNow else seqIndex
    (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions
    e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread e.overwritten condNow) + k)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq ((GetSeq e.Event_Logger_Thread e.log condNow).length +
    (1 : ℕ)) (valNat (Get e.Event_Logger_Thread e.event_count condNow) + (1 : ℕ))) (Assert.DSLLe.le
    (valNat (Get e.Event_Logger_Thread e.event_count condNow) + (1 : ℕ)) (valNat (Get
    e.iPCA_Properties e.Event_Log_Size condNow))))

/-- `append.2/Q`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pen ... >> -/
def «append.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k)
    (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread
    e.event_count condNow) + (1 : ℕ)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow)))
    (Assert.DSLEq.eq (Get e.Event_Logger_Thread e.pending condNow) falseItem)))

/-- `append.2/W`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and false = false >> -/
def «append.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k)
    (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow) + (1 : ℕ))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread
    e.event_count condNow) + (1 : ℕ)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow)))
    (Assert.DSLEq.eq falseItem falseItem)))

/-- `append.3/W`:  << (forall k~Nat in 1 .. valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) are I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)) and size(I[[Event_Logger_Thread::log,now]]) = valNat((I[[Event_Logger_Thread ... >> -/
def «append.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow + (1 : Set Item))), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log
    condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow + (1 : Set Item)))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get
    e.Event_Logger_Thread e.event_count condNow + (1 : Set Item))) (valNat (Get e.iPCA_Properties
    e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get e.Event_Logger_Thread e.pending condNow)
    falseItem)))

/-- `overwrite/P`:  << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]]  ... >> -/
def «overwrite/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread
    e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow)
    k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) trueItem)))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.event_count condNow) (1500 : Set Item))

/-- `overwrite.1/Q`:  << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >> -/
def «overwrite.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + (1 : ℕ) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow)) (valNat
    (Get e.iPCA_Properties e.Event_Log_Size condNow))))

/-- `overwrite.1/W`:  << (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are (if (k) = (size(I[[Event_Logger_Thread::log,now]]) - 1) + 1 then I[[Event_Logger_Thread::an_event,now]] else I[[Event_Logger_Thread::log,now]]#((k) + 1)) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger ... >> -/
def «overwrite.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (if Assert.DSLEq.eq k ((GetSeq e.Event_Logger_Thread e.log
    condNow).length - (1 : ℕ) + (1 : ℕ)) then Get e.Event_Logger_Thread e.an_event condNow else
    seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) (k + (1 : ℕ))) (seqIndex (GetSeqIn
    e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + (1 : ℕ) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq ((GetSeq
    e.Event_Logger_Thread e.log condNow).length - (1 : ℕ) + (1 : ℕ)) (valNat (Get
    e.Event_Logger_Thread e.event_count condNow))) (Assert.DSLLe.le (valNat (Get
    e.Event_Logger_Thread e.event_count condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size
    condNow))))

/-- `overwrite.2/Q`:  << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,no ... >> -/
def «overwrite.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + (1 : ℕ) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) falseItem)))

/-- `overwrite.2/W`:  << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and false = false >> -/
def «overwrite.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + (1 : ℕ) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq falseItem
    falseItem)))

/-- `overwrite.3/W`:  << (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat((I[[Event_Logger_Thread::overwritten,now]] + 1)) + k)) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread: ... >> -/
def «overwrite.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow + (1 : Set Item)) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get
    e.Event_Logger_Thread e.pending condNow) falseItem)))

/-- `elt2.1/Q`:  << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]]  ... >> -/
def «elt2.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread
    e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow)
    k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get
    e.Event_Logger_Thread e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq
    e.Event_Logger_Thread e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)) (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.Event_Logger_Thread e.pending condNow) falseItem) (interpAt
    (Assert.DSLCond.toCond e.get_event_log) condNow))))) (Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ)
    (valNat (Get e.Event_Logger_Thread e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq
    e.Event_Logger_Thread e.log condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG
    e.records condNow) (valNat (Get e.Event_Logger_Thread e.overwritten condNow) + k)))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread e.log condNow).length (valNat
    (Get e.Event_Logger_Thread e.event_count condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat
    (Get e.Event_Logger_Thread e.event_count condNow)) (valNat (Get e.iPCA_Properties
    e.Event_Log_Size condNow))) (Assert.DSLEq.eq (Get e.Event_Logger_Thread e.pending condNow)
    falseItem))))

/-- `elt2.2/Q`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]] = ... >> -/
def «elt2.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Event_Logger_Thread e.pending condNow) falseItem) (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get
    e.Event_Logger_Thread e.event_count condNow)), Assert.DSLEq.eq (seqIndex (seqAt (featureAccess
    (featureAccess (featureAccess e.the_event_log e.itm) e.value) e.records) condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))))))

/-- `elt2.2/W`:  << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and I[[Event_Logger_Thread::pending,now]] = ... >> -/
def «elt2.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count
    condNow)), Assert.DSLEq.eq (seqIndex (GetSeq e.Event_Logger_Thread e.log condNow) k) (seqIndex
    (GetSeqIn e.iPCA_Assertions e.EVENT_LOG e.records condNow) (valNat (Get e.Event_Logger_Thread
    e.overwritten condNow) + k))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetSeq e.Event_Logger_Thread
    e.log condNow).length (valNat (Get e.Event_Logger_Thread e.event_count condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (valNat (Get e.Event_Logger_Thread e.event_count condNow))
    (valNat (Get e.iPCA_Properties e.Event_Log_Size condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Event_Logger_Thread e.pending condNow) falseItem) (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get
    e.Event_Logger_Thread e.event_count condNow)), Assert.DSLEq.eq (seqIndex (GetSeq
    e.Event_Logger_Thread e.log condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG
    e.records condNow) (valNat (Get e.Event_Logger_Thread e.overwritten condNow) + k))))))

/-- `the_event_log/M`:  << forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[the_event_log::itm::value::records,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k) >> -/
def «the_event_log/M» (e : Env) : Condition := fun condNow =>
    (∀ k ∈ Set.Icc (1 : ℕ) (valNat (Get e.Event_Logger_Thread e.event_count condNow)),
    Assert.DSLEq.eq (seqIndex (seqAt (featureAccess (featureAccess (featureAccess e.the_event_log
    e.itm) e.value) e.records) condNow) k) (seqIndex (GetSeqIn e.iPCA_Assertions e.EVENT_LOG
    e.records condNow) (valNat (Get e.Event_Logger_Thread e.overwritten condNow) + k)))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `elt1.1`:  `accept AadlEvent via log_event` does. -/
def «sem:elt1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«elt1.1/R» e) (birth a) → («elt1.1/R» e) (effectiveEnd a)) ∧ (V_log_event e) (effectiveEnd a)

/-- What a performance `a` of `elt1.2`:  `assign an_event := log_event.itm.value` does. -/
def «sem:elt1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«elt1.2/W» e) (birth a) → («elt1.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `elt1.3`:  `assign pending := true` does. -/
def «sem:elt1.3» (e : Env) (a : Occurrence) : Prop :=
  ((«elt1.3/W» e) (birth a) → (M_received e) (effectiveEnd a))

/-- What a performance `a` of `elt1`:  `first start; then accept AadlEvent via log_event { @Assert{k=AssertKind::post; f` does. -/
def «sem:elt1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («elt1.1/R» e) a a1 ∧ Carry («elt1.1/Q» e) a1 a2 ∧ Carry («elt1.2/Q» e) a2 a3 ∧ CarryDone (M_received e) a3 a ∧
    «sem:elt1.1» e a1 ∧ «sem:elt1.2» e a2 ∧ «sem:elt1.3» e a3

/-- What a performance `a` of `append.1`:  `assign log := (log, an_event)` does. -/
def «sem:append.1» (e : Env) (a : Occurrence) : Prop :=
  ((«append.1/W» e) (birth a) → («append.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `append.2`:  `assign pending := false` does. -/
def «sem:append.2» (e : Env) (a : Occurrence) : Prop :=
  ((«append.2/W» e) (birth a) → («append.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `append.3`:  `assign event_count := event_count + 1` does. -/
def «sem:append.3» (e : Env) (a : Occurrence) : Prop :=
  ((«append.3/W» e) (birth a) → (M_powerOn e) (effectiveEnd a))

/-- What a performance `a` of `append`:  `first start; then assign log := (log, an_event) { @Assert{k=AssertKind::post; f=` does. -/
def «sem:append» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («append/P» e) a a1 ∧ Carry («append.1/Q» e) a1 a2 ∧ Carry («append.2/Q» e) a2 a3 ∧ CarryDone (M_powerOn e) a3 a ∧
    «sem:append.1» e a1 ∧ «sem:append.2» e a2 ∧ «sem:append.3» e a3

/-- What a performance `a` of `overwrite.1`:  `assign log := (tail(log), an_event)` does. -/
def «sem:overwrite.1» (e : Env) (a : Occurrence) : Prop :=
  ((«overwrite.1/W» e) (birth a) → («overwrite.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `overwrite.2`:  `assign pending := false` does. -/
def «sem:overwrite.2» (e : Env) (a : Occurrence) : Prop :=
  ((«overwrite.2/W» e) (birth a) → («overwrite.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `overwrite.3`:  `assign overwritten := overwritten + 1` does. -/
def «sem:overwrite.3» (e : Env) (a : Occurrence) : Prop :=
  ((«overwrite.3/W» e) (birth a) → (M_powerOn e) (effectiveEnd a))

/-- What a performance `a` of `overwrite`:  `first start; then assign log := (tail(log), an_event) { @Assert{k=AssertKind::po` does. -/
def «sem:overwrite» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («overwrite/P» e) a a1 ∧ Carry («overwrite.1/Q» e) a1 a2 ∧ Carry («overwrite.2/Q» e) a2 a3 ∧ CarryDone (M_powerOn e) a3 a ∧
    «sem:overwrite.1» e a1 ∧ «sem:overwrite.2» e a2 ∧ «sem:overwrite.3» e a3

/-- What a performance `a` of `elt2.1`:  `accept AadlEvent via get_event_log` does. -/
def «sem:elt2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«elt2.1/Q» e) (birth a) → («elt2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `elt2.2`:  `assign the_event_log.itm.value := new iPCA_Types::EventLog(log)` does. -/
def «sem:elt2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«elt2.2/W» e) (birth a) → («elt2.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `elt2.3`:  `send the_event_log.itm via the_event_log` does. -/
def «sem:elt2.3» (e : Env) (a : Occurrence) : Prop :=
  ((«elt2.2/Q» e) (birth a) → («elt2.2/Q» e) (effectiveEnd a)) ∧ Occurs e.the_event_log (effectiveEnd a)

/-- What a performance `a` of `elt2`:  `first start; then accept AadlEvent via get_event_log { @Assert{k=AssertKind::pos` does. -/
def «sem:elt2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («elt2.1/Q» e) a a1 ∧ Carry («elt2.1/Q» e) a1 a2 ∧ Carry («elt2.2/Q» e) a2 a3 ∧ CarryDone (M_powerOn e) a3 a ∧
    «sem:elt2.1» e a1 ∧ «sem:elt2.2» e a2 ∧ «sem:elt2.3» e a3

open EL_2.Event_Logger_Thread.i in
section
theorem «tri:elt1.1» (e : Env) (a : Occurrence) (h : «sem:elt1.1» e a) :
    Triple («elt1.1/R» e) a («elt1.1/Q» e) :=
  fun hp => («elt1.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) ⟨h.1 hp, h.2⟩)

theorem «tri:elt1.2» (e : Env) (a : Occurrence) (h : «sem:elt1.2» e a) :
    Triple («elt1.1/Q» e) a («elt1.2/Q» e) :=
  reduce_assignment h (fun t h => («elt1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:elt1.3» (e : Env) (a : Occurrence) (h : «sem:elt1.3» e a) :
    Triple («elt1.2/Q» e) a (M_received e) :=
  reduce_assignment h (fun t h => («elt1.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:elt1» (e : Env) (a : Occurrence) (h : «sem:elt1» e a) :
    Triple («elt1.1/R» e) a (M_received e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:elt1.1» e a1 hs1)) hc1 («tri:elt1.2» e a2 hs2)) hc2 («tri:elt1.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:append.1» (e : Env) (a : Occurrence) (h : «sem:append.1» e a) :
    Triple («append/P» e) a («append.1/Q» e) :=
  reduce_assignment h (fun t h => («append.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:append.2» (e : Env) (a : Occurrence) (h : «sem:append.2» e a) :
    Triple («append.1/Q» e) a («append.2/Q» e) :=
  reduce_assignment h (fun t h => («append.2.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:append.3» (e : Env) (a : Occurrence) (h : «sem:append.3» e a) :
    Triple («append.2/Q» e) a (M_powerOn e) :=
  reduce_assignment h (fun t h => («append.3.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:append» (e : Env) (a : Occurrence) (h : «sem:append» e a) :
    Triple («append/P» e) a (M_powerOn e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:append.1» e a1 hs1)) hc1 («tri:append.2» e a2 hs2)) hc2 («tri:append.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:overwrite.1» (e : Env) (a : Occurrence) (h : «sem:overwrite.1» e a) :
    Triple («overwrite/P» e) a («overwrite.1/Q» e) :=
  reduce_assignment h (fun t h => («overwrite.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overwrite.2» (e : Env) (a : Occurrence) (h : «sem:overwrite.2» e a) :
    Triple («overwrite.1/Q» e) a («overwrite.2/Q» e) :=
  reduce_assignment h (fun t h => («overwrite.2.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overwrite.3» (e : Env) (a : Occurrence) (h : «sem:overwrite.3» e a) :
    Triple («overwrite.2/Q» e) a (M_powerOn e) :=
  reduce_assignment h (fun t h => («overwrite.3.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overwrite» (e : Env) (a : Occurrence) (h : «sem:overwrite» e a) :
    Triple («overwrite/P» e) a (M_powerOn e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:overwrite.1» e a1 hs1)) hc1 («tri:overwrite.2» e a2 hs2)) hc2 («tri:overwrite.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:elt2.1» (e : Env) (a : Occurrence) (h : «sem:elt2.1» e a) :
    Triple («elt2.1/Q» e) a («elt2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:elt2.2» (e : Env) (a : Occurrence) (h : «sem:elt2.2» e a) :
    Triple («elt2.1/Q» e) a («elt2.2/Q» e) :=
  reduce_assignment h (fun t h => («elt2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:elt2.3» (e : Env) (a : Occurrence) (h : «sem:elt2.3» e a) :
    Triple («elt2.2/Q» e) a (M_powerOn e) :=
  (reduce_send_event_port (M := («elt2.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («elt2.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:elt2» (e : Env) (a : Occurrence) (h : «sem:elt2» e a) :
    Triple («elt2.1/Q» e) a (M_powerOn e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:elt2.1» e a1 hs1)) hc1 («tri:elt2.2» e a2 hs2)) hc2 («tri:elt2.3» e a3 hs3))
       hd (fun _ h => h)

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:elt2.3@elt2.3» (e : Env) (a : Occurrence) (h : «sem:elt2.3» e a) (hP : («elt2.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.the_event_log (effectiveEnd snd) ∧ («the_event_log/M» e) (birth snd) :=
  ⟨a, h.2, («elt2.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:elt2.3@elt2» (e : Env) (a : Occurrence) (h : «sem:elt2» e a) (hP : («elt2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.the_event_log (effectiveEnd snd) ∧ («the_event_log/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:elt2.1» e a1 hs1 p1)
     have p3 := hc2 («tri:elt2.2» e a2 hs2 p2)
     exact «out:elt2.3@elt2.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | powerOn | run | received

inductive Trans
  | elt0
  | elt1
  | append
  | overwrite
  | elt2

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .run => (M_powerOn e)
  | .received => (M_received e)

def source : Trans → State
  | .elt0 => .powerOn
  | .elt1 => .run
  | .append => .received
  | .overwrite => .received
  | .elt2 => .run

def target : Trans → State
  | .elt0 => .run
  | .elt1 => .received
  | .append => .run
  | .overwrite => .run
  | .elt2 => .run

def condition (e : Env) : Trans → Occurrence → Condition
  | .elt0, _ => (fun _ => True)
  | .elt1, o => (X_elt1 e o)
  | .append, _ => (X_append e)
  | .overwrite, _ => (X_overwrite e)
  | .elt2, o => (X_elt2 e o)

def complete : State → Prop
  | .powerOn => False
  | .run => True
  | .received => False

def execution : State → Prop
  | .powerOn => True
  | .run => False
  | .received => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .elt0, _, a => (M_powerOn e) (birth a) → (M_powerOn e) (effectiveEnd a)
  | .elt1, _, a => ∃ eff : Occurrence, CarryTest («elt1.1/R» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:elt1» e eff
  | .append, _, a => ∃ eff : Occurrence, CarryTest («append/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:append» e eff
  | .overwrite, _, a => ∃ eff : Occurrence, CarryTest («overwrite/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:overwrite» e eff
  | .elt2, _, a => ∃ eff : Occurrence, CarryTest («elt2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:elt2» e eff

/-- Event_Logger_Thread.i's state machine as `PO.Machine` sees it. -/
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

open EL_2.Event_Logger_Thread.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- elt0:  powerOn -> run
    exact triple_no_effect hp (fun t h => (elt0 _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.1))
  · -- elt1:  run -> received
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.elt1 o t → («elt1.1/R» e) t := fun t h => («elt1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:elt1» e eff hs (hc (hpre _ hP))
  · -- append:  received -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.append o t → («append/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:append» e eff hs (hc (hpre _ hP))
  · -- overwrite:  received -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.overwrite o t → («overwrite/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:overwrite» e eff hs (hc (hpre _ hP))
  · -- elt2:  run -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.elt2 o t → («elt2.1/Q» e) t := fun t h => («elt2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:elt2» e eff hs (hc (hpre _ hP))

open EL_2.Event_Logger_Thread.i in
/-- Event_Logger_Thread.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · exact (run_invariant _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.elt0, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («received/serban» e) t := (received_serban _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.append, rfl, fun _ => h⟩
      · exact ⟨.overwrite, rfl, fun _ => h⟩

/-- **Event_Logger_Thread.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem EL_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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
-/

open EL_2.Event_Logger_Thread.i in
/-- Whenever `elt2` is taken, its send `elt2.3` via `the_event_log` is performed, with `the_event_log`'s guaranty true when it starts. -/
theorem «sends:elt2.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.elt2) :
    ∃ snd : Occurrence, Occurs e.the_event_log (effectiveEnd snd) ∧ («the_event_log/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (EL_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.elt2 (r.stateOcc i) t → («elt2.1/Q» e) t := fun t h => («elt2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:elt2.3@elt2» e eff hs (hc (hpre _ hP))

end EL
