/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarSourceBits
public import Tile.Section4.Round3.R5StarStaticContracts

@[expose] public section


/-! Closed raw CBP source semantics for C2/C13(a).

The B controllers are `design-round3/B/b2.py:40--146`; the parser is
`design-round5/strip_grammar.py:16--43`; prefix completion, effects and
receipts are `design-round5/cbp/cbp_driver.py:81--86,140--219`.
Bad symbol successors are omitted exactly as in `symbol_graph`: empty
source choices become BADBIT at the raw-bit layer. No state vector,
compiler run, caller-supplied validator or source machine is used.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarRawCbp

open R5StarSourceBits
open Tile.Section4.U4
open R5StarStaticContracts.InstalledCbp (Header)
open R5StarOutgoingSource (cbpData)

inductive FinalKey where
  | align | pace | out | bterm | halt | dormantAlign | dormantPace

/-- Physical FUP is the source OUT terminal receipt. -/
def FinalKey.text : FinalKey → String
  | .align => "ALIGN"
  | .pace => "PACE"
  | .out => "FUP"
  | .bterm => "bterm"
  | .halt => "halt"
  | .dormantAlign => "dormant-A"
  | .dormantPace => "dormant-P"

/-- Stage-tagged source B controls, before the strip parser is added.
The fields are the Python tuples, including OUT's actual digit prefix. -/
inductive BState : Header → Type
  | select (firstRecord live taken firstFlag : Bool) : BState .select
  | align (walker effect : Nat) (live : Bool) : BState .align
  | pace (dagger : Bool) (walker : Nat) : BState .pace
  | out (digits : List Bool) (selected : Bool) (segment : Nat)
      (target good : Bool) : BState .out

def initialB : (stage : Header) → BState stage
  | .select => .select false false false false
  | .align => .align 0 0 false
  | .pace => .pace false 0
  | .out => .out [] false 0 false false

inductive BNext (stage : Header) where
  | state (control : BState stage)
  | terminal (key : FinalKey)

/-- Exact bounded OUT tuple operation. Rejected cases have no nonbad
successor. Adding four implements Python's signed modulo-four turn. -/
def outChoices (side : Fin 4) (ds : List Bool) (selected : Bool)
    (segmentIndex : Nat) (target good : Bool) (x : Bit6) :
    List (Bit6 × BNext .out) :=
  match bKind x with
  | .digit =>
      if ds.length ≥ 2 then []
      else [(x,.state (.out (ds ++ [x 4]) selected segmentIndex false good))]
  | kind =>
      if ds.length ≠ 2 then []
      else
        let absolute :=
          (2 * (ds.getD 0 false).toNat + (ds.getD 1 false).toNat + 4 - side.val) % 4
        match kind with
        | .record => [(record false false,.state (.out ds (x 5) 0 false good))]
        | .segment =>
            let marked := selected && decide (segmentIndex = absolute)
            [(segment marked,.state (.out ds selected
              (if selected then min (segmentIndex + 1) 4 else 0) marked good))]
        | .flag => [(make true (x 1) (x 2) false false false,
            .state (.out ds selected segmentIndex target (good || (target && x 1))))]
        | .terminal => [(x,.terminal (if good then .bterm else .halt))]
        | _ => []

/-- Literal B-machine options on all six-bit patterns. Rejected options
are omitted; nondeterministic SELECT retains both actual output options. -/
def bChoices (side : Fin 4) {stage : Header} :
    BState stage → Bit6 → List (Bit6 × BNext stage)
  | .select firstRecord live taken firstFlag, x =>
      match bKind x with
      | .digit => [(x,.state (.select firstRecord live taken firstFlag))]
      | .record =>
          if x 4 || x 5 then []
          else [(if firstRecord then x else record true false,
            .state (.select true false taken false))]
      | .segment => [(x,.state (.select firstRecord (x 4) taken (x 4)))]
      | .flag =>
          if x 3 || x 4 || (x 2 && !x 1) then []
          else if !live then [(x,.state (.select firstRecord live taken firstFlag))]
          else if taken || !x 1 then
            [(make true (x 1) (x 2) firstFlag false false,
              .state (.select firstRecord live taken false))]
          else if x 2 then
            [(make true true true firstFlag true false,
              .state (.select firstRecord live true false))]
          else
            [(make true true false firstFlag true false,
              .state (.select firstRecord live true false)),
             (make true true false firstFlag false false,
              .state (.select firstRecord live false false))]
      | .terminal => [(x,.terminal (if taken then .align else .halt))]
      | _ => []
  | .align walker effect live, x =>
      match bKind x with
      | .digit => [(x,.state (.align walker effect live))]
      | .record =>
          if x 5 then []
          else if x 4 then
            if walker ≠ 0 then []
            else [(record false false,.state (.align 1 effect false))]
          else if walker = 1 then [(record true false,.state (.align 2 effect false))]
          else [(x,.state (.align walker effect false))]
      | .segment => [(x,.state (.align walker effect (x 4)))]
      | .flag =>
          if !live then [(x,.state (.align walker effect live))]
          else if x 3 then
            if effect ≠ 0 then []
            else [(make true (x 1) (x 2) false (x 4) false,
              .state (.align walker (if x 4 then 2 else 1) live))]
          else if effect = 1 then
            [(make true (x 1) (x 2) true (x 4) false,.state (.align walker 3 live))]
          else [(x,.state (.align walker effect live))]
      | .terminal => [(x,.terminal
          (if walker = 2 ∧ effect = 2 then .pace
           else if walker = 2 ∧ effect = 3 then .align else .dormantAlign))]
      | _ => []
  | .pace dagger walker, x =>
      match bKind x with
      | .digit | .segment | .flag => [(x,.state (.pace dagger walker))]
      | .record =>
          if x 4 then
            if walker ≠ 0 then []
            else [(record false (if dagger then x 5 else true),.state (.pace true 1))]
          else if walker = 1 then [(record true (x 5),.state (.pace (dagger || x 5) 2))]
          else [(x,.state (.pace (dagger || x 5) walker))]
      | .terminal => [(x,.terminal
          (if walker = 1 then .out else if walker = 2 then .pace else .dormantPace))]
      | _ => []
  | .out ds selected segmentIndex target good, x =>
      outChoices side ds selected segmentIndex target good x

/-- The six live strip-parser phases. END is a separate result, and BAD
has no source-graph successor. Counter parity counts individual BITs. -/
inductive Phase (stage : Header) where
  | digits (control : BState stage) (count : Nat)
  | counterSep (control : BState stage)
  | counter (control : BState stage) (field : Nat) (parity seen : Bool)
  | body (control : BState stage)
  | tail (key : FinalKey) (seen : Bool)
  | final (key : FinalKey)

def initial (stage : Header) : Phase stage := .digits (initialB stage) 0

inductive Next (stage : Header) where
  | live (phase : Phase stage)
  | terminal (key : FinalKey)

/-- `strip_grammar.step` with BAD successors removed as in symbol_graph.
In particular BODY's separator runs the B controller on E before TAIL. -/
def sourceChoices (side : Fin 4) {stage : Header} :
    Phase stage → Bit6 → List (Bit6 × Next stage)
  | .digits control count, x =>
      if travelKind x ≠ .digit then []
      else (bChoices side control x).filterMap fun (y,next) =>
        match next with
        | .state control' => some (y,.live
            (if count + 1 < 2 then .digits control' (count + 1) else .counterSep control'))
        | .terminal _ => none
  | .counterSep control, x =>
      if x = separator false then [(x,.live (.counter control 1 false false))] else []
  | .counter control field parity seen, x =>
      if travelKind x = .bit then [(x,.live (.counter control field (!parity) true))]
      else if x ≠ separator false ∨ parity = true ∨ seen = false then []
      else [(x,.live (if field < 15 then .counter control (field + 1) false false
        else .body control))]
  | .body control, x =>
      if travelKind x = .terminal then []
      else if x = separator false then
        (bChoices side control endSymbol).filterMap fun (_,next) =>
          match next with
          | .terminal key => some (x,.live (.tail key false))
          | .state _ => none
      else (bChoices side control x).filterMap fun (y,next) =>
        match next with
        | .state control' => some (y,.live (.body control'))
        | .terminal _ => none
  | .tail key seen, x =>
      if travelKind x = .bit then [(x,.live (.tail key true))]
      else if seen = true ∧ x = separator false then [(x,.live (.final key))] else []
  | .final key, x => if x = endSymbol then [(x,.terminal key)] else []

inductive Effect where
  | plain | take

/-- Exactly cbp_driver.take_effect: only SELECT BODY, leading 11 flag,
read bit4 zero and written bit4 one. -/
def sourceEffect {stage : Header} (phase : Phase stage) (input output : Bit6) : Effect :=
  match stage,phase with
  | .select,.body _ =>
      if input 0 && input 1 && !input 4 && output 4 then .take else .plain
  | _,_ => .plain

def sourceOptions (side : Fin 4) {stage : Header} (phase : Phase stage) (input : Bit6) :
    List (Bit6 × Next stage × Effect) :=
  (sourceChoices side phase input).map fun (output,next) =>
    (output,next,sourceEffect phase input output)

/-- A raw Q prefix always has matching input/output lengths, below six. -/
structure Prefix where
  input : List Bool
  output : List Bool
  same : input.length = output.length
  short : input.length < 6

def Prefix.empty : Prefix := ⟨[],[],rfl,by decide⟩

def Prefix.extend (seenPrefix : Prefix) (read written : Bool)
    (proper : seenPrefix.input.length < 5) : Prefix :=
  ⟨seenPrefix.input ++ [read],seenPrefix.output ++ [written],by
    simp only [List.length_append,List.length_singleton]
    exact congrArg (fun n => n + 1) seenPrefix.same,by
    simp only [List.length_append,List.length_singleton]
    omega⟩

inductive RawState where
  | header (stage : Header)
  | q (stage : Header) (phase : Phase stage) (seenPrefix : Prefix)
  | terminal (stage : Header) (key : FinalKey)
  | bad

def boundary {stage : Header} : Next stage → RawState
  | .live phase => .q stage phase Prefix.empty
  | .terminal key => .terminal stage key

def outputBit (symbol : Bit6) (index : Nat) : Bool := (bits symbol).getD index false

/-- Concrete finite-alphabet completion, including the already written
output prefix. No choices are obtained from the installed table. -/
def Candidate (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (read : Bool) (input output : Bit6)
    (next : Next stage) (effect : Effect) : Prop :=
  (bits input).take (seenPrefix.input.length + 1) = seenPrefix.input ++ [read] ∧
  (output,next,effect) ∈ sourceOptions side phase input ∧
  (bits output).take seenPrefix.input.length = seenPrefix.output

def HasCandidate (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (read : Bool) : Prop :=
  ∃ input output next effect, Candidate side phase seenPrefix read input output next effect

/-- The literal raw bit rules. At partial bit4 every candidate contributes
its effect; the separate effect-uniqueness contract asserts agreement.
At bit5 the actual completed source successor is retained. -/
inductive RawEdge (side : Fin 4) : RawState → Bool → Bool → RawState → Effect → Prop
  | headerFalse (stage : Header) : RawEdge side (.header stage) false false .bad .plain
  | headerTrue (stage : Header) :
      RawEdge side (.header stage) true true (.q stage (initial stage) Prefix.empty) .plain
  | terminal (stage : Header) (key : FinalKey) (read : Bool) :
      RawEdge side (.terminal stage key) read read (.terminal stage key) .plain
  | bad (read : Bool) : RawEdge side .bad read read .bad .plain
  | missing {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (missing : ¬ HasCandidate side phase seenPrefix read) :
      RawEdge side (.q stage phase seenPrefix) read read .bad .plain
  | prefixStep {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (input output : Bit6) (next : Next stage) (effect : Effect)
      (proper : seenPrefix.input.length < 5)
      (candidate : Candidate side phase seenPrefix read input output next effect) :
      RawEdge side (.q stage phase seenPrefix) read (outputBit output seenPrefix.input.length)
        (.q stage phase (seenPrefix.extend read (outputBit output seenPrefix.input.length) proper))
        (if seenPrefix.input.length = 4 then effect else .plain)
  | complete {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (input output : Bit6) (next : Next stage) (effect : Effect)
      (last : seenPrefix.input.length = 5)
      (candidate : Candidate side phase seenPrefix read input output next effect) :
      RawEdge side (.q stage phase seenPrefix) read (outputBit output 5) (boundary next) .plain

inductive RawReach (side : Fin 4) : RawState → Prop
  | header (stage : Header) : RawReach side (.header stage)
  | next {state target : RawState} {read written : Bool} {effect : Effect}
      (prior : RawReach side state) (edge : RawEdge side state read written target effect) :
      RawReach side target

abbrev Reachable (side : Fin 4) := {state : RawState // RawReach side state}

inductive RawPath (side : Fin 4) :
    RawState → List Bool → List Bool → List Effect → RawState → Prop
  | nil (state : RawState) : RawPath side state [] [] [] state
  | cons {state next finish : RawState} {read written : Bool} {effect : Effect}
      {input output : List Bool} {effects : List Effect}
      (edge : RawEdge side state read written next effect)
      (tail : RawPath side next input output effects finish) :
      RawPath side state (read :: input) (written :: output) (effect :: effects) finish

def symbolEffects (effect : Effect) : List Effect :=
  [.plain,.plain,.plain,.plain,effect,.plain]

/-- The source's conditional progressivity assertion. Two input-symbol
completion sets are compared only when both are nonempty. -/
def Progressive (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage) (seenPrefix : Prefix) (read : Bool),
    RawReach side (.q stage phase seenPrefix) → seenPrefix.input.length < 5 →
    ∀ input input' : Bit6,
      (∃ output next effect, Candidate side phase seenPrefix read input output next effect) →
      (∃ output next effect, Candidate side phase seenPrefix read input' output next effect) →
      ∀ written : Bool,
        (∃ output next effect, Candidate side phase seenPrefix read input output next effect ∧
          outputBit output seenPrefix.input.length = written) ↔
        (∃ output next effect, Candidate side phase seenPrefix read input' output next effect ∧
          outputBit output seenPrefix.input.length = written)

def PrefixEffectsAgree (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage) (seenPrefix : Prefix) (read : Bool),
    RawReach side (.q stage phase seenPrefix) → seenPrefix.input.length = 4 →
    ∀ (input output input' output' : Bit6) (next next' : Next stage) (effect effect' : Effect),
      Candidate side phase seenPrefix read input output next effect →
      Candidate side phase seenPrefix read input' output' next' effect' →
      outputBit output 4 = outputBit output' 4 → effect = effect'

/-- Exact two-way six-bit correspondence, including outputs, actual
successors and the unique possible TAKE position. BADBIT paths are excluded. -/
def SixBitCorrect (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage),
    RawReach side (.q stage phase Prefix.empty) →
    ∀ (input : Bit6) (output : List Bool) (effects : List Effect) (finish : RawState),
      (RawPath side (.q stage phase Prefix.empty) (bits input) output effects finish ∧
        finish ≠ .bad) ↔
      ∃ (written : Bit6) (next : Next stage) (effect : Effect),
        (written,next,effect) ∈ sourceOptions side phase input ∧
        output = bits written ∧ finish = boundary next ∧ effects = symbolEffects effect

/-- C13(a), separately exposed from the quotient correspondence. -/
def SourcePrefixCorrect : Prop :=
  ∀ side : Fin 4, Progressive side ∧ PrefixEffectsAgree side ∧ SixBitCorrect side

def headerRef (side : Fin 4) (stage : Header) : Reachable side :=
  ⟨.header stage,.header stage⟩

def NoHeaderTargets (side : Fin 4) : Prop :=
  ∀ (state target : RawState) (read written : Bool) (effect : Effect),
    RawEdge side state read written target effect → ∀ stage : Header, target ≠ .header stage

def installedEffect (state : Nat) (read written : Bool) (target : Nat) : Effect :=
  if SelectPrefixEffect.namedTakeB state read written target then .take else .plain

/-- Every reachable raw preimage has the complete installed row, in both
directions, with the independently fixed semantic TAKE annotation. -/
def RowsAgree (side : Fin 4) (quotient : Reachable side → Fin 2904) : Prop :=
  ∀ (odd : Bool) (state : Reachable side) (read written : Bool)
      (target : Nat) (effect : Effect),
    (∃ next : Reachable side,
      RawEdge side state.val read written next.val effect ∧ (quotient next).val = target) ↔
    (written,target) ∈ (cbpData side odd).opts (quotient state).val read ∧
      effect = installedEffect (quotient state).val read written target

/-- Exact installed key-name ABI: terminal source OUT becomes FUP;
nonfinal rows carry their actual minimized name's dormant key. -/
def KeysAgree (side : Fin 4) (quotient : Reachable side → Fin 2904) : Prop :=
  ∀ (odd : Bool) (state : Reachable side),
    let key := FamilySelectSpelling.keyNames[
      (cbpData side odd).keyOf (quotient state).val]?
    match state.val with
    | .terminal _ receipt => key = some receipt.text
    | .bad => key = some "dormant-bad"
    | _ => ∃ name, FamilySelectSpelling.stationStateNames[(quotient state).val]? = some name ∧
        key = some ("dormant-" ++ name.text)

/-- C2's fixed installed quotient consequence. This does not claim to
reimplement lexical minimizer ordering. SourcePrefixCorrect is a separate
paper clause, not duplicated as a conjunct or assumed machine predicate. -/
def QuotientCorrespondence : Prop :=
  ∀ side : Fin 4, ∃ quotient : Reachable side → Fin 2904,
    (∀ index : Fin 2904, ∃ state, quotient state = index) ∧
    (∀ stage : Header, (quotient (headerRef side stage)).val = stage.index) ∧
    (∀ (stage : Header) (state : Reachable side),
      quotient state = quotient (headerRef side stage) → state.val = .header stage) ∧
    NoHeaderTargets side ∧ RowsAgree side quotient ∧ KeysAgree side quotient

end Tile.Section4.Round3.R5StarRawCbp

#check Tile.Section4.Round3.R5StarRawCbp.FinalKey
#print axioms Tile.Section4.Round3.R5StarRawCbp.FinalKey

#check Tile.Section4.Round3.R5StarRawCbp.FinalKey.text
#print axioms Tile.Section4.Round3.R5StarRawCbp.FinalKey.text

#check Tile.Section4.Round3.R5StarRawCbp.BState
#print axioms Tile.Section4.Round3.R5StarRawCbp.BState

#check Tile.Section4.Round3.R5StarRawCbp.initialB
#print axioms Tile.Section4.Round3.R5StarRawCbp.initialB

#check Tile.Section4.Round3.R5StarRawCbp.BNext
#print axioms Tile.Section4.Round3.R5StarRawCbp.BNext

#check Tile.Section4.Round3.R5StarRawCbp.outChoices
#print axioms Tile.Section4.Round3.R5StarRawCbp.outChoices

#check Tile.Section4.Round3.R5StarRawCbp.bChoices
#print axioms Tile.Section4.Round3.R5StarRawCbp.bChoices

#check Tile.Section4.Round3.R5StarRawCbp.Phase
#print axioms Tile.Section4.Round3.R5StarRawCbp.Phase

#check Tile.Section4.Round3.R5StarRawCbp.initial
#print axioms Tile.Section4.Round3.R5StarRawCbp.initial

#check Tile.Section4.Round3.R5StarRawCbp.Next
#print axioms Tile.Section4.Round3.R5StarRawCbp.Next

#check Tile.Section4.Round3.R5StarRawCbp.sourceChoices
#print axioms Tile.Section4.Round3.R5StarRawCbp.sourceChoices

#check Tile.Section4.Round3.R5StarRawCbp.Effect
#print axioms Tile.Section4.Round3.R5StarRawCbp.Effect

#check Tile.Section4.Round3.R5StarRawCbp.sourceEffect
#print axioms Tile.Section4.Round3.R5StarRawCbp.sourceEffect

#check Tile.Section4.Round3.R5StarRawCbp.sourceOptions
#print axioms Tile.Section4.Round3.R5StarRawCbp.sourceOptions

#check Tile.Section4.Round3.R5StarRawCbp.Prefix
#print axioms Tile.Section4.Round3.R5StarRawCbp.Prefix

#check Tile.Section4.Round3.R5StarRawCbp.Prefix.empty
#print axioms Tile.Section4.Round3.R5StarRawCbp.Prefix.empty

#check Tile.Section4.Round3.R5StarRawCbp.Prefix.extend
#print axioms Tile.Section4.Round3.R5StarRawCbp.Prefix.extend

#check Tile.Section4.Round3.R5StarRawCbp.RawState
#print axioms Tile.Section4.Round3.R5StarRawCbp.RawState

#check Tile.Section4.Round3.R5StarRawCbp.boundary
#print axioms Tile.Section4.Round3.R5StarRawCbp.boundary

#check Tile.Section4.Round3.R5StarRawCbp.outputBit
#print axioms Tile.Section4.Round3.R5StarRawCbp.outputBit

#check Tile.Section4.Round3.R5StarRawCbp.Candidate
#print axioms Tile.Section4.Round3.R5StarRawCbp.Candidate

#check Tile.Section4.Round3.R5StarRawCbp.HasCandidate
#print axioms Tile.Section4.Round3.R5StarRawCbp.HasCandidate

#check Tile.Section4.Round3.R5StarRawCbp.RawEdge
#print axioms Tile.Section4.Round3.R5StarRawCbp.RawEdge

#check Tile.Section4.Round3.R5StarRawCbp.RawReach
#print axioms Tile.Section4.Round3.R5StarRawCbp.RawReach

#check Tile.Section4.Round3.R5StarRawCbp.Reachable
#print axioms Tile.Section4.Round3.R5StarRawCbp.Reachable

#check Tile.Section4.Round3.R5StarRawCbp.RawPath
#print axioms Tile.Section4.Round3.R5StarRawCbp.RawPath

#check Tile.Section4.Round3.R5StarRawCbp.symbolEffects
#print axioms Tile.Section4.Round3.R5StarRawCbp.symbolEffects

#check Tile.Section4.Round3.R5StarRawCbp.Progressive
#print axioms Tile.Section4.Round3.R5StarRawCbp.Progressive

#check Tile.Section4.Round3.R5StarRawCbp.PrefixEffectsAgree
#print axioms Tile.Section4.Round3.R5StarRawCbp.PrefixEffectsAgree

#check Tile.Section4.Round3.R5StarRawCbp.SixBitCorrect
#print axioms Tile.Section4.Round3.R5StarRawCbp.SixBitCorrect

#check Tile.Section4.Round3.R5StarRawCbp.SourcePrefixCorrect
#print axioms Tile.Section4.Round3.R5StarRawCbp.SourcePrefixCorrect

#check Tile.Section4.Round3.R5StarRawCbp.headerRef
#print axioms Tile.Section4.Round3.R5StarRawCbp.headerRef

#check Tile.Section4.Round3.R5StarRawCbp.NoHeaderTargets
#print axioms Tile.Section4.Round3.R5StarRawCbp.NoHeaderTargets

#check Tile.Section4.Round3.R5StarRawCbp.installedEffect
#print axioms Tile.Section4.Round3.R5StarRawCbp.installedEffect

#check Tile.Section4.Round3.R5StarRawCbp.RowsAgree
#print axioms Tile.Section4.Round3.R5StarRawCbp.RowsAgree

#check Tile.Section4.Round3.R5StarRawCbp.KeysAgree
#print axioms Tile.Section4.Round3.R5StarRawCbp.KeysAgree

#check Tile.Section4.Round3.R5StarRawCbp.QuotientCorrespondence
#print axioms Tile.Section4.Round3.R5StarRawCbp.QuotientCorrespondence
