/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDecoderWitness
import Tile.Section4.Round3.Q6StructuralWorkingReset
import Tile.Section4.Round3.Q6StructuralReturn
import Tile.Section4.Round3.Q6StructuralStateTransitionBridge
import Tile.Section4.Round3.Q6serWord
import Tile.Section4.Round3.PassDriverQ6ser
import Tile.Section4.Round3.Q6StructuralEvenStation
import Tile.Section4.Round3.Q6StructuralOddFamily
import Tile.Section4.Round3.R5TakePrimeRecognition
import Tile.Section4.Round3.P5TDrivers
import Tile.Section4.Round3.R5RetResidue
import Tile.Section4.Round3.R5NativeBoardS
import Tile.Section4.Round3.MigratedCore

/-! Closed native source roles, actual registrations and rank transport.
The two FUP/FAN diagnostics preserve the earlier full-tile seam distinction. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSource
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory
open R5StarDecoderWitness
universe u
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData


/-- SELECT has the actual H.sel initial index 3. Unlike an OUT column,
its rooted input is the receiver's selected payload. The source path keeps
every previous output bit, while the current row is only a physical alias
until an actual `Mode.choice` occurrence has bound it. CP6 I1--I2. -/
abbrev SelectColumn (side : Fin 4) (odd : Bool) (word : List Bool)
    (column : Fin word.length) :=
  R5StarOutgoingSource.CbpColumn side odd 3 word column

/-- A source-indexed SELECT station atom. No future choice is imposed by
the row field: the pending successor below may refine that physical alias
while preserving the complete prefix that has already occurred. -/
structure SelectStationRole where
  word : R5StarOutgoingSource.WordVersion
  side : Fin 4
  odd : Bool
  column : Fin word.bits.length
  trace : SelectColumn side odd word.bits column
  slot : Fin ((R5StarOutgoingSource.cbpData side odd).slots trace.row.b trace.row.bp).length
  frame : R5StarOutgoingSource.NativeFrame
  frame_eq : frame.turn = CBPElbow.cbpFrameIndex side

namespace SelectStationRole

/-- The scalar role is evaluated by the same actual CBP source constructor
as the installed family, including the post-elbow odd path. -/
def station (r : SelectStationRole) : R5StarOutgoingSource.CbpStationRole :=
  ⟨r.side,r.odd,r.trace.row,r.trace.row_mem,r.slot⟩

def localPosition (r : SelectStationRole) : Position 3 :=
  Position.translate
    (R5StarOutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
    r.station.localPosition

def position (r : SelectStationRole) : Position 3 := r.frame.place r.localPosition

def tile (r : SelectStationRole) : TileType 3 (GluePort String) := r.station.fullTile

def predecessorPosition (r : SelectStationRole) : Position 3 :=
  r.frame.place (Position.translate
    (R5StarOutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
    r.station.predecessorPosition)

def inputFace (r : SelectStationRole) : Direction 3 :=
  r.frame.direction r.station.inputFace

/-- The cut is computed from the actual read/write shape. In particular
the read-one choice index is not replaced by the read-zero index 8. -/
def choiceReached (r : SelectStationRole) : Bool :=
  (((R5StarOutgoingSource.cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).take
    (r.slot.val+1)).any (fun slot => decide (slot.2.2 = PassDriverSelect.Mode.choice))

/-- The whole physical prefix includes coordinates and complete six-face
functions. This is the immutable object used when a pending alias refines. -/
def sourcePrefix (r : SelectStationRole) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  let D := R5StarOutgoingSource.cbpData r.side r.odd
  ((D.slots r.trace.row.b r.trace.row.bp).take (r.slot.val+1)).map fun slot =>
    (r.frame.place (Position.translate
      (R5StarOutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      slot.1),
      FrozenFrames.tile (CBPElbow.cbpFrameIndex r.side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell r.side (r.odd,l))
          (D.tile slot.2.1 r.trace.row)))

/-- A post-choice record names the actual choice atom in this same source
column. Prefix readers carry no prospective choice reference. -/
def ChoiceBinding {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (r : SelectStationRole) (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (choice : Option R5StarOutgoingSource.EntryRef) : Prop :=
  match choice with
  | none => r.choiceReached = false
  | some ref =>
    ∃ (i : Fin ((R5StarOutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length),
      i.val ≤ r.slot.val ∧
      let role : R5StarOutgoingSource.CbpStationRole :=
        ⟨r.side,r.odd,r.trace.row,r.trace.row_mem,i⟩
      (((R5StarOutgoingSource.cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).get i).2.2 =
          PassDriverSelect.Mode.choice ∧
      history.Binds ref
        (r.frame.place (Position.translate
          (R5StarOutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
          role.localPosition)) role.fullTile ∧
      (history.Earlier ref child ∨ ref = .birth (history.rank child))

/-- Refinement before choice preserves the same past output/control and
every already registered physical atom, rather than a future written bit. -/
def PendingRefinement (before after : SelectStationRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.column.val = after.column.val ∧
  before.trace.state = after.trace.state ∧
  before.trace.writtenPrefix = after.trace.writtenPrefix ∧
  before.choiceReached = false ∧ before.sourcePrefix = after.sourcePrefix.take (before.slot.val+1)

end SelectStationRole

/-- Raw registration binds this SELECT source atom to its actual placement
and actual choice atom. It contains neither an earlier represented parent
nor decoder-root ownership; those are chronological theorem conclusions. -/
structure SelectRegistration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) where
  role : SelectStationRole
  position_eq : role.position = (history.placement child).position
  tile_eq : role.tile = (history.placement child).tile
  choice : Option R5StarOutgoingSource.EntryRef
  choice_bound : role.ChoiceBinding history child choice

/-- SELECT's final extra and keyed return retain the actual final column
and row. The shared evaluator handles every source key, not only one
successful dispatch case. Their SA reference is already bound. -/
structure SelectReturnRole where
  word : R5StarOutgoingSource.WordVersion
  side : Fin 4
  odd : Bool
  frame : R5StarOutgoingSource.NativeFrame
  frame_eq : frame.turn = CBPElbow.cbpFrameIndex side
  exit : R5StarOutgoingSource.Dispatch.CbpExit word side odd 3
  extra : Bool
  index : Fin (if extra then exit.extraMoves else exit.returnMoves).length

namespace SelectReturnRole

def moves (r : SelectReturnRole) : List R5StarOutgoingSource.StringMove :=
  if r.extra then r.exit.extraMoves else r.exit.returnMoves

def localMove (r : SelectReturnRole) : R5StarOutgoingSource.StringMove := r.moves.get r.index

def position (r : SelectReturnRole) : Position 3 := r.frame.place r.localMove.1

def tile (r : SelectReturnRole) : TileType 3 (GluePort String) := r.localMove.2

/-- Extra is supplied by the preceding final station fork. The structural
body omits that extra, so its first predecessor is the extra at (31,2,0). -/
def predecessorLocal (r : SelectReturnRole) : Position 3 :=
  if h : r.index.val = 0 then
    Position.translate (R5StarOutgoingSource.columnOrigin r.word.bits.length
      (r.word.bits.length-1)) (if r.extra then Tile.Checker.TreeStock.pos 31 1 0
        else Tile.Checker.TreeStock.pos 31 2 0)
  else (r.moves.get ⟨r.index.val-1,by
    have bound : r.index.val < r.moves.length := by
      simpa only [moves] using r.index.isLt
    omega⟩).1

def predecessorPosition (r : SelectReturnRole) : Position 3 := r.frame.place r.predecessorLocal

def inputFace (r : SelectReturnRole) : Direction 3 :=
  r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)

end SelectReturnRole

/-- There is no unbound keyed suffix: its actual final-station SA is
retained even where labels have forgotten the row. This is still conditional
registration data, not a producer of authenticated input words. -/
structure SelectReturnRegistration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) where
  role : SelectReturnRole
  position_eq : role.position = (history.placement child).position
  tile_eq : role.tile = (history.placement child).tile
  choice : R5StarOutgoingSource.EntryRef
  choice_bound : role.exit.choiceBinding role.frame choice (simulator code hcode hseed).seed
    history.lookup
  choice_earlier : history.Earlier choice child

/-- Closed local SELECT source edges. A pending row may refine only while
the whole old physical prefix remains fixed. A new column starts from the
actual preceding transition, with its observed written prefix retained. -/
inductive SelectStationEdge : SelectStationRole → SelectStationRole → Prop
  | serial (before after : SelectStationRole)
      (word : before.word = after.word) (side : before.side = after.side)
      (odd : before.odd = after.odd) (frame : before.frame = after.frame)
      (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
      (control : before.trace.state = after.trace.state)
      (written : before.trace.writtenPrefix = after.trace.writtenPrefix)
      (next : after.slot.val = before.slot.val+1) : SelectStationEdge before after
  | pending (before after : SelectStationRole)
      (refinement : before.PendingRefinement after)
      (next : after.slot.val = before.slot.val+1) : SelectStationEdge before after
  | nextColumn (before after : SelectStationRole)
      (word : before.word = after.word) (side : before.side = after.side)
      (odd : before.odd = after.odd) (frame : before.frame = after.frame)
      (last : before.slot.val+1 = ((R5StarOutgoingSource.cbpData before.side before.odd).slots
        before.trace.row.b before.trace.row.bp).length)
      (first : after.slot.val = 0) (column : after.column.val = before.column.val+1)
      (control : after.trace.state = before.trace.row.t)
      (written : after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :
      SelectStationEdge before after

/-- Final fork to the actual extra is a separate source edge; no inverse
of a public reset label is used to choose its row or key. -/
def SelectStationToReturn (before : SelectStationRole) (after : SelectReturnRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.column.val = after.exit.column.val ∧
  before.trace.row = after.exit.trace.row ∧
  before.trace.state = after.exit.trace.state ∧
  before.trace.writtenPrefix = after.exit.trace.writtenPrefix ∧
  before.slot.val+1 = ((R5StarOutgoingSource.cbpData before.side before.odd).slots
    before.trace.row.b before.trace.row.bp).length ∧ after.extra = true ∧ after.index.val = 0

/-- Return steps retain the exact final source row/key and full frame.
The extra-to-body edge is distinguished from an interior serial edge. -/
def SelectReturnEdge (before after : SelectReturnRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.exit.column.val = after.exit.column.val ∧
  before.exit.trace.row = after.exit.trace.row ∧ before.exit.key = after.exit.key ∧
  before.exit.trace.state = after.exit.trace.state ∧
  before.exit.trace.writtenPrefix = after.exit.trace.writtenPrefix ∧
  ((before.extra = after.extra ∧ after.index.val = before.index.val+1) ∨
    (before.extra = true ∧ after.extra = false ∧
      before.index.val+1 = before.moves.length ∧ after.index.val = 0))

/-- An already bound choice never changes on an internal source edge.
The only new reference is the currently observed choice birth itself;
entering the next column instead resets the pending choice to `none`. -/
def SelectChoiceStep (oldChoice newChoice : Option R5StarOutgoingSource.EntryRef)
    (newBirth : R5StarOutgoingSource.EntryRef) (nextColumn : Bool) : Prop :=
  if nextColumn then newChoice = none
  else match oldChoice with
    | none => newChoice = none ∨ newChoice = some newBirth
    | some ref => newChoice = some ref

/-- The actual singleton input fixes all initial branch data. No separate
word, productive-side mask, seed origin or chosen target tile is supplied. -/
abbrev nativeSeedInput (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :=
  R5CodeBuilderSeedInput.ofSingleton code hseed

/-- Initial branch k is already part of the literal native seed. Its
residue gate is not an invented noninitial TDN production. -/
def seedQ6GatePosition (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : Position 3 :=
  MacroSeedR5Decode.placeR5 code.tiles.length (nativeSeedInput code hseed).origin
    (MacroSeedR5Census.rho branch
      (SeedColumns.gateCell (MacroSeedR5Lane.resOrigin code.tiles.length)))

/-- Entry frames are based at the first Q6 station. Source station origins
in the Q6 driver remain suffix-indexed and are rebased explicitly below. -/
def seedQ6FirstFrame (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : R5StarOutgoingSource.NativeFrame :=
  ⟨MacroSeedR5Decode.placeR5 code.tiles.length (nativeSeedInput code hseed).origin
      (MacroSeedR5Census.rho branch (Position.translate
        (MacroSeedR5Lane.resOrigin code.tiles.length) (Tile.Checker.TreeStock.pos 0 17 0))),
    MacroSeedR5Lane.sideIdx branch⟩

/-- This version is rooted in the actual initialized gate and carries the
corresponding emitted branch word. Its sender is the actual seed block. -/
def seedQ6Word (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4) : R5StarOutgoingSource.WordVersion :=
  ⟨(nativeSeedInput code hseed).origin,.seed (seedQ6GatePosition code hseed branch),0,0,
    (nativeSeedInput code hseed).words hcode branch⟩

/-- The receiving block is the neighbour served by this actual initialized
branch, not the sender block in which the seed centre lies. -/
def seedQ6Receiver (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : Position 2 :=
  R5ServiceInstallLayout.destination
    ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch)

/-- Native initial HEAD is odd. The full reader function is the actual
source reader constructor followed by its installed spelling and frame. -/
def seedQ6Reader (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : TileType 3 (GluePort String) :=
  FrozenFrames.tile (seedQ6FirstFrame code hseed branch).turn
    (Q6StructuralSpelling.physicalSpell
      (Q6StructuralReader.readerTile true .head true .lu))

/-- An initialized Q6 anchor uses the actual productive branch, literal
seed lookup and positive gate/HEAD seam. Other entry material is registered
from the same literal branch, rather than inferred from a public glue name.
M3 §4.2's initial-source alternative. -/
structure SeedQ6Anchor (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  branch : Fin 4
  active : (nativeSeedInput code hseed).mask hcode branch = true
  gateTile : TileType 3 (GluePort String)
  gate_present : (simulator code hcode hseed).seed (seedQ6GatePosition code hseed branch) =
    some gateTile
  gate_port : ∃ g : String, gateTile Tile.Checker.TreeStock.zp = some g ∧
    seedQ6Reader code hseed branch Tile.Checker.TreeStock.zm = some g

/-- The structural Q6 controller run on one retained input version.
Both output and control are computed from the actual input prefix, as required
by CP6 `native-station-invariant.md` I2 and the kind ledger §2. -/
def q6Run : Q6StructuralState.State → List Bool → List Bool × Q6StructuralState.State
  | state, [] => ([],state)
  | state, bit :: rest =>
      let result := Q6StructuralTransition.step state bit
      let tail := q6Run result.2 rest
      (result.1 :: tail.1,tail.2)

/-- Splitting a retained word preserves the same source state and written prefix. -/
theorem q6Run_append (state : Q6StructuralState.State) (first rest : List Bool) :
    q6Run state (first ++ rest) =
      ((q6Run state first).1 ++ (q6Run (q6Run state first).2 rest).1,
        (q6Run (q6Run state first).2 rest).2) := by
  induction first generalizing state with
  | nil => rfl
  | cons bit first ih =>
    simp only [List.cons_append,q6Run,ih]

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Q6serWord.qrun state word).1,Q6serGen.sourceState (Q6serWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Q6serWord.qrun,Q6StructuralStateTransitionBridge.sourceState_step,ih]

/-- The exact installed parity-specific bit piece before the outer frame.
The even BACKWRITE is its own repaired source; the odd piece uses its original
source serializer. Neither is replaced by the other parity's route. -/
def q6SourcePiece (odd : Bool) (state : Q6StructuralState.State) (bit : Bool) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  if odd then (Q6StructuralStation.stationPiece true state bit).map
    (fun qt => (qt.1,Q6StructuralSpelling.physicalSpell qt.2))
  else Q6StructuralEvenStation.stationPiece state bit

/-- State before a bit is fixed by the same retained raw input version. -/
def q6StateBefore (word : List Bool) (column : Nat) : Q6StructuralState.State :=
  (q6Run .head (word.take column)).2

/-- A concrete Q6 station role: actual input column, installed source parity,
and position in the exact parity-specific source list. Control is not free data. -/
structure Q6BitSource (word : List Bool) where
  odd : Bool
  column : Fin word.length
  roleIndex : Fin (q6SourcePiece odd (q6StateBefore word column.val)
    (word.get column)).length

namespace Q6BitSource
variable {word : List Bool}

/-- The exact source coordinate and six-face function of this role. The native
pass origin and affine frame are applied by the eventual anchored job record. -/
def localNode (source : Q6BitSource word) :
    Position 3 × TileType 3 (GluePort String) :=
  (q6SourcePiece source.odd (q6StateBefore word source.column.val)
    (word.get source.column)).get source.roleIndex

/-- The actual pass-driver origin uses the number of remaining input bits.
This keeps the source's `shift = (-32,0,0)` convention rather than guessing an
absolute coordinate from the prefix index. -/
def stationOrigin (source : Q6BitSource word) : Position 3 :=
  PassDriverQ6ser.q6serDriver.origin (word.length - (source.column.val+1))

/-- The translated local site before applying the registered native frame. -/
def passPosition (source : Q6BitSource word) : Position 3 :=
  Position.translate source.stationOrigin source.localNode.1

/-- The written prefix is computed from the same actual input version. -/
def writtenBefore (source : Q6BitSource word) : List Bool :=
  (q6Run .head (word.take source.column.val)).1

/-- A within-piece source successor retains the input version, column and
parity, advancing exactly one source-list position. Boundary transitions have
separate constructors; this relation does not invent them from a shared label. -/
def WithinPiece (parent child : Q6BitSource word) : Prop :=
  parent.odd = child.odd ∧ parent.column = child.column ∧
    parent.roleIndex.val + 1 = child.roleIndex.val

/-- Every chosen local node is literally in the computed source piece. -/
theorem localNode_mem (source : Q6BitSource word) :
    source.localNode ∈ q6SourcePiece source.odd
      (q6StateBefore word source.column.val) (word.get source.column) :=
  List.get_mem _ source.roleIndex

end Q6BitSource

/-- The typed reset phase is available only for a retained raw word whose
actual source controller ends in DONE. This is a source grammar condition,
not a promise that any unplaced physical phase will complete. -/
structure Q6DoneWord where
  word : List Bool
  nonempty : 0 < word.length
  done_eq : (q6Run .head word).2 = .done

/-- The first lower route writes FIRST's cap; all later columns use MIDDLE. -/
def q6LowerPhase (column : Nat) : Q6StructuralStitch.ResetPhase :=
  if column = 0 then .lowerFirst else .lowerMiddle

/-- Actual reset source indices for a word of length n. Column zero is the
last input station, and the source visits these columns right to left. -/
inductive Q6ResetRole (n : Nat) where
  | tail (i : Fin (Q6StructuralStitch.points .tail).length)
  | tailFork
  | lower (column : Fin n)
      (i : Fin (Q6StructuralStitch.points (q6LowerPhase column.val)).length)
  | west (column : Fin n) (i : Fin (Q6StructuralStitch.points .west).length)
  | middleFork (column : Fin n)
  | head (i : Fin (Q6StructuralStitch.points .head).length)

/-- Place an actual source polyline point with its declared horizontal offset. -/
def q6RoutePoint (x : Int) (q : Int × Int × Int) : Position 3 :=
  Tile.Checker.TreeStock.pos (x+q.1) q.2.1 q.2.2

/-- Exact normalized reset geometry from `q6ser_direct_stitched_frontier.py`
lines 30–39: tail at x=31, one lower/west/fork per input bit, then the head. -/
def Q6ResetRole.localPosition {n : Nat} : Q6ResetRole n → Position 3
  | .tail i => q6RoutePoint 31 ((Q6StructuralStitch.points .tail).get i)
  | .tailFork => Tile.Checker.TreeStock.pos 31 8 5
  | .lower column i => q6RoutePoint (31-32*(column.val : Int))
      ((Q6StructuralStitch.points (q6LowerPhase column.val)).get i)
  | .west column i => q6RoutePoint (31-32*(column.val : Int))
      ((Q6StructuralStitch.points .west).get i)
  | .middleFork column => Tile.Checker.TreeStock.pos (31-32*((column.val : Int)+1)) 8 5
  | .head i => q6RoutePoint (31-32*(n : Int)) ((Q6StructuralStitch.points .head).get i)

/-- Reset faces use the actual odd source or the distinct even stitched source. -/
def q6ResetSerial (odd : Bool) (phase : Q6StructuralStitch.ResetPhase)
    (i : Fin (Q6StructuralStitch.points phase).length) : TileType 3 (GluePort String) :=
  if odd then Q6StructuralWorkingReset.resetTile phase i
  else Q6StructuralStitch.resetTile phase i

/-- The entire local six-face function, retaining the actual parity namespace. -/
def Q6ResetRole.localTile {n : Nat} (odd : Bool) : Q6ResetRole n → TileType 3 (GluePort String)
  | .tail i => q6ResetSerial odd .tail i
  | .tailFork => if odd then Q6StructuralWorkingReset.resetFork true
      else Q6StructuralStitch.resetFork true
  | .lower column i => q6ResetSerial odd (q6LowerPhase column.val) i
  | .west _ i => q6ResetSerial odd .west i
  | .middleFork _ => if odd then Q6StructuralWorkingReset.resetFork false
      else Q6StructuralStitch.resetFork false
  | .head i => q6ResetSerial odd .head i

/-- The actual reset source order. The column/word length determines FIRST,
MIDDLE and final head; the observed-material theorem must justify this branch
at a birth. No physically possible reverse branch is silently called forward. -/
inductive Q6ResetNext {n : Nat} : Q6ResetRole n → Q6ResetRole n → Prop
  | tail (i j : Fin (Q6StructuralStitch.points .tail).length) (next : j.val=i.val+1) :
      Q6ResetNext (.tail i) (.tail j)
  | tailFork (i : Fin (Q6StructuralStitch.points .tail).length)
      (last : i.val+1=(Q6StructuralStitch.points .tail).length) :
      Q6ResetNext (.tail i) .tailFork
  | firstLower (column : Fin n) (first : column.val=0)
      (i : Fin (Q6StructuralStitch.points (q6LowerPhase column.val)).length) (zero : i.val=0) :
      Q6ResetNext .tailFork (.lower column i)
  | lower (column : Fin n)
      (i j : Fin (Q6StructuralStitch.points (q6LowerPhase column.val)).length)
      (next : j.val=i.val+1) : Q6ResetNext (.lower column i) (.lower column j)
  | lowerWest (column : Fin n)
      (i : Fin (Q6StructuralStitch.points (q6LowerPhase column.val)).length)
      (last : i.val+1=(Q6StructuralStitch.points (q6LowerPhase column.val)).length)
      (j : Fin (Q6StructuralStitch.points .west).length) (zero : j.val=0) :
      Q6ResetNext (.lower column i) (.west column j)
  | west (column : Fin n) (i j : Fin (Q6StructuralStitch.points .west).length)
      (next : j.val=i.val+1) : Q6ResetNext (.west column i) (.west column j)
  | middleFork (column : Fin n) (i : Fin (Q6StructuralStitch.points .west).length)
      (last : i.val+1=(Q6StructuralStitch.points .west).length) :
      Q6ResetNext (.west column i) (.middleFork column)
  | nextLower (column nextColumn : Fin n) (next : nextColumn.val=column.val+1)
      (i : Fin (Q6StructuralStitch.points (q6LowerPhase nextColumn.val)).length) (zero : i.val=0) :
      Q6ResetNext (.middleFork column) (.lower nextColumn i)
  | firstHead (column : Fin n) (last : column.val+1=n)
      (i : Fin (Q6StructuralStitch.points .head).length) (zero : i.val=0) :
      Q6ResetNext (.middleFork column) (.head i)
  | head (i j : Fin (Q6StructuralStitch.points .head).length) (next : j.val=i.val+1) :
      Q6ResetNext (.head i) (.head j)

/-- The actual periodic-return source index includes the station repetition.
One physical fork type is reused; its occurrence retains the real station. -/
inductive Q6PeriodicRole (n : Nat) where
  | entrance (phase : Fin 35)
  | fork (station : Fin n)
  | middle (station : Fin (n-1)) (phase : Fin 35)
  | terminal (phase : Fin 36)

/-- Erasure to the source's physical role never recovers a station index
from the periodic label: that index remains source-occurrence data. -/
def Q6PeriodicRole.sourceRole {n : Nat} : Q6PeriodicRole n → Q6StructuralReturn.Role
  | .entrance phase => .entrance phase
  | .fork _ => .fork
  | .middle _ phase => .middle phase
  | .terminal phase => .terminal phase

/-- The full periodic-return function in its actual parity namespace. -/
def Q6PeriodicRole.localTile {n : Nat} (odd : Bool) (role : Q6PeriodicRole n) :
    TileType 3 (GluePort String) :=
  if odd then Q6StructuralReturn.faces role.sourceRole
  else Q6StructuralReturn.evenFaces role.sourceRole

/-- First input-station coordinate relative to the last station at the origin. -/
def q6FirstX (n : Nat) : Int := -32*((n : Int)-1)

/-- The source driver's actual suffix origin has the claimed horizontal
coordinate. This checks the normalization against the existing API. -/
theorem q6Driver_origin (k : Nat) : PassDriverQ6ser.q6serDriver.origin k =
    Tile.Checker.TreeStock.pos (-32*(k : Int)) 0 0 := by
  induction k with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32*(0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ k ih =>
    change Position.translate (Tile.Checker.TreeStock.pos (-32) 0 0)
      (PassDriverQ6ser.q6serDriver.origin k) =
        Tile.Checker.TreeStock.pos (-32*((k+1 : Nat) : Int)) 0 0
    rw [ih]
    funext axis
    fin_cases axis <;> simp [Position.translate,Tile.Checker.TreeStock.pos] <;> omega

/-- The periodic-route first-station origin is the actual driver's origin
for the first input bit, with a nonempty raw word. -/
theorem q6FirstX_eq_origin (n : Nat) (hn : 0<n) :
    q6FirstX n = (PassDriverQ6ser.q6serDriver.origin (n-1)) 0 := by
  rw [q6Driver_origin]
  have hs : ((n-1 : Nat) : Int) = (n : Int)-1 := by omega
  simp [q6FirstX,Tile.Checker.TreeStock.pos,hs]

/-- Source-periodic coordinates, directly transcribing `return_geometry`
lines 135–180 and stitched translate `(x,y-17,z+7)`, then subtracting the
Q6 working height. The final cap14 input is (31,2,-14). -/
def Q6PeriodicRole.localPosition {n : Nat} : Q6PeriodicRole n → Position 3
  | .entrance phase =>
      if phase.val≤32 then Tile.Checker.TreeStock.pos (q6FirstX n+(phase.val : Int)-1) 18 (-2)
      else if phase.val=33 then Tile.Checker.TreeStock.pos (q6FirstX n+31) 19 (-2)
      else Tile.Checker.TreeStock.pos (q6FirstX n+32) 19 (-2)
  | .fork station => Tile.Checker.TreeStock.pos (q6FirstX n+32*((station.val : Int)+1)) 19 (-1)
  | .middle station phase =>
      let x := q6FirstX n+32*((station.val : Int)+1)
      if phase.val=0 then Tile.Checker.TreeStock.pos x 18 (-1)
      else if phase.val≤32 then Tile.Checker.TreeStock.pos (x+(phase.val : Int)-1) 18 (-2)
      else if phase.val=33 then Tile.Checker.TreeStock.pos (x+31) 19 (-2)
      else Tile.Checker.TreeStock.pos (x+32) 19 (-2)
  | .terminal phase =>
      if phase.val=0 then Tile.Checker.TreeStock.pos 31 19 (-1)
      else if phase.val=1 then Tile.Checker.TreeStock.pos 31 20 (-1)
      else if phase.val=2 then Tile.Checker.TreeStock.pos 31 20 (-2)
      else if phase.val=3 then Tile.Checker.TreeStock.pos 32 20 (-2)
      else if phase.val=4 then Tile.Checker.TreeStock.pos 33 20 (-2)
      else if phase.val≤22 then Tile.Checker.TreeStock.pos 33 (24-(phase.val : Int)) (-2)
      else if phase.val≤34 then Tile.Checker.TreeStock.pos 33 2 (20-(phase.val : Int))
      else Tile.Checker.TreeStock.pos 32 2 (-14)

/-- Source order with the actual FIRST/MIDDLE sensor branch, retaining every
station occurrence of the repeated physical fork. -/
inductive Q6PeriodicNext {n : Nat} : Q6PeriodicRole n → Q6PeriodicRole n → Prop
  | entrance (i j : Fin 35) (next : j.val=i.val+1) :
      Q6PeriodicNext (.entrance i) (.entrance j)
  | firstFork (i : Fin 35) (last : i.val=34) (j : Fin n) (first : j.val=0) :
      Q6PeriodicNext (.entrance i) (.fork j)
  | continue (j : Fin n) (k : Fin (n-1)) (same : k.val=j.val)
      (i : Fin 35) (first : i.val=0) : Q6PeriodicNext (.fork j) (.middle k i)
  | stop (j : Fin n) (last : j.val+1=n) (i : Fin 36) (first : i.val=0) :
      Q6PeriodicNext (.fork j) (.terminal i)
  | middle (j : Fin (n-1)) (i k : Fin 35) (next : k.val=i.val+1) :
      Q6PeriodicNext (.middle j i) (.middle j k)
  | nextFork (j : Fin (n-1)) (i : Fin 35) (last : i.val=34)
      (k : Fin n) (next : k.val=j.val+1) : Q6PeriodicNext (.middle j i) (.fork k)
  | terminal (i j : Fin 36) (next : j.val=i.val+1) :
      Q6PeriodicNext (.terminal i) (.terminal j)

/-- The actual source slot of a read-zero SELECT commit. The odd branch
uses the post-elbow source, as required by CP29
`CBP-INTERNAL-CONTACT-CLOSURE.md` §§2,4. -/
def selectCommitSlots (side : Fin 4) (odd written : Bool) :
    List PassDriverSelect.Slot :=
  if odd then (FamilySelect.oddData side).elbow.slots false written
  else (FamilySelect.evenData side).slots false written

/-- Both source parities contain the stated complete commit constructor. -/
theorem selectCommit_slot (side : Fin 4) (odd written : Bool) :
    ((PassDriverSelect.pos 0 (-1) 0,
      R5NativeSelectClassifier.commitKind side odd written,
      PassDriverSelect.Mode.choice) : PassDriverSelect.Slot) ∈
        selectCommitSlots side odd written := by
  cases odd with
  | false =>
    exact List.mem_of_getElem? (R5NativeSelectClassifier.even_commit_getElem side written)
  | true => exact R5NativeSelectClassifier.odd_commit_mem side written

/-- A read-zero SELECT commit occurrence presented by its actual source row
and its actual installed side. This is the source-constructor fragment of M3
§1 clause 2; it does not assert owner, pass, word, or writer registration. -/
structure SelectCommitOccurrence (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    {placements : List (simulator code hcode hseed).Placement}
    (occurrence : (simulator code hcode hseed).PlacementOccurrence placements) where
  side : Fin 4
  odd : Bool
  written : Bool
  row : PassDriverSelect.Row
  row_mem : row ∈ (R5NativeSelectClassifier.selectData side odd).rows
  read_zero : row.b = false
  write_eq : row.bp = written
  tile_eq : occurrence.placement.tile =
    R5NativeSelectClassifier.renderedCommit side odd written row

namespace SelectCommitOccurrence
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {placements : List (simulator code hcode hseed).Placement}
  {occurrence : (simulator code hcode hseed).PlacementOccurrence placements}

/-- The recorded source constructor belongs to the actual installed SELECT
family, including the source odd elbow and the fixed cbp frame. -/
theorem installed (reg : SelectCommitOccurrence code hcode hseed occurrence) :
    occurrence.placement.tile ∈ (FamilySelect.physicalFamily reg.side).stock := by
  rw [reg.tile_eq]
  exact R5NativeSelectClassifier.renderedCommit_mem_physical reg.side reg.odd reg.written
    reg.row reg.row_mem reg.read_zero reg.write_eq

/-- The two names come from the same actual source row and the original
stationStateNames array. Neither name is reconstructed from an ordinal. -/
theorem names (reg : SelectCommitOccurrence code hcode hseed occurrence) :
    ∃ a z : R5CommonSelectSourceDecoder.StateName,
      FamilySelectSpelling.stationStateNames[reg.row.s]? = some a ∧
      FamilySelectSpelling.stationStateNames[reg.row.t]? = some z := by
  obtain ⟨a,z,ha,hz⟩ := R5NativeSelectClassifier.selectData_rowNames
    reg.side reg.odd reg.row reg.row_mem
  exact ⟨a,z,R5TakePrimeRecognition.stationSemantic_of_text ha,
    R5TakePrimeRecognition.stationSemantic_of_text hz⟩

/-- The occurrence's upward store retains the same row's source/target
indices, written bit, installed side, and exact recipe frame. -/
theorem upward (reg : SelectCommitOccurrence code hcode hseed occurrence) :
    occurrence.placement.tile Tile.Checker.TreeStock.zp =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex reg.side)
        (FamilySelectSpelling.spell reg.side
          (reg.odd,(R5NativeSelectClassifier.storeClass reg.odd reg.written,
            [reg.row.s,reg.row.t])))) := by
  rw [reg.tile_eq]
  exact R5NativeSelectClassifier.renderedCommit_up reg.side reg.odd reg.written reg.row

end SelectCommitOccurrence

/-- Fixed source numerics remain symbolic in dependent source-role bounds.
These are the installed scale functions, not independently supplied values. -/
@[irreducible] def receiverC (n : Nat) : Nat := R5PayloadScale.r5C n
@[irreducible] def receiverM (n : Nat) : Nat := R5PayloadScale.r5M n
@[irreducible] def receiverHeight (n : Nat) : Nat := ScaleR5.heightR5 n
@[irreducible] def receiverProbe (n : Nat) : List Bool := (R5Params.ofTargetSize n).probeDs

/-- Conditional receiver source data, anchored at one original HEAD.
All widths, counter bounds and subsequent probe words come from the fixed
target size and the same delivered field record. Its global authentic
realization is an output of the joint sender/material theorem, not a raw
pre-sender premise. M1/M2 §§2--3; M3 §1 clauses 2--3. -/
structure ReceiverContext (code : CanonicalTargetCode 2) where
  receiver : Position 2
  side : Fin 4
  original : R5StarOutgoingSource.WordVersion
  gate : R5StarOutgoingSource.EntryRef
  head : R5StarOutgoingSource.EntryRef
  fields : Q6serChainJoin.DeliveredInput (receiverC code.tiles.length)
    (receiverM code.tiles.length)
  word_eq : original.bits = fields.word
  sender_eq : original.sender = (R5ServiceInstallLayout.incoming receiver side).1
  shape : R5PayloadScale.R5Shape code.tiles.length fields.counter0 fields.fields fields.body fields.ds
  probe_eq : fields.ds = receiverProbe code.tiles.length

namespace ReceiverContext
variable {code : CanonicalTargetCode 2}

def C (_ : ReceiverContext code) : Nat := receiverC code.tiles.length
def M (_ : ReceiverContext code) : Nat := receiverM code.tiles.length
def height (_ : ReceiverContext code) : Nat := receiverHeight code.tiles.length
def retWidth (r : ReceiverContext code) : Nat := r.M+1
def cdWidth (r : ReceiverContext code) : Nat := r.C-r.M

/-- The lane placement is the actual incoming edge's affine frame. It is
not recovered from an arbitrary occupied tile's macroblock. -/
def place (r : ReceiverContext code) (p : Position 3) : Position 3 :=
  R5LaneR5.laneCell code.tiles.length (R5ServiceInstallLayout.incoming r.receiver r.side) p

def turn (r : ReceiverContext code) : Fin 4 := r.side+2

def firstFrame (r : ReceiverContext code) : R5StarOutgoingSource.NativeFrame :=
  ⟨r.place 0,r.turn⟩

def gatePosition (r : ReceiverContext code) : Position 3 :=
  r.place (Tile.Checker.TreeStock.pos (-1) 1 0)

def headPosition (r : ReceiverContext code) : Position 3 :=
  r.place (Tile.Checker.TreeStock.pos (-1) 1 1)

/-- The selector reads the genuine source output N(v), with no second
publication or inversion of a minimized control identifier. -/
def workingWord (r : ReceiverContext code) : List Bool := (q6Run .head r.original.bits).1

/-- Receiver-owned normalization establishes a new retained word version
rooted at this actual HEAD; the incoming sender remains in `original`. -/
def selectWord (r : ReceiverContext code) : R5StarOutgoingSource.WordVersion :=
  ⟨r.receiver,r.head,r.original.job,r.original.version+1,r.workingWord⟩

/-- The initial native Q6 row is odd. Its first-station rebase calls the
actual suffix-indexed driver origin, rather than assuming a forward pitch. -/
@[irreducible] def q6Moves (r : ReceiverContext code) (column : Fin r.original.bits.length) :
    List R5StarOutgoingSource.StringMove :=
  let state := q6StateBefore r.original.bits column.val
  let offset := R5StarOutgoingSource.stationOrigin PassDriverQ6ser.q6serDriver
    r.original.bits.length column.val
  (q6SourcePiece true state (r.original.bits.get column)).map fun move =>
    (r.place (Position.translate offset move.1),FrozenFrames.tile r.turn move.2)

/-- One canonical full CHAIN script owns working reset, periodic return
and seal. Its unplaced X exit belongs to PROBE, so it is excluded here. -/
@[irreducible] def chainMoves (r : ReceiverContext code) : List R5StarOutgoingSource.StringMove :=
  (P5TDrivers.walkMovesS r.side r.C r.M).map fun move => (r.place move.1,move.2)

def probeWord (r : ReceiverContext code) (row : Nat) : List Bool :=
  ProbeWord.probeWord (ProbeWord.rowWord r.fields.ds row)

@[irreducible] def probeMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (row : Fin (r.height+1)) : List R5StarOutgoingSource.StringMove :=
  ((P5TDrivers.rowDriverS r.side r.C r.M r.fields.ds row.val).passSchedule
    (simulator code hcode hseed) Q6StructuralProbeState.State.head (r.probeWord row.val)).map
      fun placement => (r.place placement.position,placement.tile)

/-- Only rows strictly below the original countdown height have a reset.
The final reset exit remains the next PROBE row's first placement. -/
@[irreducible] def resetMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (row : Fin r.height) : List R5StarOutgoingSource.StringMove :=
  (P5TDrivers.resetScheduleAtS (simulator code hcode hseed)
    (ProbeRowFrame.rowOffset r.C r.M r.fields.ds row.val) r.side (ProbeRowFrame.rowParity row.val)
    (ProbeRowFrame.probeTail r.fields.ds row.val).length).map
      fun placement => (r.place placement.position,placement.tile)

/-- The actual new-index centre is obtained from generic R5CodeData
geometry. No old-platform code-data wrapper is used. -/
def centre (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : Position 3 :=
  MacroSeedR5Decode.centreCell (data code hcode hseed) Paper.GridLayout.slice r.receiver

/-- RET's pure affine constructor works with the new centre and the
source-derived ruler dimensions; the old typed `frameN D` is unnecessary. -/
def retFrame (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : R5FamNativeIntake.AffineFrame :=
  R5RetNativeJ.retFrame (r.centre hcode hseed) 2 r.side r.retWidth r.height

def apexMove (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (index : Fin 55) : R5StarOutgoingSource.StringMove :=
  (Position.translate (r.centre hcode hseed)
    (R5RetNativeJ.rotP 2 r.side (R5IntakeTailConcrete.apexOff index)),
    R5IntakeTailConcrete.apexTile r.side
      (P5TDrivers.bitOf (ProbeRowFrame.rowParity r.height)) index)

def claimTile (r : ReceiverContext code) : TileType 3 (GluePort String) :=
  FrozenFrames.tile 2 (Race55Source.stringFamily.gen (r.side,.claim))

@[irreducible] def retMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : List R5StarOutgoingSource.StringMove :=
  R5RetNativeJ.schedR (r.retFrame hcode hseed) (R5RetResidue.fS 2 r.side) r.retWidth r.height

/-- The actual C'/D' frame is RET composed with the literal source offset
(-32k,0,14), preserving the KONN/full-tile seam. -/
def cdPlace (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (p : Position 3) : Position 3 :=
  (r.retFrame hcode hseed).ρ (Position.translate (R5CdNativeJ.cdOff r.cdWidth) p)

/-- The gate is owned by this CD list. Its SELECT LU exit is not included. -/
@[irreducible] def cdMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : List R5StarOutgoingSource.StringMove :=
  (R5CdNativeJ.cdFullJ (R5NativeBoardS.nativeCd r.side) (r.cdPlace hcode hseed) r.cdWidth).map
    Prod.fst

def selectSide (r : ReceiverContext code) : Fin 4 := MacroSeedR5Lane.sideIdx (2+r.side)

def selectFrame (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : R5StarOutgoingSource.NativeFrame :=
  ⟨r.cdPlace hcode hseed 0,2+r.side⟩

end ReceiverContext

/-- The receiver role language contains bounded lookups in the actual
source lists. Unfinished or losing intake prefixes remain valid roles;
there is no completion, reserve or future winner in this index type. -/
inductive ReceiverRole {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code) where
  | q6 (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length)
  | chain (index : Fin context.chainMoves.length)
  | probe (row : Fin (context.height+1)) (index : Fin (context.probeMoves hcode hseed row).length)
  | reset (row : Fin context.height) (index : Fin (context.resetMoves hcode hseed row).length)
  | apex (index : Fin 55)
  | claim
  | ret (index : Fin (context.retMoves hcode hseed).length)
  | cd (index : Fin (context.cdMoves hcode hseed).length)

/-- Source evaluation returns both the exact absolute site and all six
installed faces. Membership in a source list asserts no actual birth. -/
def ReceiverRole.move {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → R5StarOutgoingSource.StringMove
  | .q6 column index => (context.q6Moves column).get index
  | .chain index => context.chainMoves.get index
  | .probe row index => (context.probeMoves hcode hseed row).get index
  | .reset row index => (context.resetMoves hcode hseed row).get index
  | .apex index => context.apexMove hcode hseed index
  | .claim => (context.centre hcode hseed,context.claimTile)
  | .ret index => (context.retMoves hcode hseed).get index
  | .cd index => (context.cdMoves hcode hseed).get index

/-- The exact receiver source graph follows the same anchored job. Each
boundary names only two actually indexed roles; none asserts that an
unfinished source piece eventually reaches its exit or wins the centre. -/
inductive ReceiverEdge {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → ReceiverRole hcode hseed context → Prop
  | q6 (c : Fin context.original.bits.length) (i j : Fin (context.q6Moves c).length)
      (next : j.val = i.val+1) : ReceiverEdge (.q6 c i) (.q6 c j)
  | q6Column (c d : Fin context.original.bits.length)
      (i : Fin (context.q6Moves c).length) (j : Fin (context.q6Moves d).length)
      (column : d.val = c.val+1) (last : i.val+1 = (context.q6Moves c).length)
      (first : j.val = 0) : ReceiverEdge (.q6 c i) (.q6 d j)
  | q6Chain (c : Fin context.original.bits.length) (i : Fin (context.q6Moves c).length)
      (j : Fin context.chainMoves.length) (column : c.val+1 = context.original.bits.length)
      (last : i.val+1 = (context.q6Moves c).length) (first : j.val = 0) :
      ReceiverEdge (.q6 c i) (.chain j)
  | chain (i j : Fin context.chainMoves.length) (next : j.val = i.val+1) :
      ReceiverEdge (.chain i) (.chain j)
  | chainProbe (i : Fin context.chainMoves.length) (row : Fin (context.height+1))
      (j : Fin (context.probeMoves hcode hseed row).length)
      (last : i.val+1 = context.chainMoves.length) (zero : row.val = 0) (first : j.val = 0) :
      ReceiverEdge (.chain i) (.probe row j)
  | probe (row : Fin (context.height+1)) (i j : Fin (context.probeMoves hcode hseed row).length)
      (next : j.val = i.val+1) : ReceiverEdge (.probe row i) (.probe row j)
  | probeReset (row : Fin (context.height+1)) (reset : Fin context.height)
      (i : Fin (context.probeMoves hcode hseed row).length)
      (j : Fin (context.resetMoves hcode hseed reset).length)
      (same : reset.val = row.val) (last : i.val+1 = (context.probeMoves hcode hseed row).length)
      (first : j.val = 0) : ReceiverEdge (.probe row i) (.reset reset j)
  | reset (row : Fin context.height) (i j : Fin (context.resetMoves hcode hseed row).length)
      (next : j.val = i.val+1) : ReceiverEdge (.reset row i) (.reset row j)
  | resetProbe (reset : Fin context.height) (row : Fin (context.height+1))
      (i : Fin (context.resetMoves hcode hseed reset).length)
      (j : Fin (context.probeMoves hcode hseed row).length) (next : row.val = reset.val+1)
      (last : i.val+1 = (context.resetMoves hcode hseed reset).length) (first : j.val = 0) :
      ReceiverEdge (.reset reset i) (.probe row j)
  | probeApex (row : Fin (context.height+1))
      (i : Fin (context.probeMoves hcode hseed row).length) (apex : Fin 55)
      (terminal : row.val = context.height)
      (last : i.val+1 = (context.probeMoves hcode hseed row).length) (first : apex.val = 0) :
      ReceiverEdge (.probe row i) (.apex apex)
  | apex (i j : Fin 55) (next : j.val = i.val+1) : ReceiverEdge (.apex i) (.apex j)
  | claim (i : Fin 55) (tip : i.val = 54) : ReceiverEdge (.apex i) .claim
  | claimRet (i : Fin (context.retMoves hcode hseed).length) (first : i.val = 0) :
      ReceiverEdge .claim (.ret i)
  | ret (i j : Fin (context.retMoves hcode hseed).length) (next : j.val = i.val+1) :
      ReceiverEdge (.ret i) (.ret j)
  | retCd (i : Fin (context.retMoves hcode hseed).length)
      (j : Fin (context.cdMoves hcode hseed).length)
      (last : i.val+1 = (context.retMoves hcode hseed).length) (first : j.val = 0) :
      ReceiverEdge (.ret i) (.cd j)
  | cd (i j : Fin (context.cdMoves hcode hseed).length) (next : j.val = i.val+1) :
      ReceiverEdge (.cd i) (.cd j)

/-- Native occurrence vocabulary after material authentication. Static
all-stock roles are separate: no native word-run subset replaces C*'s
complete control/read/key domains. -/
inductive AuthSource (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  | receiver (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
  | selectStation (role : SelectStationRole) (choice : Option R5StarOutgoingSource.EntryRef)
  | selectReturn (role : SelectReturnRole) (choice : R5StarOutgoingSource.EntryRef)
  | dispatch (role : R5StarOutgoingSource.Dispatch.Occurrence)
  | outgoing (role : R5StarOutgoingSource.Occurrence)

namespace AuthSource
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def move : AuthSource code hcode hseed → R5StarOutgoingSource.StringMove
  | .receiver _ role => role.move
  | .selectStation role _ => (role.position,role.tile)
  | .selectReturn role _ => (role.position,role.tile)
  | .dispatch role => (role.position,role.tile)
  | .outgoing role => (role.position,role.tile)

/-- Ownership is computed from the source root. In particular a delivery's
outgoing sender is not substituted for the next receiver's anchored block. -/
def owner : AuthSource code hcode hseed → Position 2
  | .receiver context _ => context.receiver
  | .selectStation role _ => role.word.sender
  | .selectReturn role _ => role.word.sender
  | .dispatch role => role.owner
  | .outgoing role => role.owner

def word : AuthSource code hcode hseed → R5StarOutgoingSource.WordVersion
  | .receiver context _ => context.original
  | .selectStation role _ => role.word
  | .selectReturn role _ => role.word
  | .dispatch role => role.word
  | .outgoing role => role.word

/-- Actual-history binding of choice references is additional to the exact
whole-node equality, not a consequence of a station label's appearance. -/
def ChoiceBound {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) :
    AuthSource code hcode hseed → Prop
  | .receiver _ _ => True
  | .selectStation role choice => role.ChoiceBinding history child choice
  | .selectReturn role choice =>
      role.exit.choiceBinding role.frame choice (simulator code hcode hseed).seed history.lookup ∧
        history.Earlier choice child
  | .dispatch role =>
      role.ref = .birth (history.rank child) ∧
      role.ChoiceBinding (simulator code hcode hseed).seed history.lookup ∧
      ∀ ref, role.choice = some ref → history.Earlier ref child ∨ ref = role.ref
  | .outgoing role =>
      role.ref = .birth (history.rank child) ∧
      role.ChoiceBinding (simulator code hcode hseed).seed history.lookup ∧
      ∀ ref, role.choice = some ref → history.Earlier ref child ∨ ref = role.ref

/-- Native HEAD constructor in this context's fixed entry frame. -/
def receiverHeadTile (context : ReceiverContext code) : TileType 3 (GluePort String) :=
  FrozenFrames.tile context.turn (Q6StructuralSpelling.physicalSpell
    (Q6StructuralReader.readerTile true .head true .lu))

/-- Stored HEAD references denote the actual same-source HEAD occurrence,
at or before the current birth. A public HEAD-looking label is insufficient. -/
def RootBound {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) :
    AuthSource code hcode hseed → Prop
  | .receiver context role =>
      (∃ head : history.NonseedOccurrence,
        context.head = .birth (history.rank head) ∧ history.rank head ≤ history.rank child ∧
        (history.placement head).position = context.headPosition ∧
        (history.placement head).tile = receiverHeadTile context) ∧
      (match role with
        | .q6 column index =>
            column.val = 0 → index.val = 0 → context.head = .birth (history.rank child)
        | _ => True)
  | _ => True

/-- The source's declared parent reference is immutable where its source
record contains one. Receiver/SELECT local edges determine their parents
through the separate exact source graph below. -/
def DeclaredParent (parent : R5StarOutgoingSource.EntryRef) : AuthSource code hcode hseed → Prop
  | .dispatch role => role.parent = parent
  | .outgoing role => role.parent = parent
  | _ => True

/-- The only initial native source entry is an actual exposed seed gate
and its odd Q6 HEAD. This preserves the literal word, side and full affine
frame. No diagnostic DRP or arbitrary source root is relabelled initial. -/
def Initial (parent self : R5StarOutgoingSource.EntryRef) : AuthSource code hcode hseed → Prop
  | .receiver context (.q6 column index) =>
      ∃ anchor : SeedQ6Anchor code hcode hseed,
        context.original = seedQ6Word code hcode hseed anchor.branch ∧
        context.receiver = seedQ6Receiver code hseed anchor.branch ∧
        context.side = R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx anchor.branch) ∧
        context.firstFrame = seedQ6FirstFrame code hseed anchor.branch ∧
        context.gate = .seed (seedQ6GatePosition code hseed anchor.branch) ∧
        parent = context.gate ∧ context.head = self ∧ column.val = 0 ∧ index.val = 0
  | _ => False

end AuthSource

/-- Complete native source joins. Every constructor is a literal source
edge or handoff between already specified source pieces. It supplies no
birth, completion, compatibility or progress theorem. -/
inductive AuthSourceEdge {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (childRef : R5StarOutgoingSource.EntryRef) :
    AuthSource code hcode hseed → AuthSource code hcode hseed → Prop
  | receiver (context : ReceiverContext code) (before after : ReceiverRole hcode hseed context)
      (edge : ReceiverEdge before after) :
      AuthSourceEdge childRef (.receiver context before) (.receiver context after)
  | receiverSelect (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length) (after : SelectStationRole)
      (last : index.val+1 = (context.cdMoves hcode hseed).length)
      (word : after.word = context.selectWord) (side : after.side = context.selectSide)
      (parity : after.odd = false) (frame : after.frame = context.selectFrame hcode hseed)
      (column : after.column.val = 0) (first : after.slot.val = 0) :
      AuthSourceEdge childRef (.receiver context (.cd index)) (.selectStation after none)
  | selectStation (before after : SelectStationRole)
      (oldChoice newChoice : Option R5StarOutgoingSource.EntryRef)
      (edge : SelectStationEdge before after)
      (choice : SelectChoiceStep oldChoice newChoice childRef
        (decide (before.column.val ≠ after.column.val))) :
      AuthSourceEdge childRef (.selectStation before oldChoice) (.selectStation after newChoice)
  | selectReset (before : SelectStationRole) (after : SelectReturnRole)
      (choice : R5StarOutgoingSource.EntryRef) (edge : SelectStationToReturn before after) :
      AuthSourceEdge childRef (.selectStation before (some choice)) (.selectReturn after choice)
  | selectReturn (before after : SelectReturnRole) (choice : R5StarOutgoingSource.EntryRef)
      (edge : SelectReturnEdge before after) :
      AuthSourceEdge childRef (.selectReturn before choice) (.selectReturn after choice)
  | selectDispatch (before : SelectReturnRole) (choice : R5StarOutgoingSource.EntryRef)
      (after : R5StarOutgoingSource.Dispatch.Occurrence)
      (root : R5StarOutgoingSource.Dispatch.Root)
      (phase : Fin (root.content.n+1)) (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : R5StarOutgoingSource.CbpColumn root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
      (piece : after.source = .cbpStation root phase column trace)
      (body : before.extra = false) (last : before.index.val+1 = before.moves.length)
      (word : root.word.bits = before.exit.output) (sender : root.word.sender = before.word.sender)
      (job : root.word.job = before.word.job) (version : root.word.version = before.word.version+1)
      (anchor : root.word.anchor = root.selected) (side : root.side = before.side)
      (parity : root.parity = before.odd) (frame : root.frame = before.frame)
      (phaseZero : phase.val = 0) (columnZero : column.val = 0)
      (first : after.index.val = 0) (pending : after.choice = none) :
      AuthSourceEdge childRef (.selectReturn before choice) (.dispatch after)
  | dispatch (before after : R5StarOutgoingSource.Dispatch.Occurrence)
      (edge : R5StarOutgoingSource.Dispatch.SourceSuccessor before after) :
      AuthSourceEdge childRef (.dispatch before) (.dispatch after)
  | dispatchOutgoing (before : R5StarOutgoingSource.Dispatch.Occurrence)
      (after : R5StarOutgoingSource.Occurrence)
      (edge : R5StarOutgoingSource.Dispatch.OutgoingSuccessor before after) :
      AuthSourceEdge childRef (.dispatch before) (.outgoing after)
  | outgoing (before after : R5StarOutgoingSource.Occurrence)
      (edge : R5StarOutgoingSource.SourceSuccessor before after) :
      AuthSourceEdge childRef (.outgoing before) (.outgoing after)
  | outgoingReceiver (before : R5StarOutgoingSource.Occurrence) (context : ReceiverContext code)
      (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length)
      (target : before.source.handoff before.frame =
        some (.q6 context.original true context.firstFrame))
      (last : before.index.val+1 = (before.source.moves before.frame.turn).length)
      (gate : context.gate = before.ref) (firstColumn : column.val = 0) (first : index.val = 0) :
      AuthSourceEdge childRef (.outgoing before) (.receiver context (.q6 column index))

/-- A raw skeleton carries only actual physical data, before the joint
sender induction authenticates global word/frame/material registrations.
In particular it does not assume canonical input or a prior prime Commit. -/
structure RawSkeleton {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) where
  sourceAlias : ∀ child : history.NonseedOccurrence,
    {sourceAlias : PhysicalAlias // aliasTile sourceAlias = (history.placement child).tile}
  parent : ∀ child : history.NonseedOccurrence, history.PositiveParent child

/-- The source value is a declaration with an actual site/full-tile and
choice binding. Its all-birth producer is the joint stage-4 theorem. -/
structure AuthRegistration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) where
  source : AuthSource code hcode hseed
  node_eq : source.move = ((history.placement child).position,(history.placement child).tile)
  choice_bound : source.ChoiceBound history child
  root_bound : source.RootBound history child

/-- An actual current SELECT choice slot whose same source row has the
independently defined semantic TAKE annotation. Earlier choice slots and a
terminal E-row do not satisfy this current-row registration. The accepted
row-9 recognition theorem supplies its canonical-input interpretation. -/
def SelectStationRole.IsTake (role : SelectStationRole) : Prop :=
  (((R5StarOutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).get role.slot).2.2 =
    PassDriverSelect.Mode.choice ∧
  SelectPrefixEffect.namedTakeB role.trace.row.s role.trace.row.b
    role.trace.row.bp role.trace.row.t = true

/-- A dispatch root retains the actual earlier SELECT TAKE, not merely a
scalar record number or a canonical-looking output word. Its registration
belongs to this same history and this same SELECT input version/frame.
M1/M2 CP35's actual chosen source and M3 §1 clauses 2--3. -/
def SelectedRootBinding {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child)
    (child : history.NonseedOccurrence) (root : R5StarOutgoingSource.Dispatch.Root) : Prop :=
  ∃ (selected terminal : history.NonseedOccurrence) (role : SelectStationRole)
    (final : SelectReturnRole) (lastChoice : R5StarOutgoingSource.EntryRef),
    root.selected = .birth (history.rank selected) ∧ history.Earlier root.selected child ∧
    history.Earlier (.birth (history.rank terminal)) child ∧
    (registration selected).source = .selectStation role (some root.selected) ∧
    (registration terminal).source = .selectReturn final lastChoice ∧
    role.IsTake ∧ role.word = final.word ∧
    role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
    root.word.bits = final.exit.output ∧ final.extra = false ∧
    final.index.val+1 = final.moves.length ∧
    role.word.sender = root.word.sender ∧ role.side = root.side ∧
    role.odd = root.parity ∧ role.frame = root.frame ∧
    final.side = root.side ∧ final.odd = root.parity ∧ final.frame = root.frame

/-- The actual-parent portion of the joint stage-4 authentication result.
Every chosen physical parent is either the literal initialized Q6 gate or
an earlier occurrence linked by the closed native source graph. Cross-owner
parents carry their own earlier finite Commit; universal decoder-root
ownership is deliberately a separate, downstream envelope consequence.
M3 §1 clauses 1--4 and §4.2's actual-predecessor induction. -/
structure AuthenticatedAncestry {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) where
  registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child
  selected_root : ∀ child dispatch,
    (registration child).source = .dispatch dispatch →
    SelectedRootBinding registration child dispatch.source.root
  declared_parent : ∀ child, (registration child).source.DeclaredParent
    (raw.parent child).atom.ref
  source_edge : ∀ child,
    (registration child).source.Initial (raw.parent child).atom.ref
      (.birth (history.rank child)) ∨
    ∃ parent : history.NonseedOccurrence,
      (raw.parent child).atom.ref = .birth (history.rank parent) ∧
      AuthSourceEdge (.birth (history.rank child))
        (registration parent).source (registration child).source
  represented_parent : ∀ child parent : history.NonseedOccurrence,
    (raw.parent child).atom.ref = .birth (history.rank parent) →
    ParentDecoration history child (registration parent).source.owner
      (registration child).source.owner

/-- M3 §1 clause 5 quantifies over every exact decoder witness and every
noninitial occurrence used by it. No preferred SELECT trace or selected
witness may replace this universal root condition. It is produced downstream
from actual-prefix envelopes, after the joint sender authentication. -/
def DecoderRootOwnership {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    (registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child) : Prop :=
  ∀ (block : Position 2) (targetTile : TileType 2 (GluePort code.Label))
    (witness : ExactDecoderWitness code hcode hseed source block targetTile),
    witness.NativeSeed ∧ ∀ child : history.NonseedOccurrence,
      witness.UsesOccurrence history child → (registration child).source.owner = block

namespace SourceTransport
open R5StarOutgoingSource

/-- Rescheduling changes only actual occurrence references. Native words,
controls, affine frames and finite source indices remain the same data. -/
def delayRun (f : Nat → Nat) (run : DelayRun) : DelayRun :=
  { run with original := run.original.reindex f }

def outExit (f : Nat → Nat) {word : WordVersion} {side : Fin 4} {odd : Bool}
    (exit : OutExit word side odd) : OutExit (word.reindex f) side odd :=
  ⟨exit.column,exit.final,exit.trace,exit.live⟩

def cbpExit (f : Nat → Nat) {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    Dispatch.CbpExit (word.reindex f) side odd start :=
  ⟨exit.column,exit.final,exit.trace,exit.key,exit.live⟩

/-- Complete outgoing source metadata, with every rooted version anchor
transported and no change of a pre-existing source control or physical frame. -/
def outgoingPiece (f : Nat → Nat) : SourcePiece → SourcePiece
  | .outStation w d p c trace => .outStation (w.reindex f) d p c trace
  | .outExtra w d p exit => .outExtra (w.reindex f) d p (outExit f exit)
  | .bterm w d p exit => .bterm (w.reindex f) d p (outExit f exit)
  | .lift1 w p key live => .lift1 (w.reindex f) p key live
  | .copy w p pass mode => .copy (w.reindex f) p pass mode
  | .travelStation w p mode c => .travelStation (w.reindex f) p mode c
  | .travelRoute w p mode key live => .travelRoute (w.reindex f) p mode key live
  | .delayStation run c => .delayStation (delayRun f run) c
  | .delayIdle run phase key => .delayIdle (delayRun f run) phase key
  | .delayNew run deposit => .delayNew (delayRun f run) deposit
  | .delayTail run deposit continuing => .delayTail (delayRun f run) deposit continuing
  | .tdmStation w pass mode p c => .tdmStation (w.reindex f) pass mode p c
  | .tdmRoute w pass mode p => .tdmRoute (w.reindex f) pass mode p
  | .tdnStation w pass p c => .tdnStation (w.reindex f) pass p c
  | .tdnRoute w pass p => .tdnRoute (w.reindex f) pass p

def dispatchRoot (f : Nat → Nat) (root : Dispatch.Root) : Dispatch.Root :=
  { root with selected := root.selected.reindex f, word := root.word.reindex f }

def dispatchPiece (f : Nat → Nat) : Dispatch.SourcePiece → Dispatch.SourcePiece
  | .cbpStation root phase c trace => .cbpStation (dispatchRoot f root) phase c trace
  | .cbpExtra root phase exit key =>
      .cbpExtra (dispatchRoot f root) phase (cbpExit f exit) key
  | .cbpReturn root phase exit key =>
      .cbpReturn (dispatchRoot f root) phase (cbpExit f exit) key
  | .fupStation root pass c => .fupStation (dispatchRoot f root) pass c
  | .fupPrefix root pass => .fupPrefix (dispatchRoot f root) pass
  | .fupSegment root pass segment => .fupSegment (dispatchRoot f root) pass segment
  | .fupHead root pass => .fupHead (dispatchRoot f root) pass
  | .fanStation root c => .fanStation (dispatchRoot f root) c
  | .fanReset root live => .fanReset (dispatchRoot f root) live
  | .fanHead root live => .fanHead (dispatchRoot f root) live
  | .fanGate root live bay => .fanGate (dispatchRoot f root) live bay

/-- PRE transport admits a different prospective OUT row only while the
actual choice remains unbound and every already seen whole source atom is
identical. This is metadata refinement at the SAME occurrence index. -/
def PendingOutgoing (f : Nat → Nat) (before after : Occurrence) : Prop :=
  match before.source,after.source with
  | .outStation w d p c old,.outStation w' d' p' c' next =>
      w' = w.reindex f ∧ d' = d ∧ p' = p ∧ c'.val = c.val ∧
      old.state = next.state ∧ old.writtenPrefix = next.writtenPrefix ∧
      before.choice = none ∧ after.choice = none ∧
      (before.source.moves before.frame.turn).take (before.index.val+1) =
        (after.source.moves after.frame.turn).take (after.index.val+1)
  | _,_ => False

def Outgoing (f : Nat → Nat) (before after : Occurrence) : Prop :=
  after.ref = before.ref.reindex f ∧ after.parent = before.parent.reindex f ∧
  after.frame = before.frame ∧ after.index.val = before.index.val ∧
  ((after.source = outgoingPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f)) ∨
    PendingOutgoing f before after)

/-- The corresponding PRE refinement for AL/PA CBP source stations. A
post-choice record instead keeps its complete reindexed source row/ref. -/
def PendingDispatch (f : Nat → Nat) (before after : Dispatch.Occurrence) : Prop :=
  match before.source,after.source with
  | .cbpStation root phase c old,.cbpStation root' phase' c' next =>
      root' = dispatchRoot f root ∧ phase'.val = phase.val ∧ c'.val = c.val ∧
      old.state = next.state ∧ old.writtenPrefix = next.writtenPrefix ∧
      before.choice = none ∧ after.choice = none ∧
      before.source.moves.take (before.index.val+1) =
        after.source.moves.take (after.index.val+1)
  | _,_ => False

def Dispatching (f : Nat → Nat) (before after : Dispatch.Occurrence) : Prop :=
  after.ref = before.ref.reindex f ∧ after.parent = before.parent.reindex f ∧
  after.index.val = before.index.val ∧
  ((after.source = dispatchPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f)) ∨
    PendingDispatch f before after)

/-- Receiver data retain the same anchored source job under rank
transport. The native delivered fields and affine source parameters stay fixed. -/
def receiverContext (f : Nat → Nat) {code : CanonicalTargetCode 2}
    (context : ReceiverContext code) : ReceiverContext code :=
  { context with
    original := context.original.reindex f
    gate := context.gate.reindex f
    head := context.head.reindex f }

/-- Constructor and source indices distinguish roles without inspecting
any stock, state catalog or future continuation. -/
def receiverIndex {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → Nat × Nat × Nat
  | .q6 c i => (0,c.val,i.val)
  | .chain i => (1,0,i.val)
  | .probe row i => (2,row.val,i.val)
  | .reset row i => (3,row.val,i.val)
  | .apex i => (4,0,i.val)
  | .claim => (5,0,0)
  | .ret i => (6,0,i.val)
  | .cd i => (7,0,i.val)

def Selecting (f : Nat → Nat) (before after : SelectStationRole)
    (oldChoice newChoice : Option EntryRef) : Prop :=
  after.word = before.word.reindex f ∧ after.side = before.side ∧ after.odd = before.odd ∧
  after.frame = before.frame ∧ after.column.val = before.column.val ∧
  after.slot.val = before.slot.val ∧ after.trace.state = before.trace.state ∧
  after.trace.writtenPrefix = before.trace.writtenPrefix ∧
  match oldChoice with
  | none => newChoice = none ∧ before.sourcePrefix = after.sourcePrefix
  | some ref => newChoice = some (ref.reindex f) ∧ after.trace.row = before.trace.row

def Returning (f : Nat → Nat) (before after : SelectReturnRole) : Prop :=
  after.word = before.word.reindex f ∧ after.side = before.side ∧ after.odd = before.odd ∧
  after.frame = before.frame ∧ after.extra = before.extra ∧ after.index.val = before.index.val ∧
  after.exit.column.val = before.exit.column.val ∧ after.exit.key = before.exit.key ∧
  after.exit.trace.state = before.exit.trace.state ∧
  after.exit.trace.writtenPrefix = before.exit.trace.writtenPrefix ∧
  after.exit.trace.row = before.exit.trace.row

/-- The fixed metadata-preservation relation for the authenticated sum.
Only unbound CBP presentations may refine; actual words, seen atoms,
control/prefix data and every bound choice are preserved under rank transport. -/
def Source (f : Nat → Nat) {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} :
    AuthSource code hcode hseed → AuthSource code hcode hseed → Prop
  | .receiver context role,.receiver nextContext nextRole =>
      nextContext = receiverContext f context ∧ receiverIndex nextRole = receiverIndex role
  | .selectStation before choice,.selectStation after nextChoice =>
      Selecting f before after choice nextChoice
  | .selectReturn before choice,.selectReturn after nextChoice =>
      Returning f before after ∧ nextChoice = choice.reindex f
  | .dispatch before,.dispatch after => Dispatching f before after
  | .outgoing before,.outgoing after => Outgoing f before after
  | _,_ => False

end SourceTransport

#print axioms SelectColumn
#print axioms SelectStationRole
#print axioms SelectStationRole.station
#print axioms SelectStationRole.localPosition
#print axioms SelectStationRole.position
#print axioms SelectStationRole.tile
#print axioms SelectStationRole.predecessorPosition
#print axioms SelectStationRole.inputFace
#print axioms SelectStationRole.choiceReached
#print axioms SelectStationRole.sourcePrefix
#print axioms SelectStationRole.ChoiceBinding
#print axioms SelectStationRole.PendingRefinement
#print axioms SelectRegistration
#check @SelectStationRole.ChoiceBinding
#check @SelectRegistration
#print axioms SelectReturnRole
#print axioms SelectReturnRole.moves
#print axioms SelectReturnRole.localMove
#print axioms SelectReturnRole.position
#print axioms SelectReturnRole.tile
#print axioms SelectReturnRole.predecessorLocal
#print axioms SelectReturnRole.predecessorPosition
#print axioms SelectReturnRole.inputFace
#print axioms SelectReturnRegistration
#print axioms SelectStationEdge
#print axioms SelectStationToReturn
#print axioms SelectReturnEdge
#print axioms SelectChoiceStep
#check @SelectReturnRegistration
#check @SelectStationEdge
#print axioms nativeSeedInput
#print axioms seedQ6GatePosition
#print axioms seedQ6FirstFrame
#print axioms seedQ6Word
#print axioms seedQ6Receiver
#print axioms seedQ6Reader
#print axioms SeedQ6Anchor
#check @SeedQ6Anchor
#print axioms q6Run
#print axioms q6Run_append
#print axioms q6Run_sourceState
#print axioms q6SourcePiece
#print axioms q6StateBefore
#print axioms Q6BitSource
#print axioms Q6BitSource.localNode
#print axioms Q6BitSource.stationOrigin
#print axioms Q6BitSource.passPosition
#print axioms Q6BitSource.writtenBefore
#print axioms Q6BitSource.WithinPiece
#print axioms Q6BitSource.localNode_mem
#check @Q6BitSource.localNode
#print axioms Q6DoneWord
#print axioms q6LowerPhase
#print axioms Q6ResetRole
#print axioms q6RoutePoint
#print axioms Q6ResetRole.localPosition
#print axioms q6ResetSerial
#print axioms Q6ResetRole.localTile
#print axioms Q6ResetNext
#print axioms Q6PeriodicRole
#print axioms Q6PeriodicRole.sourceRole
#print axioms Q6PeriodicRole.localTile
#print axioms q6FirstX
#print axioms q6Driver_origin
#print axioms q6FirstX_eq_origin
#print axioms Q6PeriodicRole.localPosition
#print axioms Q6PeriodicNext
#check @Q6ResetNext
#check @Q6PeriodicNext
#print axioms selectCommitSlots
#print axioms selectCommit_slot
#print axioms SelectCommitOccurrence
#print axioms SelectCommitOccurrence.installed
#print axioms SelectCommitOccurrence.names
#print axioms SelectCommitOccurrence.upward
#check @SelectCommitOccurrence.installed
#check @SelectCommitOccurrence.names
#check @SelectCommitOccurrence.upward
#print axioms receiverC
#print axioms receiverM
#print axioms receiverHeight
#print axioms receiverProbe
#print axioms ReceiverContext
#print axioms ReceiverContext.C
#print axioms ReceiverContext.M
#print axioms ReceiverContext.height
#print axioms ReceiverContext.retWidth
#print axioms ReceiverContext.cdWidth
#print axioms ReceiverContext.place
#print axioms ReceiverContext.turn
#print axioms ReceiverContext.firstFrame
#print axioms ReceiverContext.gatePosition
#print axioms ReceiverContext.headPosition
#print axioms ReceiverContext.workingWord
#print axioms ReceiverContext.selectWord
#print axioms ReceiverContext.q6Moves
#print axioms ReceiverContext.chainMoves
#print axioms ReceiverContext.probeWord
#print axioms ReceiverContext.probeMoves
#print axioms ReceiverContext.resetMoves
#print axioms ReceiverContext.centre
#print axioms ReceiverContext.retFrame
#print axioms ReceiverContext.apexMove
#print axioms ReceiverContext.claimTile
#print axioms ReceiverContext.retMoves
#print axioms ReceiverContext.cdPlace
#print axioms ReceiverContext.cdMoves
#print axioms ReceiverContext.selectSide
#print axioms ReceiverContext.selectFrame
#print axioms ReceiverRole
#print axioms ReceiverRole.move
#check @ReceiverContext.retFrame
#check @ReceiverContext.cdMoves
#check @ReceiverRole.move
#print axioms ReceiverEdge
#print axioms AuthSource
#print axioms AuthSource.move
#print axioms AuthSource.owner
#print axioms AuthSource.word
#print axioms AuthSource.ChoiceBound
#print axioms AuthSource.receiverHeadTile
#print axioms AuthSource.RootBound
#print axioms AuthSource.DeclaredParent
#print axioms AuthSource.Initial
#print axioms AuthSourceEdge
#print axioms RawSkeleton
#print axioms AuthRegistration
#print axioms SelectStationRole.IsTake
#print axioms SelectedRootBinding
#print axioms AuthenticatedAncestry
#print axioms DecoderRootOwnership
#print axioms SourceTransport.delayRun
#print axioms SourceTransport.outExit
#print axioms SourceTransport.cbpExit
#print axioms SourceTransport.outgoingPiece
#print axioms SourceTransport.dispatchRoot
#print axioms SourceTransport.dispatchPiece
#print axioms SourceTransport.PendingOutgoing
#print axioms SourceTransport.Outgoing
#print axioms SourceTransport.PendingDispatch
#print axioms SourceTransport.Dispatching
#print axioms SourceTransport.receiverContext
#print axioms SourceTransport.receiverIndex
#print axioms SourceTransport.Selecting
#print axioms SourceTransport.Returning
#print axioms SourceTransport.Source

end
end Tile.Section4.Round3.R5StarSource
