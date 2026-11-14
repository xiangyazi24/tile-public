/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5LabelOwnershipCore
public import Tile.Section4.U4.FrozenFrames
public import Tile.Section4.U4.SourceSpell
public import Tile.Section4.Round3.Q6StructuralProbeState
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-! Source-primary RACE55 roles and ports, reconstructed in the transport plan
Path bounds and bends come from the native geometric constructors. No generated
row, numeric label dictionary, stock equality or cardinality enters this module.
The legacy full-stock K3 provenance obligation is separate. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Race55Source
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3

def xp : Direction 3 := ⟨0, .positive⟩
def xm : Direction 3 := ⟨0, .negative⟩
def yp : Direction 3 := ⟨1, .positive⟩
def ym : Direction 3 := ⟨1, .negative⟩
def zp : Direction 3 := ⟨2, .positive⟩
def zm : Direction 3 := ⟨2, .negative⟩

inductive Role where
  | fork (parity : Bool) | apex (parity : Bool) (k : Fin 55)
  | claim | start (k : Fin 92) | ain0
  deriving DecidableEq, Fintype
inductive BaseLabel where
  | guideFork (parity : Bool) | resetTerminal (parity : Bool)
  | launchNorth (parity : Bool) | apexEdge (parity : Bool) (k : Fin 54)
  | centre | climb | startEdge (k : Fin 91) | aEntry | ainEdge0
  deriving DecidableEq, Fintype

/-- Incoming/outgoing directions of the two serial geometric routes. -/
def aIn (k : Fin 55) : Direction 3 :=
  if k.val = 0 then ym else if k.val ≤ 18 then xm else ym
def aOut (k : Fin 55) : Direction 3 := if k.val < 18 then xp else yp
def sIn (k : Fin 92) : Direction 3 :=
  if k.val < 12 then zm else if k.val ≤ 42 then yp else xp
def sOut (k : Fin 92) : Direction 3 :=
  if k.val < 11 then zp else if k.val < 42 then ym else xm

def aInLabel (p : Bool) (k : Fin 55) : BaseLabel :=
  if h : k.val = 0 then .resetTerminal p
  else .apexEdge p ⟨k.val - 1, by omega⟩
def aOutLabel (p : Bool) (k : Fin 55) : BaseLabel :=
  if h : k.val = 54 then .centre else .apexEdge p ⟨k.val, by omega⟩
def sInLabel (k : Fin 92) : BaseLabel :=
  if h : k.val = 0 then .climb else .startEdge ⟨k.val - 1, by omega⟩
def sOutLabel (k : Fin 92) : BaseLabel :=
  if h : k.val = 91 then .aEntry else .startEdge ⟨k.val, by omega⟩

/-- Independent source port relation, indexed by semantic role and direction. -/
inductive Port : Role → Direction 3 → BaseLabel → Prop where
  | forkGuide (p) : Port (.fork p) xm (.guideFork p)
  | forkReset (p) : Port (.fork p) yp (.resetTerminal p)
  | forkLaunch (p) : Port (.fork p) zp (.launchNorth p)
  | apexIn (p k) : Port (.apex p k) (aIn k) (aInLabel p k)
  | apexOut (p k) : Port (.apex p k) (aOut k) (aOutLabel p k)
  | claimIn : Port .claim ym .centre
  | claimOut : Port .claim zp .climb
  | startIn (k) : Port (.start k) (sIn k) (sInLabel k)
  | startOut (k) : Port (.start k) (sOut k) (sOutLabel k)
  | ainIn : Port .ain0 xp .aEntry
  | ainOut : Port .ain0 xm .ainEdge0

/-- Serial route tile; the geometry proves the two directions distinct. -/
def serial (di do_ : Direction 3) (li lo : BaseLabel) : PhysicalTile 3 BaseLabel :=
  fun d => if d = di then some li else if d = do_ then some lo else none

def nativeTile : Role → PhysicalTile 3 BaseLabel
  | .fork p => fun d => if d = xm then some (.guideFork p)
      else if d = yp then some (.resetTerminal p)
      else if d = zp then some (.launchNorth p) else none
  | .apex p k => serial (aIn k) (aOut k) (aInLabel p k) (aOutLabel p k)
  | .claim => serial ym zp .centre .climb
  | .start k => serial (sIn k) (sOut k) (sInLabel k) (sOutLabel k)
  | .ain0 => serial xp xm .aEntry .ainEdge0

private theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]
private theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

private theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)
private theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

private theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

/-- Every semantic role exposes at least one port, without a filter premise. -/
theorem native_nonblank (r : Role) : ∃ d g, nativeTile r d = some g := by
  suffices ∃ d g, Port r d g by
    obtain ⟨d,g,h⟩ := this; exact ⟨d,g,(nativeTile_some_iff r d g).mpr h⟩
  cases r with
  | fork p => exact ⟨_,_,.forkGuide p⟩
  | apex p k => exact ⟨_,_,.apexIn p k⟩
  | claim => exact ⟨_,_,.claimIn⟩
  | start k => exact ⟨_,_,.startIn k⟩
  | ain0 => exact ⟨_,_,.ainIn⟩

theorem start11_input : nativeTile (.start 11) zm = some (.startEdge 10) := rfl
theorem start11_output : nativeTile (.start 11) ym = some (.startEdge 11) := rfl
theorem start11_yp_blank : nativeTile (.start 11) yp = none := rfl
theorem ain0_output : nativeTile .ain0 xm = some .ainEdge0 := rfl

def parityName (p : Bool) : String := if p then "o" else "e"
/-- Direct constructor spellings, retaining singleton tuple syntax from walker.chain. -/
def baseSpell : BaseLabel → String
  | .guideFork p => SourceSpell.rlab "guide-fork"
      [parityName p, Q6StructuralProbeState.sourceName (.done true)]
  | .resetTerminal p => SourceSpell.rlab "reset-start" [parityName p, "terminal"]
  | .launchNorth p => SourceSpell.rlab "north"
      ["north17[base,lo[" ++ parityName p ++ "," ++ parityName p ++ ":k" ++
        Q6StructuralProbeState.sourceName (.done true) ++ ",3]]"]
  | .apexEdge p k => SourceSpell.rlab "edge"
      ["R5-apex39", parityName p, toString k.val]
  | .centre => SourceSpell.rlab "R5-centre-port" []
  | .climb => SourceSpell.rlab "win-climb" ["in"]
  | .startEdge k => SourceSpell.chain .start k.val
  | .aEntry => SourceSpell.rlab "ret" ["A", "entry"]
  | .ainEdge0 => SourceSpell.chain .ain 0

/-- The native return edge keeps the source walker's singleton tuple text. -/
theorem startEdge_zero_spelling :
    baseSpell (.startEdge 0) = "c43-r1-ret[('start',),0]" := (rfl)

/-- The one AIN edge uses the same tuple convention. -/
theorem ainEdge_zero_spelling :
    baseSpell .ainEdge0 = "c43-r1-ret[('Ain',),0]" := (rfl)

/-- The claim launch shares the unprefixed climb interface. -/
theorem climb_spelling : baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

abbrev Index := Fin 4 × Role
abbrev Label := Fin 4 × BaseLabel
abbrev rot (j : Fin 4) : Direction 3 ≃ Direction 3 :=
  FrameAction.dirPerm (QT.rhoPow j.val)
def typedTile (i : Index) : PhysicalTile 3 Label :=
  fun d => (nativeTile i.2 ((rot i.1).symm d)).map (fun g => (i.1,g))
def typedFamily : Family Label where
  Index := Index
  gen := typedTile
def spell (g : Label) : String := SourceSpell.side (baseSpell g.2) g.1

/-- Native claim launch at side zero, before the outer frozen frame. -/
theorem claim_launch_side_zero_spelling :
    spell (0, .climb) = "c43-r1-win-climb[in]#side0" := (rfl)
def stringFamily : Family String := typedFamily.lift spell
/-- Source-owned claim tile for the installed inventory/decoder route. This is
not an identification with the legacy numeric race system's claim row. -/
def claimTile (side : Fin 4) : PhysicalTile 3 String :=
  stringFamily.gen (side, .claim)
theorem claim_mem_source (side : Fin 4) : claimTile side ∈ stringFamily.stock :=
  Family.gen_mem_stock stringFamily (side, .claim)
theorem claim_face (side : Fin 4) (d : Direction 3) :
    claimTile side d =
      (nativeTile .claim ((rot side).symm d)).map (fun g => spell (side,g)) := by
  simp [claimTile, stringFamily, Family.lift, Family.map, GlueLift.liftTile_apply,
    typedFamily, typedTile, Option.map_map, Function.comp_def]

/-- Direction-sensitive role language, independent of stock or fibre membership. -/
def TypedAllows (d : Direction 3) (g : Label) : Prop :=
  ∃ r, Port r ((rot g.1).symm d) g.2
def allows0 (d : Direction 3) (s : String) : Prop :=
  ∃ g, TypedAllows d g ∧ spell g = s
def allows (j : Fin 4) (d : Direction 3) (s : String) : Prop :=
  ∃ g, TypedAllows ((rot j).symm d) g ∧ FrozenFrames.label j (spell g) = s

theorem typed_faces : typedFamily.FaceLabelsIn TypedAllows := by
  intro i d g h
  change (nativeTile i.2 ((rot i.1).symm d)).map (fun b => (i.1,b)) = some g at h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.2, (nativeTile_some_iff _ _ _).mp hb⟩
theorem string_faces : stringFamily.FaceLabelsIn allows0 := by
  intro i d s h
  change (typedFamily.gen i d).map spell = some s at h
  obtain ⟨g,hg,hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g,typed_faces i d g hg,hs⟩

/-- All outer frames retain the same source-role witness and append one suffix. -/
theorem framed_faces (j : Fin 4) :
    (FrozenFrames.family j stringFamily).FaceLabelsIn (allows j) := by
  intro i d s h
  change (stringFamily.gen i ((rot j).symm d)).map (FrozenFrames.label j) = some s at h
  obtain ⟨s0,hs0,hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,hg,rfl⟩ := string_faces i _ s0 hs0
  exact ⟨g,hg,hs⟩

/-- The unframed installed leaf satisfies the frame-zero grammar. -/
theorem string_faces_zero : stringFamily.FaceLabelsIn (allows 0) := by
  intro i d s h
  apply framed_faces 0 i d s
  simpa only [FrozenFrames.family_gen_zero] using h

#print axioms nativeTile_some_iff
#print axioms native_nonblank
#print axioms startEdge_zero_spelling
#print axioms ainEdge_zero_spelling
#print axioms climb_spelling
#print axioms claim_launch_side_zero_spelling
#print axioms framed_faces
end Tile.Section4.U4.Race55Source
