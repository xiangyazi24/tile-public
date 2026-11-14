/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeLN

@[expose] public section


/-!
# Actual odd seal suffix and the Q6SER LN boundary

Source: `probe6_serializer_launch.py:35-62` gives cap/west/head geometry;
`q6ser_direct_odd_stock.py:42-66` applies the odd namespace and retains the
even PROBE6 head launch; `z10b_private_drop_replay.py:68-87` drops cap roles
0..13 and replaces retained role14's zp by blank and xp by direct-return-to-q0.
The cap here is that retained, patched suffix, not the original whole cap.
Serial outgoing/final faces take priority over the incoming face, matching
`c43_r1_restart_concrete.serial_tiles` dictionary updates.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralSealLN
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling Q6StructuralStationRoute
open Q6StructuralNativeReturn (Pt toward)
open Q6StructuralGuide (polyline)

set_option backward.isDefEq.respectTransparency false in
inductive Phase where
  | cap | west | head
  deriving DecidableEq, Fintype

def phaseName : Phase → String
  | .cap => "cap" | .west => "west" | .head => "head"

/-- Exact source polyline points, before the cap suffix is selected. -/
def points : Phase → List Pt
  | .cap => polyline [(31,-15,14),(31,-15,-3),(32,-15,-3),(32,0,-3),
      (32,0,1),(32,1,1),(31,1,1),(31,0,1),(31,-1,1),(31,-1,-3),
      (-2,-1,-3),(-2,1,-3)]
  | .west => polyline [(-2,1,-1),(-2,2,-1),(-2,2,0),(-1,2,0),(-1,2,-2),
      (-3,2,-2),(-3,2,-3),(-34,2,-3),(-34,1,-3)]
  | .head => polyline [(-3,1,-2),(-3,0,-2),(-1,0,-2),(-1,0,0),(-1,1,0)]

inductive Port where
  | edge (phase : Phase) (i : Nat)
  | forkIn | continuePort | stopPort | originalReset | directReturn | launch
  deriving DecidableEq

def oddNamespace (s : String) : String := "c43-r1-Q6SEAL-odd[" ++ s ++ "]"

/-- The two external seams remain outside the odd seal namespace. -/
def spell : Port → String
  | .edge p i => oddNamespace ("c43-r1-edge[Q6SEAL," ++ phaseName p ++ "," ++ toString i ++ "]")
  | .forkIn => oddNamespace "c43-r1-Q6SEAL[fork-in]"
  | .continuePort => oddNamespace "c43-r1-Q6SEAL[continue]"
  | .stopPort => oddNamespace "c43-r1-Q6SEAL[stop]"
  | .originalReset => Q6StructuralWorkingReset.resetEntry
  | .directReturn => Q6StructuralWorkingReset.returnExit
  | .launch => Q6StructuralProbeReader.labelSpell
      (.north (.lo false .head 3))

def producer : Phase → Pt
  | .cap => (31,-16,14)
  | .west | .head => (-2,1,-2)

def firstPort : Phase → Port
  | .cap => .originalReset | .west => .continuePort | .head => .stopPort

def finalPort : Phase → Port
  | .cap | .west => .forkIn | .head => .launch

/-- Source serial tile with outgoing/final assignment priority. -/
def serialTile (p : Phase) (i : Fin (points p).length) : PhysicalTile 3 Port :=
  let here := (points p)[i.val]
  let prev := if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)
  let input := if i.val = 0 then firstPort p else .edge p (i.val-1)
  fun e =>
    if h : i.val+1 < (points p).length then
      if e = toward here ((points p)[i.val+1]'h) then some (.edge p i.val)
      else if e = toward here prev then some input else none
    else if e = zp then some (finalPort p)
    else if e = toward here prev then some input else none

/-- Only source indices at least14 are retained. -/
def capIndex (i : Fin ((points .cap).length - 14)) : Fin (points .cap).length :=
  ⟨i.val+14, by have := i.isLt; omega⟩

/-- The replay patches both faces of the first retained cap role. -/
def capTile (i : Fin ((points .cap).length - 14)) : PhysicalTile 3 Port := fun e =>
  if i.val = 0 ∧ e = zp then none
  else if i.val = 0 ∧ e = xp then some .directReturn
  else serialTile .cap (capIndex i) e

def forkTile : PhysicalTile 3 Port := fun e =>
  if e = zm then some .forkIn else if e = zp then some .continuePort
  else if e = xm then some .stopPort else none

/-- Semantic roles of the exact retained seal stock; no discarded cap prefix. -/
inductive Role where
  | cap (i : Fin ((points .cap).length - 14))
  | west (i : Fin (points .west).length)
  | head (i : Fin (points .head).length)
  | fork
  deriving DecidableEq, Fintype

opaque roleFintype : Fintype Role := inferInstance

def typedFaces : Role → PhysicalTile 3 Port
  | .cap i => capTile i
  | .west i => serialTile .west i
  | .head i => serialTile .head i
  | .fork => forkTile

def faces (r : Role) : PhysicalTile 3 String := fun e => (typedFaces r e).map spell

def recipe : Q6StructuralIndex.Recipe String where
  RawIndex := Role
  finite := roleFintype
  faces := faces

def family : Family String := recipe.family

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff]
  rfl

private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

private theorem q6_north_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

private theorem odd_char0 (l : String) :
    (oddNamespace l).toList[0]? = some 'c' := by
  change (("c43-r1-Q6SEAL-odd[" ++ l) ++ "]").toList[0]? = some 'c'
  rw [String.append_assoc,
    prefix_char 0 "c43-r1-Q6SEAL-odd[" _ (by decide)]
  decide

private theorem odd_char7 (l : String) :
    (oddNamespace l).toList[7]? = some 'Q' := by
  change (("c43-r1-Q6SEAL-odd[" ++ l) ++ "]").toList[7]? = some 'Q'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-Q6SEAL-odd[" _ (by decide)]
  decide

private theorem namespace_ne_ln (l : String) (s : State) :
    oddNamespace l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun a : String => a.toList[0]?) he
    rw [odd_char0, q6_down_first] at hc
    cases hc
  · have hc := congrArg (fun a : String => a.toList[7]?) he
    rw [odd_char7, q6_north_char7] at hc
    cases hc

/-- Every semantic seal port excludes the Q6SER LN spelling, including its
external return and actual even PROBE6 launch seams. -/
theorem port_ne_ln (p : Port) (s : State) : spell p ≠ labelSpell (lnPort s) := by
  cases p with
  | edge p i => exact namespace_ne_ln _ s
  | forkIn => exact namespace_ne_ln _ s
  | continuePort => exact namespace_ne_ln _ s
  | stopPort => exact namespace_ne_ln _ s
  | launch =>
    exact Q6StructuralProbeLN.probe_label_ne_ln (.north (.lo false .head 3)) s
  | originalReset =>
    intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) he
      have hl : (spell Port.originalReset).toList[0]? = some 'c' := by decide
      rw [hl, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) he
      have hl : (spell Port.originalReset).toList[7]? = some 'r' := by decide
      rw [hl, q6_north_char7] at hc
      cases hc
  | directReturn =>
    intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) he
      have hl : (spell Port.directReturn).toList[0]? = some 'c' := by decide
      rw [hl, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) he
      have hl : (spell Port.directReturn).toList[7]? = some 'Q' := by decide
      rw [hl, q6_north_char7] at hc
      cases hc

/-- Pointwise receiver exclusion over the exact semantic seal stock image. -/
theorem seal_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨r,rfl⟩ := (mem_stock_iff t).mp ht
  intro hf
  unfold faces at hf
  cases he : typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact port_ne_ln p s hf

/-- Retained seal and launch roles preserve the concrete first-reader fibre.
Seed support and both legacy writer components remain outside this union. -/
theorem reset_return_odd_probe_seal_ln_fibre (s : State) (b : Bool) :
    ((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      Q6StructuralOddFamily.stringFamily).union Q6StructuralProbeFamily.stringFamily).union
      family).fibre xm (some (labelSpell (lnPort s))) =
        {physicalSpell (readerTile true s b .ln)} := by
  have hs : family.fibre xm (some (labelSpell (lnPort s))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hm,hf⟩ := Family.mem_fibre.mp ht
    exact seal_ln_no_receiver s xm t hm hf
  rw [Family.fibre_union, Q6StructuralProbeLN.reset_return_odd_probe_ln_fibre s b,
    hs, Finset.union_empty]

end Tile.Section4.Round3.Q6StructuralSealLN
#print axioms Tile.Section4.Round3.Q6StructuralSealLN.mem_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralSealLN.port_ne_ln
#print axioms Tile.Section4.Round3.Q6StructuralSealLN.seal_ln_no_receiver
#print axioms Tile.Section4.Round3.Q6StructuralSealLN.reset_return_odd_probe_seal_ln_fibre
