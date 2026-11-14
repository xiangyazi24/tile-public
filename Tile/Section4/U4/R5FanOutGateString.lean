/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AllCodeSeedStockCentre
public import Tile.Section4.U4.R5SeedAllFrameStockBridge
public import Tile.Section4.U4.FanString
public import Tile.Section4.U4.FanOutLauncherSpelling
public import Tile.Section4.Round3.PassDriverBFCertificate
public import Tile.Section4.Round3.PassDriverBF1eCertificate
public import Tile.Section4.Round3.PassDriverBF2eCertificate
public import Tile.Section4.Round3.PassDriverBF3eCertificate
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Data.Option.Basic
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
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
The source FAN gate and its shared BF launcher have an exact String glue
handoff after side spelling and outer-frame rotation. The gate is a tile in
the installed FAN family; the shared launcher's incoming face is identified
with the installed SELECT/OUT LU through its source renderer.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5FanOutGateString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open FanStructuralCore FanStructuralRouteRoles FanStructuralStation FanString

def installedGate (side : Fin 4) (p : Parity) (k : Bay) : PhysicalTile 3 String :=
  FrozenFrames.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (gateTile p k))

def sourceLauncher (side : Fin 4) (q : Parity) : PhysicalTile 3 String :=
  FrozenFrames.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (bfLauncherTile q))

/-- The two source roles have the same actual String glue across the
vertical gate-to-LU bond, for every side, parity and bay. -/
theorem gate_launcher_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = sourceLauncher side (!p) zm := by
  simp only [installedGate, sourceLauncher, FrozenFrames.tile_apply]
  have hp : (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow (outerFrame side).val)).symm zp = zp := by
    fin_cases side <;> rfl
  have hm : (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow (outerFrame side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  rw [hp, hm]
  exact congrArg (Option.map (FrozenFrames.label (outerFrame side)))
    (congrArg (Option.map (labelName side)) (gate_launcher_bond p k))

/-- A small source-family certificate for the installed gate. -/
theorem installedGate_family (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k ∈ (FanString.family side).stock := by
  apply (FanString.mem_family_iff side _).2
  refine ⟨GlueLift.liftTile (labelName side) (gateTile p k), ?_, rfl⟩
  apply (FanString.mem_sourceFamily_iff side _).2
  refine ⟨gateTile p k, ?_, rfl⟩
  change gateTile p k ∈ (stationFamily.union routeRoleFamily).stock
  rw [Family.stock_union]
  exact Finset.mem_union.mpr (Or.inr
    (show roleTile p (.gate k) ∈ routeRoleFamily.stock from
      Family.gen_mem_stock routeRoleFamily (p, .gate k)))

/-- Deleted fork keys have no downward port; this face separates them from
both the installed FAN gate and the OUT first LU. -/
private theorem oldKey_zm_none (s : Fin 4) (q : Bool) :
    P5ForkReplacementDesign.oldKey s q zm = none := by
  fin_cases s <;> cases q <;> rfl

private theorem installedGate_zm_isSome (side : Fin 4) (p : Parity) (k : Bay) :
    (installedGate side p k zm).isSome = true := by
  fin_cases side <;> cases p <;> fin_cases k <;> rfl

/-- The gate survives the physical six-key replacement, as its downward
port is occupied and every deleted key has a blank downward port. -/
private theorem installedGate_not_delete6 (side : Fin 4) (p : Parity) (k : Bay) :
    ¬ P5ForkReplacementDesign.Delete6 (installedGate side p k) := by
  rintro ⟨s, q, _, he⟩
  have hblank : installedGate side p k zm = none :=
    (congrFun he zm).trans (oldKey_zm_none s q)
  have h := congrArg Option.isSome hblank
  rw [installedGate_zm_isSome] at h
  cases h


#print axioms gate_launcher_string_bond
#print axioms installedGate_family
private theorem evenData_wf (side : Fin 4) : (FamilySelect.evenData side).WF := by
  fin_cases side
  · exact Tile.Section4.Round3.PassDriverSelect.BF.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF1e.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF2e.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF3e.data_wf

private theorem oddData_wf (side : Fin 4) : (FamilySelect.oddData side).WF := by
  fin_cases side
  · exact Tile.Section4.Round3.PassDriverSelect.BF0o.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF1o.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF2o.data_wf
  · exact Tile.Section4.Round3.PassDriverSelect.BF3o.data_wf

private theorem odd_elbow_lu_head (side : Fin 4) :
    ((FamilySelect.oddData side).elbow.slots false
      ((FamilySelect.oddData side).pick 1 false false).1).head? =
        some (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 1,
          (FamilySelect.oddData side).luKind,
          Tile.Section4.Round3.PassDriverSelect.Mode.plain) := by
  fin_cases side <;> decide +kernel

theorem odd_elbow_lu_mem (side : Fin 4) :
    (FamilySelect.oddData side).elbow.luTile 1 ∈
      (FamilySelect.oddData side).elbow.stock := by
  let D := FamilySelect.oddData side
  let r := D.rowOf 1 false false
  have hw : D.WF := oddData_wf side
  have hn : 1 < D.n := by fin_cases side <;> decide
  have hr : r ∈ D.elbow.rows := by
    simpa only [Tile.Section4.U4.CBPElbow.rows_elbow] using
      (hw.rowOf_mem 1 hn false false)
  have hx : ((Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 1,
      D.luKind, Tile.Section4.Round3.PassDriverSelect.Mode.plain) :
      Tile.Section4.Round3.PassDriverSelect.Slot) ∈ D.elbow.slots r.b r.bp := by
    exact List.mem_of_mem_head? (odd_elbow_lu_head side)
  have ht := D.elbow.tile_mem_stock r hr _ hx
  change D.luTile 1 ∈ D.elbow.stock
  rw [Tile.Section4.U4.CBPElbow.tile_elbow, hw.tile_lu] at ht
  change D.luTile 1 ∈ D.elbow.stock at ht
  exact ht

/-- The OUT first LU in the side's native BF data; the odd station uses the
source's elbowed stock, which keeps this LU tile. -/
def nativeOutLU (side : Fin 4) (q : Bool) :
    Tile.Section4.Round3.PassDriverSelect.PTile :=
  if q then (FamilySelect.oddData side).elbow.luTile 1
  else (FamilySelect.evenData side).luTile 1

private theorem nativeOutLU_mem (side : Fin 4) (q : Bool) :
    nativeOutLU side q ∈
      (if q then (FamilySelect.oddData side).elbow.stock
       else (FamilySelect.evenData side).stock) := by
  cases q
  · exact (evenData_wf side).luTile_mem 1 (by fin_cases side <;> decide)
  · exact odd_elbow_lu_mem side

def taggedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 (Bool ×
    Tile.Section4.Round3.PassDriverSelect.Label) :=
  GlueLift.liftTile (fun l => (q, l)) (nativeOutLU side q)

private theorem taggedOutLU_mem (side : Fin 4) (q : Bool) :
    taggedOutLU side q ∈ (CBPElbow.cbp side).stock := by
  have hn := nativeOutLU_mem side q
  have hc : taggedOutLU side q ∈
      (Tile.Section4.U4.CBPElbow.cbpFamily
        (FamilySelect.evenData side) (FamilySelect.oddData side)).stock := by
    rw [Tile.Section4.U4.CBPElbow.stock_cbpFamily]
    cases q
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨nativeOutLU side false, hn, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨nativeOutLU side true, hn, rfl⟩))
  rw [FamilySelect.cbp_data]
  exact hc

/-- The actual recipe-framed, source-spelled BF OUT first LU. -/
def installedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (GlueLift.liftTile (FamilySelectSpelling.spell side) (taggedOutLU side q))

/-- A small physical-family certificate for the actual OUT first LU. -/
theorem installedOutLU_family (side : Fin 4) (q : Bool) :
    installedOutLU side q ∈ (FamilySelect.physicalFamily side).stock := by
  apply FrozenFrames.mem_stock_image
  change GlueLift.liftTile (FamilySelectSpelling.spell side) (taggedOutLU side q) ∈
    (FamilySelect.stringFamily side).stock
  rw [FamilySelect.stringFamily, Family.stock_union]
  apply Finset.mem_union.mpr
  left
  rw [FamilySelect.stationStringFamily, Family.stock_lift]
  exact Finset.mem_image.mpr ⟨taggedOutLU side q, taggedOutLU_mem side q, rfl⟩

private theorem installedOutLU_zm_isSome (side : Fin 4) (q : Bool) :
    (installedOutLU side q zm).isSome = true := by
  fin_cases side <;> cases q <;> rfl

/-- The OUT first LU survives the physical six-key replacement by its
occupied downward port. -/
private theorem installedOutLU_not_delete6 (side : Fin 4) (q : Bool) :
    ¬ P5ForkReplacementDesign.Delete6 (installedOutLU side q) := by
  rintro ⟨s, p, _, he⟩
  have hblank : installedOutLU side q zm = none :=
    (congrFun he zm).trans (oldKey_zm_none s p)
  have h := congrArg Option.isSome hblank
  rw [installedOutLU_zm_isSome] at h
  cases h


#print axioms installedOutLU_family
#print axioms odd_elbow_lu_mem

/-- The incoming OUT LU code is template 5 at source station 1 on every side. -/
theorem nativeOutLU_zm (side : Fin 4) (q : Bool) :
    nativeOutLU side q zm = some (5, [1]) := by
  fin_cases side <;> cases q <;> rfl

/-- The installed OUT incoming face retains the native code before rendering. -/
theorem installedOutLU_zm_code (side : Fin 4) (q : Bool) :
    installedOutLU side q zm = some (FrozenFrames.label
      (CBPElbow.cbpFrameIndex side)
      (FamilySelectSpelling.spell side (q, (5, [1])))) := by
  fin_cases side <;> cases q <;> rfl

/-- The FAN launcher incoming face is the rendered shared BF launch constructor. -/
theorem sourceLauncher_zm_code (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = some (FrozenFrames.label (outerFrame side)
      (labelName side (.bfLaunch q))) := by
  fin_cases side <;> rfl

/-- The physical FAN/OUT incoming-face question is exactly a source-renderer
correspondence: native OUT template 5/station 1 must spell the BF launch label.
All side geometry and frame suffixes cancel from this equivalence. -/
theorem launcher_zm_iff_renderer (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm ↔
      labelName side (.bfLaunch q) =
        FamilySelectSpelling.spell side (q, (5, [1])) := by
  rw [sourceLauncher_zm_code, installedOutLU_zm_code, Option.some.injEq]
  have hf : CBPElbow.cbpFrameIndex side = outerFrame side := by
    fin_cases side <;> rfl
  rw [hf]
  exact (FrozenFrames.label_injective (outerFrame side)).eq_iff

/-- The source shared launcher and the actual installed OUT first LU have
exactly the same incoming String glue, with no spelling premise. -/
theorem sourceLauncher_zm (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm :=
  (launcher_zm_iff_renderer side q).2 (FanOutLauncherSpelling.labelName_launch side q)

/-- The installed FAN gate bonds directly to the installed OUT first LU.
This closes the String spelling seam for every side, parity, and bay. -/
theorem gate_out_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = installedOutLU side (!p) zm :=
  (gate_launcher_string_bond side p k).trans (sourceLauncher_zm side (!p))

#print axioms sourceLauncher_zm
#print axioms gate_out_string_bond

#print axioms launcher_zm_iff_renderer

#print axioms nativeOutLU_zm
#print axioms installedOutLU_zm_code
#print axioms sourceLauncher_zm_code

end Tile.Section4.U4.R5FanOutGateString
