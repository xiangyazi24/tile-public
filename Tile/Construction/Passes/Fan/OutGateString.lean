/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.AllCodeSeedStockCentre
public import Tile.Construction.Seed.AllFrameStockTransport
public import Tile.Construction.Passes.Fan.String
public import Tile.Construction.Passes.Fan.OutLauncherSpelling
public import Tile.Construction.Select.Certificate
public import Tile.Construction.Select.BF1eCertificate
public import Tile.Construction.Select.BF2eCertificate
public import Tile.Construction.Select.BF3eCertificate
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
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

namespace Tile.Construction.Passes.Fan.OutGateString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.String

def installedGate (side : Fin 4) (p : Parity) (k : Bay) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (gateTile p k))

def sourceLauncher (side : Fin 4) (q : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (outerFrame side)
    (GlueLift.liftTile (labelName side) (bfLauncherTile q))

/-- The two source roles have the same actual String glue across the
vertical gate-to-LU bond, for every side, parity and bay. -/
theorem gate_launcher_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = sourceLauncher side (!p) zm := by
  simp only [installedGate, sourceLauncher, Tile.Construction.Frames.Frozen.tile_apply]
  have hp : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zp = zp := by
    fin_cases side <;> rfl
  have hm : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  rw [hp, hm]
  exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label (outerFrame side)))
    (congrArg (Option.map (labelName side)) (gate_launcher_bond p k))

#print axioms gate_launcher_string_bond

/-- The OUT first LU in the side's native BF data; the odd station uses the
source's elbowed stock, which keeps this LU tile. -/
def nativeOutLU (side : Fin 4) (q : Bool) :
    Tile.Construction.Select.Select.PTile :=
  if q then (Tile.Construction.Family.Select.oddData side).elbow.luTile 1
  else (Tile.Construction.Family.Select.evenData side).luTile 1

def taggedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 (Bool ×
    Tile.Construction.Select.Select.Label) :=
  GlueLift.liftTile (fun l => (q, l)) (nativeOutLU side q)

/-- The actual recipe-framed, source-spelled BF OUT first LU. -/
def installedOutLU (side : Fin 4) (q : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) (taggedOutLU side q))

/-- The installed OUT incoming face retains the native code before rendering. -/
theorem installedOutLU_zm_code (side : Fin 4) (q : Bool) :
    installedOutLU side q zm = some (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])))) := by
  fin_cases side <;> cases q <;> rfl

/-- The FAN launcher incoming face is the rendered shared BF launch constructor. -/
theorem sourceLauncher_zm_code (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = some (Tile.Construction.Frames.Frozen.label (outerFrame side)
      (labelName side (.bfLaunch q))) := by
  fin_cases side <;> rfl

/-- The physical FAN/OUT incoming-face question is exactly a source-renderer
correspondence: native OUT template 5/station 1 must spell the BF launch label.
All side geometry and frame suffixes cancel from this equivalence. -/
theorem launcher_zm_iff_renderer (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm ↔
      labelName side (.bfLaunch q) =
        Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])) := by
  rw [sourceLauncher_zm_code, installedOutLU_zm_code, Option.some.injEq]
  have hf : Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side = outerFrame side := by
    fin_cases side <;> rfl
  rw [hf]
  exact (Tile.Construction.Frames.Frozen.label_injective (outerFrame side)).eq_iff

/-- The source shared launcher and the actual installed OUT first LU have
exactly the same incoming String glue, with no spelling premise. -/
theorem sourceLauncher_zm (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm :=
  (launcher_zm_iff_renderer side q).2
      (Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch side q)

/-- The installed FAN gate bonds directly to the installed OUT first LU.
This closes the String spelling seam for every side, parity, and bay. -/
theorem gate_out_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = installedOutLU side (!p) zm :=
  (gate_launcher_string_bond side p k).trans (sourceLauncher_zm side (!p))

#print axioms sourceLauncher_zm
#print axioms gate_out_string_bond

#print axioms launcher_zm_iff_renderer

#print axioms installedOutLU_zm_code
#print axioms sourceLauncher_zm_code

end Tile.Construction.Passes.Fan.OutGateString
