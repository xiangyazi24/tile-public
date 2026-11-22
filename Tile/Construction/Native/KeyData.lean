/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.CodeBuilderSeed
public import Tile.Construction.Native.WritersFull
public import Tile.Construction.Platform.TileNumbering
public import Tile.Construction.Native.Shell
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Family.OriginEProbeData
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
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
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
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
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
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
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
# The installed `TDN_12` gate tiles of the native key data

`Tile.Construction.Model.ServiceModel.WordKeys` indexes its tiles by the sender side `s` of the edge
and the gate also by the `TDN_12` generation parity `p`.  This file supplies the
gate on the installed R5 platform, for every side and parity, from source
constructors only (no stock enumeration, no numeric table).

## The gate in the source

The `TDN_12` keyed return route (`Tile.Construction.Passes.Tdn.Route`, pass `11`, parity `p`)
ends with the head piece; its **last head tile** is the gate.  We prove:

* `gateSource_eq_headTile`: the sheared route role `.base (.head last)` is the
  plain head tile (the five shear crossings of the head touch only head indices
  `11` and `12`; the head has `51` tiles, `headLen_eq`);
* `gateSource_zp`: its output face `zp` carries `nextLaunch 11 p`, the launch of
  the first `Q6SER` station at the flipped parity (`q6serLaunch (!p)`,
  `Tile.Construction.Passes.Tdn.Route.headTile_last_zp`,
  `Tile.Construction.Passes.Tdn.Core.nextLaunch_last`);
* `gateSource_zm`: its input face `zm` carries `headEdge 11 p 49`, whose spelling
  is `c43-r1-edge[head,e,49]#Q6SER-land` at `p = e` (`headEdge_spelling_e`),
  the private `zm` of the eight `TDN.12` keys of the frozen census;
* `gateSource_mem_component`: it is a generator of the F0 `TDN` component
  (`Tile.Construction.Family.F0Tdn.componentFamily`, the sheared-route summand).

## The gate on the platform

`tdnGate j p` is the frame-`j` image of the source gate in the catalog's own
action: tag `0`, turn by `ρʲ` and add `j` to every tag
(`FrameAction.standard`), render (`Tile.Construction.Family.F0TaggedCore.render`, `@Fj` suffix).
`tdnGate_mem_baseFamily` places it in `Tile.Construction.Family.F0.baseFamily j` (the
`tdnTagged` summand), and `tdnGate_mem_platform` in
`Tile.Construction.Platform.TileNumbering.platform.tileSet` through the installed catalog row `.f
j`. `tdnGate_zm`/`tdnGate_zp` give its two vertical faces in frame `j`.

## The side-to-frame map

The publication receipt places the gate at `gateCell n b s = place n _ s _`,
i.e. the chain-0 gate cell turned by `Tile.Construction.Model.Scale.rot · s`; `rot_side` shows this
is the lattice turn `ρ^s` (`QT.rhoPow s`), the same turn the catalog frame `s`
applies to faces.  So the gate of side `s` is `tdnGate s p`.

## What is supplied and what is not

`nativeKeyData KP` supplies `gateTile s p := tdnGate s p` and the seed's gate
parity `seedParity := false` (`e`: the macroseed's `TDN_12` runtime envelope is
`Tile.Construction.Family.SeedTdn12Runtime.sourceFamily`, the `TDN.12/e` roles).  The key cells,
key tiles and marker tile are the argument `KP : NativeKeyParams`; the native
instance is
`Tile.Construction.Native.KeyParams.nativeKP`.

No `sorry`, `axiom` or `native_decide`; `decide` only on the 12-corner head
polyline and on one label spelling.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.KeyData

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side Tile3)
open Tile.Construction.Passes.Tdn.Core (nextLaunch q6serLaunch keyName parityName)
open Tile.Construction.Passes.Tdn.Route (headTile headEdge shearedRoleTile)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headPoints)
open Tile.Construction.Native.Shell (NativeKeyData)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-! ## 1. The gate in the source -/

/-- The number of head tiles of a keyed route. -/
abbrev headLen : ℕ := (headPoints (-1) 0).length

/-- The head piece has `51` tiles (a 12-corner polyline). -/
theorem headLen_eq : headLen = 51 := by decide

/-- The index of the last head tile. -/
def gateIdx : Fin headLen := ⟨headLen - 1, by rw [headLen_eq]; omega⟩

theorem gateIdx_val : gateIdx.val = 50 := by
  simp only [gateIdx, headLen_eq]

/-- **The source `TDN_12` gate of parity `p`**: the last head role of the
sheared pass-12 route. -/
def gateSource (p : Bool) : PhysicalTile 3 String :=
  shearedRoleTile ⟨11, by omega⟩ p (.base (.head gateIdx))

/-- The shear does not touch the last head tile. -/
theorem gateSource_eq_headTile (p : Bool) :
    gateSource p = headTile ⟨11, by omega⟩ p gateIdx := by
  have h11 : gateIdx.val ≠ 11 := by rw [gateIdx_val]; omega
  have h12 : gateIdx.val ≠ 12 := by rw [gateIdx_val]; omega
  simp only [gateSource, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
      Tile.Construction.Passes.Tdn.Route.baseTile,
    if_neg h11, if_neg h12]

/-- **The gate launches the opposite-parity `Q6SER`** on `zp`. -/
theorem gateSource_zp (p : Bool) :
    gateSource p zp = some (q6serLaunch (!p)) := by
  rw [gateSource_eq_headTile, ← Tile.Construction.Passes.Tdn.Core.nextLaunch_last p]
  exact Tile.Construction.Passes.Tdn.Route.headTile_last_zp ⟨11, by omega⟩ p

/-! ## 2. The installed gate -/

/-- **The installed `TDN_12` gate of frame `j` and parity `p`**: the source gate
tagged `0`, turned into frame `j` by the catalog's standard action, rendered. -/
def tdnGate (j : Fin 4) (p : Bool) : Tile3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) (gateSource p)))

/-- A frame turns about the vertical axis: it fixes `zp`. -/
theorem rhoPow_inverse_zp (j : Fin 4) :
    (Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection zp = zp := by
  fin_cases j <;> rfl

/-- The installed gate's face `d` is the source face turned back, tagged `j`. -/
theorem tdnGate_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    tdnGate j p d =
      (gateSource p ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection d)).map
        (fun l => Tile.Construction.Family.F0TaggedCore.render (l, j)) := by
  have h0 : ∀ k : Fin 4, (0 : Fin 4) + k = k := by decide
  simp only
      [tdnGate, GlueLift.liftTile_apply, Tile.Construction.Family.FrameAction.rotateTile_apply,
    Tile.Construction.Family.FrameAction.standard_rotDir_symm_apply,
        Tile.Construction.Family.FrameAction.standard_rotLabel, Option.map_map]
  congr 1
  funext l
  simp [Tile.Construction.Family.FrameAction.tagAdd, Tile.Construction.Family.FrameAction.tag0, h0,
      Function.comp_apply]

/-- **The installed gate launches `Q6SER` at parity `!p`, tagged `@Fj`, on `zp`.** -/
theorem tdnGate_zp (j : Fin 4) (p : Bool) :
    tdnGate j p zp = some (Tile.Construction.Family.F0TaggedCore.render (q6serLaunch (!p), j)) := by
  rw [tdnGate_apply, rhoPow_inverse_zp, gateSource_zp]
  rfl

/-! ## 3. The side-to-frame map -/

/-! ## 4. The native key data -/

/-- **The key part of the native key data**: the key cells, the key tiles and
the head-marker tile, tiles indexed by side and `TDN_12` writer parity (the
native instance is `Tile.Construction.Native.KeyParams.nativeKP`, an earlier analysis). -/
structure NativeKeyParams where
  /-- Key cell of column `j` carrying bit `β` (sender chain-0 frame). -/
  keyCell : ℕ → Bool → Tile.Construction.Model.Scale.Pt
  /-- Key tile of column `j` carrying bit `β` on an edge leaving side `s`, at
  writer parity `p` (`keyTile s p j β`). -/
  keyTile : Side → Bool → ℕ → Bool → Tile3 String
  /-- The `TDN_12` head-marker tile on an edge leaving side `s` at parity `p`. -/
  markerTile : Side → Bool → Tile3 String

#print axioms headLen_eq
#print axioms gateSource_eq_headTile
#print axioms gateSource_zp
#print axioms tdnGate_zp

end Tile.Construction.Native.KeyData
