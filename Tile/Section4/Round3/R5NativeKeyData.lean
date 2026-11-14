/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.Section4.U4.R5Platform
public import Tile.Section4.Round3.R5NativeShell
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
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

`R5ServiceModel.WordKeys` indexes its tiles by the sender side `s` of the edge
and the gate also by the `TDN_12` generation parity `p`.  This file supplies the
gate on the installed R5 platform, for every side and parity, from source
constructors only (no stock enumeration, no numeric table).

## The gate in the source

The `TDN_12` keyed return route (`TdnStructuralRoute`, pass `11`, parity `p`)
ends with the head piece; its **last head tile** is the gate.  We prove:

* `gateSource_eq_headTile`: the sheared route role `.base (.head last)` is the
  plain head tile (the five shear crossings of the head touch only head indices
  `11` and `12`; the head has `51` tiles, `headLen_eq`);
* `gateSource_zp`: its output face `zp` carries `nextLaunch 11 p`, the launch of
  the first `Q6SER` station at the flipped parity (`q6serLaunch (!p)`,
  `TdnStructuralRoute.headTile_last_zp`, `TdnStructuralCore.nextLaunch_last`);
* `gateSource_zm`: its input face `zm` carries `headEdge 11 p 49`, whose spelling
  is `c43-r1-edge[head,e,49]#Q6SER-land` at `p = e` (`headEdge_spelling_e`),
  the private `zm` of the eight `TDN.12` keys of the frozen census;
* `gateSource_mem_component`: it is a generator of the F0 `TDN` component
  (`FamilyF0TdnStructural.componentFamily`, the sheared-route summand).

## The gate on the platform

`tdnGate j p` is the frame-`j` image of the source gate in the catalog's own
action: tag `0`, turn by `ρʲ` and add `j` to every tag
(`FrameAction.standard`), render (`FamilyF0TaggedCore.render`, `@Fj` suffix).
`tdnGate_mem_baseFamily` places it in `FamilyF0Structural.baseFamily j` (the
`tdnTagged` summand), and `tdnGate_mem_platform` in
`R5Platform.platform.tileSet` through the installed catalog row `.f j`.
`tdnGate_zm`/`tdnGate_zp` give its two vertical faces in frame `j`.

## The side-to-frame map

The publication receipt places the gate at `gateCell n b s = place n _ s _`,
i.e. the chain-0 gate cell turned by `ScaleR5.rot · s`; `rot_side` shows this is
the lattice turn `ρ^s` (`QT.rhoPow s`), the same turn the catalog frame `s`
applies to faces.  So the gate of side `s` is `tdnGate s p`.

## What is supplied and what is not

`nativeKeyData KP` supplies `gateTile s p := tdnGate s p` and the seed's gate
parity `seedParity := false` (`e`: the macroseed's `TDN_12` runtime envelope is
`FamilySeedTdn12Runtime.sourceFamily`, the `TDN.12/e` roles).  The key cells,
key tiles and marker tile are the argument `KP : NativeKeyParams`; the native
instance is
`R5NativeKeyParams.nativeKP`.

No `sorry`, `axiom` or `native_decide`; `decide` only on the 12-corner head
polyline and on one label spelling.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeKeyData

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side Tile3)
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (nextLaunch q6serLaunch keyName parityName)
open Tile.Section4.U4.TdnStructuralRoute (headTile headEdge shearedRoleTile)
open Tile.Section4.U4.DelayStructuralRouteGeometry (headPoints)
open Tile.Section4.Round3.R5NativeShell (NativeKeyData)

attribute [local irreducible] Inventory.stock Family.stock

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
  simp only [gateSource, TdnStructuralRoute.shearedRoleTile, TdnStructuralRoute.baseTile,
    if_neg h11, if_neg h12]

/-- **The gate launches the opposite-parity `Q6SER`** on `zp`. -/
theorem gateSource_zp (p : Bool) :
    gateSource p zp = some (q6serLaunch (!p)) := by
  rw [gateSource_eq_headTile, ← TdnStructuralCore.nextLaunch_last p]
  exact TdnStructuralRoute.headTile_last_zp ⟨11, by omega⟩ p

/-- **The gate reads the last head edge** `headEdge 11 p 49` on `zm`. -/
theorem gateSource_zm (p : Bool) :
    gateSource p zm = some (headEdge ⟨11, by omega⟩ p 49) := by
  rw [gateSource_eq_headTile]
  have hin : Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.TdmStructuralRouteFamily.point (headPoints (-1) 0) gateIdx)
      (Tile.Section4.U4.TdmStructuralRouteFamily.prior (headPoints (-1) 0) (-1,8,5) gateIdx) =
        zm := by
    decide
  have hne : gateIdx.val ≠ 0 := by rw [gateIdx_val]; omega
  have hsub : gateIdx.val - 1 = 49 := by rw [gateIdx_val]
  simp only [headTile, Tile.Section4.U4.TdmStructuralRouteFamily.serialTile, hin, if_true,
    if_neg hne, hsub]

/-- The census spelling of the gate's `zm` label at parity `e`. -/
theorem headEdge_spelling_e :
    headEdge ⟨11, by omega⟩ false 49 = "c43-r1-edge[head,e,49]#Q6SER-land" := by
  decide

/-- **The source gate is a generator of the F0 `TDN` component.** -/
theorem gateSource_mem_component (p : Bool) :
    gateSource p ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_right _
    (Family.mem_stock.mpr ⟨((⟨11, by omega⟩, p), .base (.head gateIdx)), rfl⟩)

/-! ## 2. The installed gate -/

/-- **The installed `TDN_12` gate of frame `j` and parity `p`**: the source gate
tagged `0`, turned into frame `j` by the catalog's standard action, rendered. -/
def tdnGate (j : Fin 4) (p : Bool) : Tile3 String :=
  GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (FrameAction.tag0 String) (gateSource p)))

/-- The tagged source gate is in the five-component tagged family. -/
theorem tagged_gate_mem (p : Bool) :
    GlueLift.liftTile (FrameAction.tag0 String) (gateSource p) ∈
      FamilyF0Structural.taggedFamily.stock := by
  rw [FamilyF0Structural.tagged_stock]
  exact Finset.mem_union_right _
    ((FamilyF0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨gateSource p, gateSource_mem_component p, rfl⟩)

/-- **The installed gate is in the frame-`j` F0 family.** -/
theorem tdnGate_mem_baseFamily (j : Fin 4) (p : Bool) :
    tdnGate j p ∈ (FamilyF0Structural.baseFamily j).stock :=
  (FamilyF0Structural.mem_stock_baseFamily_iff j _).mpr ⟨_, tagged_gate_mem p, rfl⟩

/-- The TDN gate is not one of the six terminal forks removed by the seam repair. -/
private theorem tdnGate_not_delete6 (j : Fin 4) (p : Bool) :
    ¬ P5ForkReplacementDesign.Delete6 (tdnGate j p) := by
  fin_cases j <;> cases p <;> decide +kernel

/-- **The installed gate is a platform tile**: its old `.f j` generator survives
the aggregate terminal-fork replacement. -/
theorem tdnGate_mem_platform (j : Fin 4) (p : Bool) :
    tdnGate j p ∈ R5Platform.platform.tileSet := by
  have h : tdnGate j p ∈ (R5Inventory.r5Inventory.family (.f j)).stock := by
    change tdnGate j p ∈ (FamilyF0Structural.family j).stock
    exact FamilyF0Structural.base_stock_subset j (tdnGate_mem_baseFamily j p)
  have hm : tdnGate j p ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨R5Inventory.Fam.f j, h⟩
  exact R5Platform.mem_platform_of_mem_old_stock _ hm (tdnGate_not_delete6 j p)

/-- A frame turns about the vertical axis: it fixes `zm`. -/
theorem rhoPow_inverse_zm (j : Fin 4) :
    (Tile.Section4.Round3.QT.rhoPow j.val).inverse.rotateDirection zm = zm := by
  fin_cases j <;> rfl

/-- A frame turns about the vertical axis: it fixes `zp`. -/
theorem rhoPow_inverse_zp (j : Fin 4) :
    (Tile.Section4.Round3.QT.rhoPow j.val).inverse.rotateDirection zp = zp := by
  fin_cases j <;> rfl

/-- The installed gate's face `d` is the source face turned back, tagged `j`. -/
theorem tdnGate_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    tdnGate j p d =
      (gateSource p ((Tile.Section4.Round3.QT.rhoPow j.val).inverse.rotateDirection d)).map
        (fun l => FamilyF0TaggedCore.render (l, j)) := by
  have h0 : ∀ k : Fin 4, (0 : Fin 4) + k = k := by decide
  simp only [tdnGate, GlueLift.liftTile_apply, FrameAction.rotateTile_apply,
    FrameAction.standard_rotDir_symm_apply, FrameAction.standard_rotLabel, Option.map_map]
  congr 1
  funext l
  simp [FrameAction.tagAdd, FrameAction.tag0, h0, Function.comp_apply]

/-- **The installed gate reads `headEdge 11 p 49` tagged `@Fj` on `zm`.** -/
theorem tdnGate_zm (j : Fin 4) (p : Bool) :
    tdnGate j p zm = some (FamilyF0TaggedCore.render (headEdge ⟨11, by omega⟩ p 49, j)) := by
  rw [tdnGate_apply, rhoPow_inverse_zm, gateSource_zm]
  rfl

/-- **The installed gate launches `Q6SER` at parity `!p`, tagged `@Fj`, on `zp`.** -/
theorem tdnGate_zp (j : Fin 4) (p : Bool) :
    tdnGate j p zp = some (FamilyF0TaggedCore.render (q6serLaunch (!p), j)) := by
  rw [tdnGate_apply, rhoPow_inverse_zp, gateSource_zp]
  rfl

/-- **The two parities give different gates in every frame** (their `zp`
launches differ). -/
theorem tdnGate_parity_ne (j : Fin 4) : tdnGate j false ≠ tdnGate j true := by
  intro h
  have hz := congrFun h zp
  rw [tdnGate_zp, tdnGate_zp] at hz
  have hz' := Option.some.inj hz
  revert hz'
  fin_cases j <;> decide

/-! ## 3. The side-to-frame map -/

/-- **The side turn of `place` is the frame turn `ρ^s`**: `place n b s v` puts the
chain-0 point `v` at `ScaleR5.rot v s`, which is `QT.rhoPow s` applied to `v`. -/
theorem rot_side (s : Side) (v : ScaleR5.Pt) :
    RetentionR5Home.vec (ScaleR5.rot v s.val) =
      (Tile.Section4.Round3.QT.rhoPow s.val).rotatePosition (RetentionR5Home.vec v) := by
  fin_cases s <;> ext i <;> fin_cases i <;>
    simp [ScaleR5.rot, ScaleR5.rot1, RetentionR5Home.vec, Tile.Section4.Round3.QT.rhoPow,
      Tile.Section4.Round3.QT.rho, Tile.Section4.Round3.QT.comp, QuarterTurn.rotatePosition]

/-! ## 4. The native key data -/

/-- **The key part of the native key data**: the key cells, the key tiles and
the head-marker tile, tiles indexed by side and `TDN_12` writer parity (the
native instance is `R5NativeKeyParams.nativeKP`, an earlier analysis). -/
structure NativeKeyParams where
  /-- Key cell of column `j` carrying bit `β` (sender chain-0 frame). -/
  keyCell : ℕ → Bool → ScaleR5.Pt
  /-- Key tile of column `j` carrying bit `β` on an edge leaving side `s`, at
  writer parity `p` (`keyTile s p j β`). -/
  keyTile : Side → Bool → ℕ → Bool → Tile3 String
  /-- The `TDN_12` head-marker tile on an edge leaving side `s` at parity `p`. -/
  markerTile : Side → Bool → Tile3 String

/-- **The native key data on the installed platform**: the gate of side `s` at
parity `p` is the installed `tdnGate s p`; the seed's gates have parity `e`;
keys and marker are `KP`. -/
def nativeKeyData (KP : NativeKeyParams) : NativeKeyData String where
  keyCell := KP.keyCell
  keyTile := KP.keyTile
  gateTile s p := tdnGate s p
  markerTile := KP.markerTile
  seedParity := false

/-- **Every gate of the native key data is a platform tile.** -/
theorem nativeKeyData_gate_mem (KP : NativeKeyParams) (s : Side) (p : Bool) :
    (nativeKeyData KP).gateTile s p ∈ R5Platform.platform.tileSet :=
  tdnGate_mem_platform s p

/-- The gates of the two parities differ on every side. -/
theorem nativeKeyData_gate_parity_ne (KP : NativeKeyParams) (s : Side) :
    (nativeKeyData KP).gateTile s false ≠ (nativeKeyData KP).gateTile s true :=
  tdnGate_parity_ne s

#print axioms headLen_eq
#print axioms gateSource_eq_headTile
#print axioms gateSource_zp
#print axioms gateSource_zm
#print axioms headEdge_spelling_e
#print axioms gateSource_mem_component
#print axioms tdnGate_mem_baseFamily
#print axioms tdnGate_mem_platform
#print axioms tdnGate_zm
#print axioms tdnGate_zp
#print axioms tdnGate_parity_ne
#print axioms rot_side
#print axioms nativeKeyData_gate_mem

end Tile.Section4.Round3.R5NativeKeyData
