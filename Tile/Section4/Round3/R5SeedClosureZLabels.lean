/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedRootedNative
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
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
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
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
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
# The `+z` label grammar of `seedClosure` (board input 3, presenter obstruction)

`R5SeedRootedNative.presenter S seedClosure t` asks for a `seedClosure` type whose `+z`
label equals `t`'s `−z` label.  `R5SeedRootedNative.x_side` describes the labels of
`seedClosure` only *off* `+z` (`DTile` leaves `+z` free).  This file closes that gap:

* **`up_label`**: every `+z` label of a `seedClosure` type is in `ZLabel`, i.e.
  - a SEED bond `SEED:d` (`seedLabel`; trees and centres),
  - a `c43-r1-DRP:`-prefixed label (`drpLabel`; DRP station and route faces, the
    `DRPString.contLaunch` continuation launches, and the SEED-root `FamilySeed.launch`
    variants),
  - a framed TDN₁₂ launch `FrozenFrames.label j FamilySeedV7g.tdnLaunch` (the four v7g
    roots `tdnRoot`/`oddRoot`), or
  - a framed Q6SER port `FrozenFrames.label j DRPString.portLabel` (the `+z` face of
    `DRPString.repairedHead`, in frame `j`).
  The two retired B0 launches `DRPString.oldLaunch` do **not** occur: their heads are
  removed by `keepRaw`, and the head chain's last serial tile (the only other carrier of
  the launch) is cut by `routeBodyTiles = (routeTiles …).dropLast`.
* **`presenter_zDown_ZLabel`**: a presenter's `−z` label is in `ZLabel`.
* **`not_presenter_of_zDown_none`, `not_presenter_of_not_ZLabel`,
  `not_presenter_of_prefixFree`**: a type whose `−z` face is blank, or whose `−z` label
  starts with none of `SEED:`, `c43-r1-DRP:`, `c43-r1-north[`, is not a presenter.

## Method

Constructor arguments only: the SEED family is the normalized image of
`node`/`root`/`centre` plus the four v7g `rootAtLaunch` roots; the DRP family is
`FrozenFrames.tile j` of station tiles, route-body tiles, continuation heads and the
repaired head.  Every DRP generator except `repairedHead` carries `drpLabel`s on **all**
faces (`AllDrp`), proved by the serial-tile and fork constructors and a `dropLast` lemma
for the route body.  No `decide` over a stock or generated table; the only `decide`s are
on single literal strings.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedClosureZLabels

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3.R5SeedRootedNative
  (seedClosure presenter seedLabel drpLabel XLabel seedLabel_dir normalize_seed tile_face
    drp_drp native_tile_drp)

/-! ## The label set -/

/-- **The `+z` labels of `seedClosure`**: SEED bonds, the `c43-r1-DRP:` namespace, the
framed TDN₁₂ launch and the framed Q6SER port label. -/
def ZLabel (ℓ : String) : Prop :=
  XLabel ℓ ∨ ∃ j : Fin 4,
    ℓ = FrozenFrames.label j FamilySeedV7g.tdnLaunch ∨
      ℓ = FrozenFrames.label j DRPString.portLabel

/-- `contLaunch` is in the DRP namespace (so it is covered by `drpLabel`). -/
theorem contLaunch_drp (p : Bool) : drpLabel (DRPString.contLaunch p) := ⟨_, rfl⟩

theorem drp_append (a s : String) (h : drpLabel a) : drpLabel (a ++ s) := by
  obtain ⟨out, rfl⟩ := h
  exact ⟨out ++ s, by rw [String.append_assoc]⟩

/-! ## SEED side -/

theorem launch_eq : FamilySeed.launch = "c43-r1-DRP:" ++ "north[north17[base,lo[e,e:kDRP.c,3]]]" := by
  decide

theorem launch_drp (x : String) : drpLabel (FamilySeed.launch ++ x) := by
  rw [launch_eq, String.append_assoc]
  exact ⟨_, rfl⟩

theorem launch_drp' : drpLabel FamilySeed.launch := by
  have h := launch_drp ""
  rwa [String.append_empty] at h

/-- Seed normalization keeps the DRP namespace (it only rewrites `launch@x` spellings to
other `launch` spellings). -/
theorem normalize_drp (s : String) (h : drpLabel s) : drpLabel (FamilySeed.normalize s) := by
  unfold FamilySeed.normalize
  split_ifs
  · exact launch_drp'
  · exact launch_drp _
  · exact launch_drp _
  · exact launch_drp _
  · exact h

theorem rawLaunch_drp (k : Fin 5) : drpLabel (FamilySeed.rawLaunch k) := launch_drp _

theorem tdnLaunch_framed :
    ∀ x ∈ [FamilySeedV7g.tdnLaunch, FamilySeedV7g.tdnLaunch ++ "@F2",
      FamilySeedV7g.tdnLaunch ++ "@F1", FamilySeedV7g.tdnLaunch ++ "@F3"],
      ∃ j : Fin 4, x = FrozenFrames.label j FamilySeedV7g.tdnLaunch := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp only [FrozenFrames.label, FrozenFrames.suffix]; decide⟩
  · exact ⟨1, by simp only [FrozenFrames.label, FrozenFrames.suffix]; decide⟩
  · exact ⟨3, by simp only [FrozenFrames.label, FrozenFrames.suffix]; decide⟩

/-- **SEED side, every face.**  Every face label of an installed SEED type is a SEED bond,
a DRP-namespace launch (normalized `FamilySeed.rawLaunch`), or a framed TDN₁₂ launch
(the four v7g roots). -/
theorem seed_face (u : TileType 3 (GluePort String))
    (hu : u ∈ FamilySeedV7g.seedFamily.stock) (d : Direction 3) (ℓ : String)
    (h : u d = some ℓ) : ZLabel ℓ := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union] at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · rw [FamilySeed.seedFamily_eq] at hu
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
    change (FamilySeed.rawFamily.gen i d).map FamilySeed.normalize = some ℓ at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
    · change FamilySeed.node parent mask d = some a at ha
      unfold FamilySeed.node at ha
      obtain ⟨k, hk, -⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals
        simp only [FamilySeed.bond, Option.some.injEq] at hk
        subst hk
        rw [normalize_seed]
        exact Or.inl (Or.inl (seedLabel_dir _))
    · change FamilySeed.root parent mask tag d = some a at ha
      unfold FamilySeed.root at ha
      obtain ⟨k, hk, -⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      · simp only [Option.some.injEq] at hk
        subst hk
        exact Or.inl (Or.inr (normalize_drp _ (rawLaunch_drp _)))
      all_goals
        simp only [FamilySeed.bond, Option.some.injEq] at hk
        subst hk
        rw [normalize_seed]
        exact Or.inl (Or.inl (seedLabel_dir _))
    · change FamilySeed.centre mask d = some a at ha
      unfold FamilySeed.centre at ha
      obtain ⟨k, hk, -⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      simp only [FamilySeed.bond, Option.some.injEq] at hk
      subst hk
      rw [normalize_seed]
      exact Or.inl (Or.inl (seedLabel_dir _))
  · change u ∈ ([FamilySeedV7g.tdnRoot 0, FamilySeedV7g.tdnRoot 1,
      FamilySeedV7g.oddRoot 0, FamilySeedV7g.oddRoot 1].toFinset) at hu
    have hroot : ∀ (p : Fin 5) (m : Fin 16) (launch : String),
        (∃ j : Fin 4, launch = FrozenFrames.label j FamilySeedV7g.tdnLaunch) →
        u = FamilySeedV7g.rootAtLaunch p m launch → ZLabel ℓ := by
      intro p m launch hl hu'
      subst hu'
      unfold FamilySeedV7g.rootAtLaunch at h
      obtain ⟨k, hk, -⟩ := tile_face _ d ℓ h
      try simp only at hk
      split_ifs at hk
      · simp only [Option.some.injEq] at hk
        subst hk
        obtain ⟨j, hj⟩ := hl
        exact Or.inr ⟨j, Or.inl hj⟩
      all_goals
        simp only [FamilySeed.bond, Option.some.injEq] at hk
        subst hk
        exact Or.inl (Or.inl (seedLabel_dir _))
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hroot _ _ _ (tdnLaunch_framed _ (by simp)) rfl
    · exact hroot _ _ _ (tdnLaunch_framed _ (by simp)) rfl
    · exact hroot _ _ _ (tdnLaunch_framed _ (by simp)) rfl
    · exact hroot _ _ _ (tdnLaunch_framed _ (by simp)) rfl

/-! ## DRP side: every source generator but `repairedHead` is all-DRP -/

/-- A DRP source tile all of whose faces (including `+z`) are in the DRP namespace. -/
def AllDrp (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → drpLabel a

theorem native_allDrp (t : PhysicalTile 3 Q6StructuralProbeReader.Label) :
    AllDrp (GlueLift.liftTile DRPSourceNative.nativeLabel t) := by
  intro d a ha
  rcases native_tile_drp t d a ha with h | h
  · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact R5SeedRootedNative.nativeLabel_drp g
  · exact h

theorem fork_allDrp (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = DRPString.drp s) : AllDrp t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_drp s

theorem station_allDrp (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.stationTiles p b) : AllDrp t := by
  simp only [DRPString.stationTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · simp only [DRPSourceNative.nativeTiles, DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_allDrp u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_allDrp u
  · apply fork_allDrp
    intro d a ha
    unfold DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩

/-- A serial tile with DRP incoming/edge labels and a DRP final face is all-DRP. -/
theorem serial_allDrp (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (i : Fin points.length) :
    AllDrp (DRPString.serialTile points producer incoming edge finalFace i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

/-- A **non-final** serial tile is all-DRP whatever its final face (it never shows it). -/
theorem serial_nonlast_allDrp (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n)) (i : Fin points.length)
    (hi : i.val + 1 < points.length) :
    AllDrp (DRPString.serialTile points producer incoming edge finalFace i) := by
  intro d a ha
  by_cases hz : i.val = 0
  all_goals
    simp only [DRPString.serialTile, hz, hi, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | (exfalso; omega)

theorem serial_list_allDrp (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.serialTiles points producer incoming edge finalFace) : AllDrp t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_allDrp points producer incoming edge finalFace hin hedge hfinal i

/-- Membership in `dropLast` of a `finRange` image: a non-final index. -/
theorem mem_dropLast_map_finRange {α : Type} {n : ℕ} (f : Fin n → α) (t : α)
    (ht : t ∈ ((List.finRange n).map f).dropLast) :
    ∃ i : Fin n, i.val + 1 < n ∧ f i = t := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  simp only [List.length_dropLast, List.length_map, List.length_finRange] at hk
  refine ⟨⟨k, by omega⟩, by simp only; omega, ?_⟩
  simp [List.getElem_dropLast]

theorem headPoints_ne_nil : DRPString.headPoints ≠ [] := by
  rw [DRPString.headPoints, DRPString.polyline]
  exact List.cons_ne_nil _ _

theorem headTiles_ne_nil (p : Bool) (key launch : String) :
    DRPString.headTiles p key launch ≠ [] := by
  apply List.ne_nil_of_length_pos
  simp only [DRPString.headTiles, DRPString.serialTiles, List.length_map,
    List.length_finRange]
  exact List.length_pos_of_ne_nil headPoints_ne_nil

/-- **Route body.**  Every tile of `routeBodyTiles` is all-DRP: the only route tile that
shows the launch (`oldLaunch`/`contLaunch`) on `+z` is the head chain's last serial tile,
which `dropLast` removes. -/
theorem routeBody_allDrp (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.routeBodyTiles p cont n) : AllDrp t := by
  simp only [DRPString.routeBodyTiles, DRPString.routeTiles] at ht
  rw [List.dropLast_append_of_ne_nil (headTiles_ne_nil _ _ _)] at ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (((ht | rfl) | ht) | ht)
  · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
  · apply fork_allDrp
    intro d a ha
    unfold DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · apply fork_allDrp
      intro d a ha
      unfold DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_dropLast_map_finRange _ t ht
    exact serial_nonlast_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) i hi

/-- **Every kept DRP source role is all-DRP.**  Stations and route bodies by constructor;
the heads with `cont = true` show `contLaunch` (DRP namespace); the heads with
`cont = false` are the retired B0 heads `oldHead p`, excluded by `keepRaw`. -/
theorem raw_allDrp (i : DRPString.SourceRole) (hk : DRPString.keepRaw i) :
    AllDrp (DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_allDrp _ _ _ (List.getElem_mem k.isLt)
  · exact routeBody_allDrp _ _ _ _ (List.getElem_mem k.isLt)
  · cases cont
    · exfalso
      have he : DRPString.rawGen (.inr (p, false)) = DRPString.oldHead p := rfl
      cases p
      · exact hk.1 he
      · exact hk.2 he
    · intro d a ha
      simp only [DRPString.rawGen, DRPString.routeHead, DRPString.headTile,
        ↓reduceIte] at ha
      split_ifs at ha
      · cases ha; exact drp_drp _
      · cases ha; exact contLaunch_drp p

/-- The repaired head: DRP on `−z`, the Q6SER port label on `+z`, blank elsewhere. -/
theorem repaired_face (d : Direction 3) (a : String) (ha : DRPString.repairedHead d = some a) :
    drpLabel a ∨ a = DRPString.portLabel := by
  simp only [DRPString.repairedHead, DRPString.headTile] at ha
  split_ifs at ha
  · cases ha; exact Or.inl (drp_drp _)
  · cases ha; exact Or.inr rfl

/-- **DRP side, every face.**  Every face label of an installed DRP type in frame `j` is
in the DRP namespace or is the framed Q6SER port label. -/
theorem drp_face (j : Fin 4) (u : TileType 3 (GluePort String))
    (hu : u ∈ (R5Inventory.r5Inventory.family (.drp j)).stock)
    (d : Direction 3) (ℓ : String) (h : u d = some ℓ) : ZLabel ℓ := by
  change u ∈ (DRPString.frame j).stock at hu
  rcases (DRPString.mem_stock_frame_iff j u).mp hu with ⟨i, hk, rfl⟩ | rfl
  · rw [FrozenFrames.tile_apply] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl (Or.inr (drp_append _ _ (raw_allDrp i hk _ a ha)))
  · rw [FrozenFrames.tile_apply] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases repaired_face _ a ha with hd | rfl
    · exact Or.inl (Or.inr (drp_append _ _ hd))
    · exact Or.inr ⟨j, Or.inr rfl⟩

/-! ## The characterization and the presenter corollaries -/

/-- **Face grammar of `seedClosure`** (any face, in particular `+z`). -/
theorem face_label (u : TileType 3 (GluePort String)) (hX : seedClosure u) (d : Direction 3)
    (ℓ : String) (h : u d = some ℓ) : ZLabel ℓ := by
  rcases hX with hs | ⟨j, hj⟩
  · exact seed_face u hs d ℓ h
  · exact drp_face j u hj d ℓ h

/-- **The `+z` label grammar of `seedClosure`**: blank or in `ZLabel`. -/
theorem up_label (u : TileType 3 (GluePort String)) (hX : seedClosure u) :
    u R5SeedClosure.up = none ∨ ∃ ℓ, u R5SeedClosure.up = some ℓ ∧ ZLabel ℓ := by
  rcases hu : u R5SeedClosure.up with _ | ℓ
  · exact Or.inl rfl
  · exact Or.inr ⟨ℓ, rfl, face_label u hX _ ℓ hu⟩

/-- **A presenter's `−z` label is in `ZLabel`.** -/
theorem presenter_zDown_ZLabel (S : System 3 String)
    (t : TileType 3 (GluePort String)) (h : presenter S seedClosure t) :
    ∃ ℓ, t R5SeedRooted.zDown = some ℓ ∧ ZLabel ℓ := by
  obtain ⟨-, u, -, hX, ℓ, hu, ht⟩ := h
  exact ⟨ℓ, ht, face_label u hX _ ℓ hu⟩

theorem not_presenter_of_zDown_none (S : System 3 String) (t : TileType 3 (GluePort String))
    (h : t R5SeedRooted.zDown = none) : ¬ presenter S seedClosure t := by
  rintro ⟨-, -, -, -, ℓ, -, ht⟩
  rw [h] at ht
  cases ht

theorem not_presenter_of_not_ZLabel (S : System 3 String) (t : TileType 3 (GluePort String))
    (h : ∀ ℓ, t R5SeedRooted.zDown = some ℓ → ¬ ZLabel ℓ) : ¬ presenter S seedClosure t := by
  rintro ⟨-, u, -, hX, ℓ, hu, ht⟩
  exact h ℓ ht (face_label u hX _ ℓ hu)

/-! ### A literal-string test -/

/-- **Prefix-free test**: the label starts with none of `SEED:`, `c43-r1-DRP:`,
`c43-r1-north[` (the common prefix of `tdnLaunch` and `portLabel`).  Decidable on one
literal string. -/
def PrefixFree (ℓ : String) : Prop :=
  ¬ ("SEED:".toList <+: ℓ.toList) ∧ ¬ ("c43-r1-DRP:".toList <+: ℓ.toList) ∧
    ¬ ("c43-r1-north[".toList <+: ℓ.toList)

instance (ℓ : String) : Decidable (PrefixFree ℓ) := by unfold PrefixFree; infer_instance

theorem tdnLaunch_eq :
    FamilySeedV7g.tdnLaunch = "c43-r1-north[" ++ "north17[base,lo[e,e:kTDN.12,3]]]" := by
  decide

theorem portLabel_eq :
    DRPString.portLabel = "c43-r1-north[" ++ "north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
  decide

theorem prefix_of_eq_append (p r s : String) (h : s = p ++ r) : p.toList <+: s.toList := by
  subst h
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- Every `ZLabel` starts with one of the three prefixes. -/
theorem ZLabel_not_prefixFree (ℓ : String) (h : ZLabel ℓ) : ¬ PrefixFree ℓ := by
  rintro ⟨h1, h2, h3⟩
  rcases h with (hs | ⟨out, rfl⟩) | ⟨j, rfl | rfl⟩
  · unfold seedLabel at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 (by decide)
  · exact h2 (prefix_of_eq_append _ out _ rfl)
  · apply h3
    rw [FrozenFrames.label, tdnLaunch_eq, String.append_assoc]
    exact prefix_of_eq_append _ _ _ rfl
  · apply h3
    rw [FrozenFrames.label, portLabel_eq, String.append_assoc]
    exact prefix_of_eq_append _ _ _ rfl

/-- **Non-presenter test**: a type whose `−z` face is blank, or whose `−z` label starts
with none of `SEED:`, `c43-r1-DRP:`, `c43-r1-north[`, is not a presenter of
`seedClosure` (in any system over `String` labels). -/
theorem not_presenter_of_prefixFree (S : System 3 String) (t : TileType 3 (GluePort String))
    (h : t R5SeedRooted.zDown = none ∨
      ∃ ℓ, t R5SeedRooted.zDown = some ℓ ∧ PrefixFree ℓ) :
    ¬ presenter S seedClosure t := by
  rcases h with h | ⟨ℓ, hℓ, hp⟩
  · exact not_presenter_of_zDown_none S t h
  · apply not_presenter_of_not_ZLabel S t
    intro ℓ' h' hz
    rw [hℓ] at h'
    cases h'
    exact ZLabel_not_prefixFree ℓ hz hp

end Tile.Section4.Round3.R5SeedClosureZLabels

#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.seed_face
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.raw_allDrp
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.drp_face
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.face_label
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.up_label
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.presenter_zDown_ZLabel
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.not_presenter_of_not_ZLabel
#print axioms Tile.Section4.Round3.R5SeedClosureZLabels.not_presenter_of_prefixFree
