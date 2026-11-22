/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.HomeA4Native
public import Tile.Construction.Native.KeyParams
public import Tile.Construction.Passes.Cbp.RawOffered
public import Tile.Construction.Take.AuthNative
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Data.List.FinRange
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The native seed certificate (BOARD input 8) and the static half of `SeedDemandIntake` (13b)

Target: `R5WorldProducer.R5SeedCerts` (in the extended form
`Tile.Construction.Seed.Input.R5SeedCertsR5`) for the native objects `D = nD code hcode hseed
scalePred decoder` (the all-code native seed data), `P = R5ResidualsAssembly.nativeParams … =
nativeR5ParamsStatic …` and the seed data `r5SeedData … nativeSeedPub`, following the static /
family / protocol split of an earlier analysis.

## Static fields proved here (every valid singleton code, every `n`, scale, decoder; keys `nativeKP
n`)

* `hcen` (`native_hcen`), `hcentre` (`native_hcentre`), `hseedPos` (`native_hseedPos`);
* `hclaim` (`native_hclaim`): the native seed table names only `sourceCentre`, whose `zm` face
  is the trunk bond, while every installed claim is blank on `zm`
  (`sourceCentre_ne_framedClaim`); hence fields 7, 8, 9 (`native_centre_not_claim`,
  `native_centre_nonseed`, `native_nonseed_undecoded`);
* `hpubsrc` (`native_hpubsrc`) for the publication table `nativeSeedPub`;
* `protocol` (`native_protocol`): `nativeR5Params` sets the grammar to `True` at this pin;
* **the exact seed frontier, cell form** (`native_seed_frontier`): every move enabled at the
  native seed is at `readerCell n y₀ s` for an emitted side `s` (`r5Mask (sideIdx s)`).
  Proof: a positive bond into a seed-vacant cell is a residue gate's `zp` face
  (`fullM_exposed_at`, the location-tracking form of
  `Tile.Construction.Seed.RootedNative.fullM_exposed`, via `res_closed_at`), and the gate's `zp`
  neighbour of branch `k` is `readerCell n y₀ (sideIdx k)` (`port_eq_readerCell`, coordinate
  geometry with `halfScale = 17 hz + 170`).  The tile placed there is not needed: `seed_moves` only
  uses the cell (`r5SeedCerts_of_cells` replaces `R5SeedCertsR5.r5SeedCerts_of`'s
  `entryTile`/`hfront` by this cell frontier);
* 13b static half (`rawDemand_seed_active`): a target `RawDemand` at the singleton represented
  seed is at `destination (y₀, s)` for an emitted side `s`, through the code's binding table
  (`Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet`);
  `seedDemandIntake_of` / `native_seedDemandIntake` then reduce `SeedDemandIntake` to the family
  fact that a pre-delivered intake owes a move at its start phase.

## Static producers still open (stated, not assumed silently)

* `NativeSeedReceiptTable code hcode hseed scalePred decoder KP`: the publication receipts
  present in the native seed are exactly `p = seedParity` on the emitted edges `(y₀, s)` with
  the seed payloads.  It gives `hreceipt` (`native_hreceipt`) and `hpub` (`native_hpub`).
  It needs the literal key, marker and gate tiles of the `TDN_12/e` residue at the native
  key cells; not proved here, and its truth is not checked here either;
* `spatial` (`CurrentSpatial` of the native writers at the seed); reducible to `JointInv` plus
  `Block.Sound` by `R5WorldStep.currentSpatial_of_jointInv`; open.

## Family fields (class 2, open data d5)

`SeedFamilyFields P toArgs y₀ i₀ hn`: `hword`, `hmay`, `in_entry`, `in_init`, `in_start`,
`in_reserve`, `idle_intake`, `idle_centre`, `idle_select`, `idle_dispatch`, `idle_out`,
`idle_aux`, each stated exactly as the corresponding premise of `r5SeedCerts_of`.

## Headline

`nativeSeedCerts toArgs hT hsp hfam`: the full native `R5SeedCertsR5`, from the two open
static producers `hT`, `hsp` and the family fields `hfam`.

No `sorry`, `axiom` or `native_decide`; `decide` only on one six-face tile value
(`sourceCentre_ne_framedClaim`) and on the four planar directions (`exists_side4`); no
decision over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.SeedCerts

open Tile.ATAM Tile.Geometry Tile.Simulation

/-! ## 1. Whole-seed exposure with the exposed cell located -/

section Exposure

open Tile.Checker.FiniteSeed
open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest
  mem_seedManifest cellPos colCell colTemplate gateCell)
open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile raw_eq_some_mem
  raw_ne_none_of_mem)
open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)
open Tile.Construction.Seed.MacroSeedLane (resOrigin)
open Tile.Construction.Seed.MacroSeedProgram (centreRel)
open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)
open Tile.Construction.Seed.MacroSeedValid
open Tile.Construction.Seed.RootedNative

/-- **Residue closure, with the port located** (`Tile.Construction.Seed.RootedNative.res_closed`
plus the position of the port face: it is the column gate cell `gateCell (resOrigin n)`).  A
nonblank face of a residue cell points at a residue cell, or is the gate's `zp` port face (label
`portCode`), or is the head's `zm` face (pointing at the riser top `(Xb, Yb, 6)`). -/
theorem res_closed_at (n : ℕ) (w : List Bool) (hw : w ≠ []) {c : SeedCell 3 ℕ}
    (hc : c ∈ resM n w) {d : Direction 3} {a : ℕ} (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ resPos n w ∨
      (c.position = gateCell (resOrigin n) ∧ d = dirOf 5 ∧ a =
          Tile.Construction.Seed.ColumnsTdn.portCode) ∨
      Position.translate d.step c.position = pos (laneX n) (laneY n) 6 := by
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have he' : e ∈ (colTemplate tdnTemplates w i).map headFix := he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
  change Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) ∈ _ ∨
    (cellPos (resOrigin n) i (headFix e0) = gateCell (resOrigin n) ∧ _) ∨
    Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) = _
  rw [headFix_cellPos]
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ Tile.Construction.Seed.Columns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (Tile.Construction.Seed.Columns.dirOf_dirIndex d).symm
  by_cases hh : e0.x = -41 ∧ e0.y = -39 ∧ e0.z = 7 ∧ k = 4
  · right; right
    obtain ⟨hx, hy, hz, h4⟩ := hh
    have hi0 : i = 0 := by
      by_contra hne
      have := Tile.Construction.Seed.Columns.colTemplate_lo
          Tile.Construction.Seed.ColumnsTdn.templates_checks w hne e0 he0
      omega
    subst hi0
    rw [hdk, h4, Tile.Construction.Seed.Columns.translate_step_cellPos' (by norm_num)]
    funext j
    fin_cases j <;>
      simp [resOrigin, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos, hx, hy, hz,
        Tile.Construction.Seed.MacroSeedLane.laneX_eq,
            Tile.Construction.Seed.MacroSeedLane.laneY_eq, Tile.Construction.Seed.Columns.dx,
            Tile.Construction.Seed.Columns.dy,
        Tile.Construction.Seed.Columns.dz] <;> ring
  · have hcode : (headFix e0).code k = e0.code k := headFix_code e0 hh
    have ha0 : e0.tile d = some a := by
      change decodePort ((headFix e0).code (dirIndex d)) = some a at ha
      rw [← hk_def, hcode] at ha
      change decodePort (e0.code (dirIndex d)) = some a
      rw [← hk_def]
      exact ha
    have hraw := Tile.Construction.Seed.Columns.raw_cellPos
        Tile.Construction.Seed.ColumnsTdn.templates_checks (resOrigin n) w hi he0
    by_cases hocc : (seedManifest tdnTemplates (resOrigin n) w).raw
        (Position.translate d.step (cellPos (resOrigin n) i e0)) = none
    · obtain ⟨hg, hd5⟩ := Tile.Construction.Seed.Columns.seedManifest_exposed
        Tile.Construction.Seed.ColumnsTdn.templates_checks
        (resOrigin n) w Tile.Construction.Seed.ColumnsTdn.templates_exposed hraw ha0 hocc
      right; left
      refine ⟨hg, hd5, ?_⟩
      obtain ⟨t, ht, ht5⟩ := Tile.Construction.Seed.Columns.seedManifest_gate
          Tile.Construction.Seed.ColumnsTdn.templates_checks
        (resOrigin n) w Tile.Construction.Seed.ColumnsTdn.templates_exposed hw
      rw [← hg, hraw] at ht
      have hte : e0.tile = t := Option.some.inj ht
      rw [← hte, ← hd5, ha0] at ht5
      exact Option.some.inj ht5
    · left
      have hmem : Position.translate d.step (cellPos (resOrigin n) i e0) ∈
          (seedManifest tdnTemplates (resOrigin n) w).map SeedCell.position := by
        by_contra hnot
        exact hocc (Manifest.raw_apply_none_of_not_mem_position _ _ hnot)
      change _ ∈ (seedManifest branchTemplates (resOrigin n) w).map SeedCell.position
      rw [branch_positions]
      exact hmem


/-- **Whole-seed exposure, with the exposed cell located**
(`Tile.Construction.Seed.RootedNative.fullM_exposed` plus the position: the exposed face is the `zp`
face of the residue gate of a productive side `k`, at `move (qt k) (vOff n y₀) (gateCell (resOrigin
n))`).  In the emitted manifest, a nonblank face pointing at a vacant cell is a `zp` face carrying
`ι (portCode, sideIdx k)` for a productive side `k` (branch `k` is tagged by the side `sideIdx k` it
serves). -/
theorem fullM_exposed_at {L : Type} [DecidableEq L] (ι : ℕ × Fin 4 → L) {n : ℕ}
    {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {q : Position 3}
    {τ : TileType 3 (GluePort L)} (hq : (fullM ι n y₀ mask words).raw q = some τ)
    {D : Direction 3} {ℓ : L} (hD : τ D = some ℓ)
    (hv : (fullM ι n y₀ mask words).raw (Position.translate D.step q) = none) :
    D = dirOf 5 ∧ ∃ k : Fin 4, mask k = true ∧
      q = move (qt k) (vOff n y₀) (gateCell (resOrigin n)) ∧
      ℓ = ι (Tile.Construction.Seed.ColumnsTdn.portCode,
          Tile.Construction.Seed.MacroSeedLane.sideIdx k) := by
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem hq
  have occ : ∀ c' ∈ fullM ι n y₀ mask words,
      (fullM ι n y₀ mask words).raw c'.position ≠ none := fun c' h => raw_ne_none_of_mem h
  have hubC : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have hubOcc : (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) (pos 0 0 (-32))) ≠
      none := by
    have h := occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hubC)
    rwa [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0)
        (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ)).position =
        move .zero (vOff n y₀) (pos 0 0 (-32)) from
      congrArg (move .zero (vOff n y₀)) (pos_ext rfl rfl (by norm_num))] at h
  have laneOcc : ∀ k : Fin 4, mask k = true →
      (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 1 (-32))) ≠ none := by
    intro k hm
    have hlanec : northCell n 0 ∈ pieceM n (words k) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := laneY_pos n; omega), rfl⟩)))
    have h := occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hlanec)
    rwa [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) (northCell n 0)).position =
        move (qt k) (vOff n y₀) (pos 0 1 (-32)) from
      congrArg (move (qt k) (vOff n y₀)) (pos_ext rfl (by norm_num) rfl)] at h
  rcases List.mem_append.mp hc with hc | hc
  · exfalso
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    have hD' : (c0.tile (QuarterTurn.zero.inverse.rotateDirection D)).map
        (ι ∘ sideLabel 0) = some ℓ := hD
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp hD'
    rw [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0) c0).position =
      move .zero (vOff n y₀) c0.position from rfl, move_neighbor] at hv
    rcases centre_closed mask hc0 ha with hm | ⟨k, hmk, he⟩
    · rw [← centreM_pos mask] at hm
      obtain ⟨c1, hc1, hpos⟩ := List.mem_map.mp hm
      apply occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hc1)
      change (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) c1.position) = none
      rw [hpos]; exact hv
    · rw [he] at hv
      have hmv : move .zero (vOff n y₀) ((qt k).rotatePosition (pos 0 1 (-32))) =
          move (qt k) (vOff n y₀) (pos 0 1 (-32)) := by
        unfold Tile.Construction.Seed.MacroSeedGlue.move
        rw [QuarterTurn.rotatePosition_zero]
      rw [hmv] at hv
      exact laneOcc k hmk hv
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      have hD' : (c0.tile ((qt k).inverse.rotateDirection D)).map
          (ι ∘ sideLabel k) = some ℓ := hD
      obtain ⟨a, ha, hfa⟩ := Option.map_eq_some_iff.mp hD'
      rw [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c0).position =
        move (qt k) (vOff n y₀) c0.position from rfl, move_neighbor] at hv
      have hw : words k ≠ [] := w_ne_nil n (words k) (hlen k)
      have occP : ∀ p ∈ (pieceM n (words k)).map SeedCell.position,
          (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) p) ≠ none := by
        intro p hp
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hp
        exact occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hc1)
      have hubP : (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 0 (-32))) ≠
          none := by
        have : move (qt k) (vOff n y₀) (pos 0 0 (-32)) =
            move .zero (vOff n y₀) (pos 0 0 (-32)) := by
          unfold Tile.Construction.Seed.MacroSeedGlue.move; rw [rotate_axis, rotate_axis]
        rw [this]; exact hubOcc
      rcases List.mem_append.mp hc0 with hl | hr
      · exfalso
        rcases lane_closed n hl ha with h1 | h2 | h3
        · exact occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ h1) hv
        · rw [h2] at hv; exact hubP hv
        · have hhead : pos (laneX n) (laneY n) 7 ∈ resPos n (words k) := by
            rw [← head_pos n]
            exact List.mem_map.mpr ⟨colCell (resOrigin n) 0 headEntry,
              mem_seedManifest.mpr ⟨0, List.length_pos_iff.mpr hw, headEntry,
                head_mem_col _, rfl⟩, rfl⟩
          rw [h3] at hv
          exact occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ hhead) hv
      · rcases res_closed_at n (words k) hw hr ha with h1 | ⟨hpos, h5, hport⟩ | h3
        · exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ h1))
        · have hD5 : D = dirOf 5 := by
            have hDd : D = (qt k).rotateDirection ((qt k).inverse.rotateDirection D) :=
              (QuarterTurn.rotateDirection_inverse_right _ _).symm
            rw [hDd, h5]
            fin_cases k <;> rfl
          refine ⟨hD5, k, hm, ?_, ?_⟩
          · show move (qt k) (vOff n y₀) c0.position = _
            rw [hpos]
          rw [← hfa, hport]
          simp [sideLabel, Tile.Construction.Seed.ColumnsTdn.portCode]
        · have hriser : pos (laneX n) (laneY n) 6 ∈ lanePath n := by
            have := riser_mem (n := n) (j := 37) (by norm_num)
            convert this using 1; exact pos_ext rfl rfl (by norm_num)
          rw [h3] at hv
          exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ hriser))
    · rw [if_neg hm] at hk; simp at hk


end Exposure

/-! ## 2. The native seed frontier -/


/-! ## 3. Seed demand: a raw demand at the singleton seed is an emitted side -/

/-! ## 4. The certificate from a cell frontier and the family fields -/


/-! ## 5. Seed demand intake from the static half and the family half -/


/-! ## 6. The native instance -/

end Tile.Construction.Native.SeedCerts

#print axioms Tile.Construction.Native.SeedCerts.res_closed_at
#print axioms Tile.Construction.Native.SeedCerts.fullM_exposed_at