/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.CdNativeJ
public import Tile.Construction.Return.RetResidue
public import Tile.Construction.Family.FamNativeSelected2Even
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Seed.InputsNative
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
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Mathlib.Data.Fin.VecNotation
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
import all Mathlib.Data.Option.NAry
import all Mathlib.Data.Fintype.Pi
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Mathlib.Data.Nat.Bits
import all Init.WFExtrinsicFix
import all Init.Data.Int.DivMod.Basic
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Tactics
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Finset.Sort
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Ord.String
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Finset.Pi
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Data.Fintype.Inv
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.Data.List.Sort.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Finset.Basic
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Logic.Basic
import all Init.Classical
import all Mathlib.Order.TypeTags
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Fin.Basic
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Order.RelClasses
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
import all Mathlib.Data.String.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Order.Notation
import all Mathlib.Data.Multiset.Pi
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Order.Lex
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Order.PiLex
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.ExistsUnique
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Order.WithBot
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
# The static seed facts of input 8

Near-seed geometry for `R5WorldSeedClosed.world_seed_soundSeed_closed`, every valid singleton
code, all four branches, no word restriction:

* `seed_cell_cases`, `seed_hit`: every native seed cell is a turned seed-frame cell `ρ_k q`; in
  the seed block (`q.y ≤ H`) it is on the bottom lane row `z = -32` or the centre column; outside
  it belongs to an emitted branch (mask).  Seen from another block, the block offset is in
  `{-1,0,1}²`.
* `seedLaneCoreVacant` (**`SeedLaneCoreVacant` proved**): the scaffold (risers, lane legs,
  residue, trunk) meets no lane core of an intake the seed does not feed (`lane_core_arith`).
* `seedRetIdle` (**`SeedRetIdle` proved**): the RET walk cells near the centre column are above
  the claim (`walk_low_x`, from the committed template boxes), so they miss the trunk and SEEDC;
  elsewhere RET is deeper than the neighbour residue (`ret_arith`).
* `seedStarQuiet` (**`hstar` proved**): no seed cell is within one step of a non-seed centre.
* `seedQ6Vacant`: the vacant half of `SeedQ6Cut` (the fed lanes of the seed word and their final
  handoff cell are vacant; the column check `seedLanesVacantOn_odd` and `final_not_resCell`).
* `world_seed_soundSeed_static`: input 8 with these discharged.  Remaining named facts:
  `hT` (codebook), `SeedQ6Occupied` (static: the residue holds the cut's occupied need),
  `SeedQ6Frontier` (codebook in `H.intakeLaw.f`), `SeedTailNeed` (static in `H.intakeLaw`
  tail data), `H.selIdle seed`, `dIdle seed`, `SeedOutQuiet` (data choices).

* §9, the receipt table: `seed_gate_sender` (every occupied gate cell of the seed is on an edge
  out of the seed block), `seed_receipt_class` (soundness, edge/side/parity part: a seed receipt
  is on an emitted side of the seed block at parity `e`), and `nativeSeedReceiptTable_of`: the
  table at `nativeKP` from `SeedKeys` (payload, soundness) and `SeedReceiptsPresent`
  (completeness).

No `sorry`, `axiom` or `native_decide`.  One `decide`, on two literal label strings (the seed
gate's `zp` label against the parity-`o` launch, per frame); no `decide` over stock or
generated tables (the template boxes used are the committed `Tile.Construction.Probe.RegionBounds`
checks).
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.StaticFacts

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Seed.MacroSeedLane (SideOK sideOK_axis sideOK_lane sideOK_residue half_ge
  Lz_nonneg laneY_eq laneX_eq at_neighbour_eq)
open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk)
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)
open Tile.Construction.Chain.RetentionHome (Lz hz vec)
open Tile.Construction.Native.KeysClaims (nD)

/-! ## 1. Where the native seed's cells are -/

/-- **The seed-frame shape of a seed cell**: `SideOK`, and inside the seed block (`y ≤ H`)
either the bottom lane row `z = -32` on the axis, or the centre column `(0, 0, z)`. -/
def SeedQ (n : ℕ) (w : List Bool) (q : Position 3) : Prop :=
  SideOK n w (q 0) (q 1) (q 2) ∧
    (q 1 ≤ Tile.Construction.Model.Repr.halfScale n → q 0 = 0 ∧
        (q 2 = -32 ∨ (q 1 = 0 ∧ -32 ≤ q 2 ∧ q 2 ≤ -14)))

theorem seedQ_lane (n : ℕ) (w : List Bool) {q : Position 3} (hq : q ∈ lanePath n) :
    SeedQ n w q := by
  refine ⟨sideOK_lane n w hq, fun hy => ?_⟩
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hY := laneY_eq n
  have hX := laneX_eq n
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
      omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
    omega

theorem seedQ_residue (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3}
    (hq : q ∈ (Tile.Construction.Seed.Columns.seedManifest
        Tile.Construction.Seed.MacroSeedBranch.branchTemplates
      (Tile.Construction.Seed.MacroSeedLane.resOrigin n) w).map (·.position)) :
    SeedQ n w q := by
  refine ⟨sideOK_residue n hlen hq, fun hy => ?_⟩
  exfalso
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, -, e, he, rfl⟩ := Tile.Construction.Seed.Columns.mem_seedManifest.mp hc
  have hb := Tile.Construction.Seed.MacroSeedBranch.branchTemplates_bounds _ _ _ e he
  have hy' : (Tile.Construction.Seed.Columns.colCell
      (Tile.Construction.Seed.MacroSeedLane.resOrigin n) i e).position 1 =
      Tile.Construction.Model.Repr.halfScale n + 97 + e.y := by
    simp [Tile.Construction.Seed.Columns.colCell, Tile.Construction.Seed.Columns.cellPos,
        Tile.Construction.Seed.MacroSeedLane.resOrigin, Tile.Construction.Seed.Columns.pos,
      Tile.Construction.Seed.MacroSeedCensus.pos]
  rw [hy'] at hy
  omega

theorem seedQ_axis (n : ℕ) (w : List Bool) {q : Position 3} (h0 : q 0 = 0) (h1 : q 1 = 0)
    (hz0 : -32 ≤ q 2) (hz : q 2 ≤ -14) : SeedQ n w q := by
  have hw := half_ge n
  refine ⟨?_, fun _ => ⟨h0, Or.inr ⟨h1, hz0, hz⟩⟩⟩
  have hL := Lz_nonneg n
  rw [h0, h1]
  exact sideOK_axis n w le_rfl (by omega) hz0 hz

theorem centreRel_coords : Tile.Construction.Seed.MacroSeedProgram.centreRel 0 = 0 ∧
    Tile.Construction.Seed.MacroSeedProgram.centreRel 1 = 0 ∧
        Tile.Construction.Seed.MacroSeedProgram.centreRel 2 = -14 :=
  ⟨rfl, rfl, rfl⟩

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The seed block. -/
abbrev Y₀ : Macro := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin

/-- **Every native seed cell**, with its branch: `p = at_ n Y₀ (ρ_k q)` with `q` of seed shape,
and a cell outside the seed block (`y > H`) belongs to an emitted branch. -/
theorem seed_cell_cases {p : Cell}
    (hp : (nD code hcode hseed scalePred decoder).simulator.seedState.1 p ≠ none) :
    ∃ (k : Fin 4) (q : Position 3),
      p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed
          (Y₀ code hseed))
        (rho k q 0, rho k q 1, rho k q 2) ∧
      SeedQ code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).words hcode k) q ∧
      (Tile.Construction.Model.Repr.halfScale code.tiles.length < q 1 →
        (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k =
            true) := by
  have hrho0 : ∀ q : Position 3, rho 0 q = q := by
    intro q; funext i; fin_cases i <;> rfl
  have hlen := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words_length
      hcode
  rw [Tile.Construction.Seed.MacroSeedLane.simulator_seedState
      (nD code hcode hseed scalePred decoder)] at hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hτ
  rw [Tile.Construction.Take.AuthNative.native_program_seed code hcode hseed scalePred decoder,
    Tile.Construction.Seed.MacroSeedProgram.r5SeedList, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · refine ⟨0, Tile.Construction.Seed.MacroSeedProgram.centreRel, ?_, ?_, fun h => absurd h ?_⟩
    · rw [← hpos, Tile.Construction.Seed.MacroSeedProgram.position_posCode,
        Tile.Construction.Seed.MacroSeedLane.placeR5_eq_at, hrho0]
      rfl
    · exact seedQ_axis _ _ centreRel_coords.1 centreRel_coords.2.1
        (by rw [centreRel_coords.2.2]; omega) (by rw [centreRel_coords.2.2])
    · have := half_ge code.tiles.length
      have := Lz_nonneg code.tiles.length
      have h1 := centreRel_coords.2.1
      omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hp' : p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed
        (Y₀ code hseed))
        (r 0, r 1, r 2) := by
      rw [← hpos, Tile.Construction.Seed.MacroSeedProgram.position_posCode,
          Tile.Construction.Seed.MacroSeedLane.placeR5_eq_at]
      rfl
    unfold Tile.Construction.Seed.MacroSeedProgram.seedRelM at hr
    rcases List.mem_append.mp hr with ht | hr
    · unfold trunk at ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hj' := List.mem_range.mp hj
      refine ⟨0, _, by rw [hp', hrho0], seedQ_axis _ _ rfl rfl
        (by simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_two,
            Matrix.tail_cons,
          Matrix.head_cons]; omega)
        (by simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_two,
            Matrix.tail_cons,
          Matrix.head_cons]; omega), fun h => ?_⟩
      exfalso
      have := half_ge code.tiles.length
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at h
      have := Lz_nonneg code.tiles.length
      omega
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
      by_cases hm : (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode
          k = true
      · rw [if_pos hm] at hk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        refine ⟨k, q, hp', ?_, fun _ => hm⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact seedQ_lane _ _ hq
        · exact seedQ_residue _ (hlen k) hq
      · rw [if_neg hm] at hk
        simp at hk

/-! ## 2. The Q6SER lane footprint is a box -/

/-! ## 3. A seed cell seen from another block -/

/-- A block offset is `-1`, `0` or `1` when both sides of `a = b + 2H d` are small. -/
theorem d_cases {H d a b : ℤ} (hH : 671 ≤ H) (h : a = b + 2 * H * d) (ha0 : -(H + 200) ≤ a)
    (ha1 : a ≤ H + 200) (hb0 : -H ≤ b) (hb1 : b ≤ H) : d = -1 ∨ d = 0 ∨ d = 1 := by
  have h1 : d ≤ 1 := by
    by_contra hd
    push_neg at hd
    nlinarith
  have h2 : -1 ≤ d := by
    by_contra hd
    push_neg at hd
    nlinarith
  omega

/-- **A seed cell at offset `w` of block `b`**: it is a seed-frame cell `ρ_k q` of seed shape
whose coordinates differ from `w` by `2H·(b - Y₀)` in the plane, with `b - Y₀ ∈ {-1,0,1}²`. -/
theorem seed_hit {p : Cell}
    (hp : (nD code hcode hseed scalePred decoder).simulator.seedState.1 p ≠ none)
    (b : Macro) (w : Tile.Construction.Model.Scale.Pt)
        (hw : InCube (Tile.Construction.Model.Repr.halfScale code.tiles.length) w)
    (hpw : p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed b)
        w) :
    ∃ (k : Fin 4) (q : Position 3) (d0 d1 : ℤ),
      SeedQ code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).words hcode k) q ∧
      (Tile.Construction.Model.Repr.halfScale code.tiles.length < q 1 →
        (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true) ∧
      d0 = b 0 - Y₀ code hseed 0 ∧ d1 = b 1 - Y₀ code hseed 1 ∧
      (d0 = -1 ∨ d0 = 0 ∨ d0 = 1) ∧ (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) ∧
      rho k q 0 = w.1 + 2 * Tile.Construction.Model.Repr.halfScale code.tiles.length * d0 ∧
      rho k q 1 = w.2.1 + 2 * Tile.Construction.Model.Repr.halfScale code.tiles.length * d1 ∧
      rho k q 2 = w.2.2 := by
  obtain ⟨k, q, hpq, hQ, hm⟩ := seed_cell_cases code hcode hseed scalePred decoder hp
  rw [hpw] at hpq
  have e0 := at_neighbour_eq hpq 0
  have e1 := at_neighbour_eq hpq 1
  have e2 := at_neighbour_eq hpq 2
  simp only [vec, Tile.Construction.Model.ServiceInstallLayout.slice,
      Tile.Construction.Encoding.GridLayout.slice,
    SliceEmbedding.plane2In3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e0 e1 e2
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  have hQ' := hQ
  obtain ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1, -, -⟩, -⟩ := hQ
  obtain ⟨w0, w1, w2⟩ := w
  simp only [InCube] at hw
  simp only at e0 e1 e2 ⊢
  have hr : ∀ i : Fin 3, -(Tile.Construction.Model.Repr.halfScale code.tiles.length + 200) ≤
      rho k q i ∧
      rho k q i ≤ Tile.Construction.Model.Repr.halfScale code.tiles.length + 200 := by
    clear e0 e1 e2 hpq hpw
    intro i
    fin_cases
        k <;> fin_cases
                i <;> simp [rho,
                        Tile.Construction.Seed.MacroSeedCensus.pos] <;> constructor <;> omega
  refine ⟨k, q, _, _, hQ', hm, rfl, rfl, ?_, ?_, by linarith, by linarith, by linarith⟩
  · exact d_cases (by omega) e0 (hr 0).1 (hr 0).2 (by omega) (by omega)
  · exact d_cases (by omega) e1 (hr 1).1 (hr 1).2 (by omega) (by omega)

/-! ## 4. `SeedLaneCoreVacant` -/

open Tile.Construction.Model.ServiceInstallLayout (incoming destination sideStep opp rotSide gX gY)

/-! ## 5. `SeedRetIdle` -/

/-! ## 6. `SeedStarQuiet` -/

/-! ## 7. `SeedQ6Cut`, vacant half: the fed lanes are vacant at the seed -/

/-! ## 8. Input 8 with the static seed facts discharged -/


/-! ## 9. The receipt table: classification of seed receipts (soundness, edge and parity) -/

end Tile.Construction.Seed.StaticFacts
