/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamNativeSelected2
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5SeedInputsNative
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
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
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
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
generated tables (the template boxes used are the committed `P7RegionBounds` checks).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedStaticFacts

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.MacroSeedR5Lane (SideOK sideOK_axis sideOK_lane sideOK_residue half_ge
  Lz_nonneg laneY_eq laneX_eq at_neighbour_eq)
open Tile.Section4.Round3.MacroSeedR5Census (rho laneX laneY lanePath trunk)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_ dirOf)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)

/-! ## 1. Where the native seed's cells are -/

/-- **The seed-frame shape of a seed cell**: `SideOK`, and inside the seed block (`y ≤ H`)
either the bottom lane row `z = -32` on the axis, or the centre column `(0, 0, z)`. -/
def SeedQ (n : ℕ) (w : List Bool) (q : Position 3) : Prop :=
  SideOK n w (q 0) (q 1) (q 2) ∧
    (q 1 ≤ ReprR5.halfScale n → q 0 = 0 ∧ (q 2 = -32 ∨ (q 1 = 0 ∧ -32 ≤ q 2 ∧ q 2 ≤ -14)))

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
      simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
      omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
    omega

theorem seedQ_residue (n : ℕ) {w : List Bool} (hlen : w.length = ScaleR5.wordLengthR5 n)
    {q : Position 3}
    (hq : q ∈ (SeedColumns.seedManifest MacroSeedR5Branch.branchTemplates
      (MacroSeedR5Lane.resOrigin n) w).map (·.position)) :
    SeedQ n w q := by
  refine ⟨sideOK_residue n hlen hq, fun hy => ?_⟩
  exfalso
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, -, e, he, rfl⟩ := SeedColumns.mem_seedManifest.mp hc
  have hb := MacroSeedR5Branch.branchTemplates_bounds _ _ _ e he
  have hy' : (SeedColumns.colCell (MacroSeedR5Lane.resOrigin n) i e).position 1 =
      ReprR5.halfScale n + 97 + e.y := by
    simp [SeedColumns.colCell, SeedColumns.cellPos, MacroSeedR5Lane.resOrigin, SeedColumns.pos,
      MacroSeedR5Census.pos]
  rw [hy'] at hy
  omega

theorem seedQ_axis (n : ℕ) (w : List Bool) {q : Position 3} (h0 : q 0 = 0) (h1 : q 1 = 0)
    (hz0 : -32 ≤ q 2) (hz : q 2 ≤ -14) : SeedQ n w q := by
  have hw := half_ge n
  refine ⟨?_, fun _ => ⟨h0, Or.inr ⟨h1, hz0, hz⟩⟩⟩
  have hL := Lz_nonneg n
  rw [h0, h1]
  exact sideOK_axis n w le_rfl (by omega) hz0 hz

theorem centreRel_coords : MacroSeedR5Program.centreRel 0 = 0 ∧
    MacroSeedR5Program.centreRel 1 = 0 ∧ MacroSeedR5Program.centreRel 2 = -14 :=
  ⟨rfl, rfl, rfl⟩

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The seed block. -/
abbrev Y₀ : Macro := (R5CodeBuilderSeedInput.ofSingleton code hseed).origin

/-- **Every native seed cell**, with its branch: `p = at_ n Y₀ (ρ_k q)` with `q` of seed shape,
and a cell outside the seed block (`y > H`) belongs to an emitted branch. -/
theorem seed_cell_cases {p : Cell}
    (hp : (nD code hcode hseed scalePred decoder).simulator.seedState.1 p ≠ none) :
    ∃ (k : Fin 4) (q : Position 3),
      p = at_ code.tiles.length (R5ServiceInstallLayout.slice.embed (Y₀ code hseed))
        (rho k q 0, rho k q 1, rho k q 2) ∧
      SeedQ code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode k) q ∧
      (ReprR5.halfScale code.tiles.length < q 1 →
        (R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true) := by
  have hrho0 : ∀ q : Position 3, rho 0 q = q := by
    intro q; funext i; fin_cases i <;> rfl
  have hlen := (R5CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode
  have hsim : (nD code hcode hseed scalePred decoder).simulator.seedState.1 =
      (nD code hcode hseed scalePred decoder).program.decodeSeed
        Tile.Section4.U4.R5Platform.tileIndex := rfl
  rw [hsim] at hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hτ
  rw [R5TakeAuthNative.native_program_seed code hcode hseed scalePred decoder,
    MacroSeedR5Program.r5SeedList, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · refine ⟨0, MacroSeedR5Program.centreRel, ?_, ?_, fun h => absurd h ?_⟩
    · rw [← hpos, MacroSeedR5Program.position_posCode, MacroSeedR5Lane.placeR5_eq_at, hrho0]
      rfl
    · exact seedQ_axis _ _ centreRel_coords.1 centreRel_coords.2.1
        (by rw [centreRel_coords.2.2]; omega) (by rw [centreRel_coords.2.2])
    · have := half_ge code.tiles.length
      have := Lz_nonneg code.tiles.length
      have h1 := centreRel_coords.2.1
      omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hp' : p = at_ code.tiles.length (R5ServiceInstallLayout.slice.embed (Y₀ code hseed))
        (r 0, r 1, r 2) := by
      rw [← hpos, MacroSeedR5Program.position_posCode, MacroSeedR5Lane.placeR5_eq_at]
      rfl
    unfold MacroSeedR5Program.seedRelM at hr
    rcases List.mem_append.mp hr with ht | hr
    · unfold trunk at ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hj' := List.mem_range.mp hj
      refine ⟨0, _, by rw [hp', hrho0], seedQ_axis _ _ rfl rfl
        (by simp only [MacroSeedR5Census.pos, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; omega)
        (by simp only [MacroSeedR5Census.pos, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; omega), fun h => ?_⟩
      exfalso
      have := half_ge code.tiles.length
      simp only [MacroSeedR5Census.pos, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at h
      have := Lz_nonneg code.tiles.length
      omega
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
      by_cases hm : (R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true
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
    (b : Macro) (w : ScaleR5.Pt) (hw : InCube (ReprR5.halfScale code.tiles.length) w)
    (hpw : p = at_ code.tiles.length (R5ServiceInstallLayout.slice.embed b) w) :
    ∃ (k : Fin 4) (q : Position 3) (d0 d1 : ℤ),
      SeedQ code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode k) q ∧
      (ReprR5.halfScale code.tiles.length < q 1 →
        (R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true) ∧
      d0 = b 0 - Y₀ code hseed 0 ∧ d1 = b 1 - Y₀ code hseed 1 ∧
      (d0 = -1 ∨ d0 = 0 ∨ d0 = 1) ∧ (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) ∧
      rho k q 0 = w.1 + 2 * ReprR5.halfScale code.tiles.length * d0 ∧
      rho k q 1 = w.2.1 + 2 * ReprR5.halfScale code.tiles.length * d1 ∧
      rho k q 2 = w.2.2 := by
  obtain ⟨k, q, hpq, hQ, hm⟩ := seed_cell_cases code hcode hseed scalePred decoder hp
  rw [hpw] at hpq
  have e0 := at_neighbour_eq hpq 0
  have e1 := at_neighbour_eq hpq 1
  have e2 := at_neighbour_eq hpq 2
  simp only [vec, R5ServiceInstallLayout.slice, Paper.GridLayout.slice,
    SliceEmbedding.plane2In3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e0 e1 e2
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  have hQ' := hQ
  obtain ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1, -, -⟩, -⟩ := hQ
  obtain ⟨w0, w1, w2⟩ := w
  simp only [InCube] at hw
  simp only at e0 e1 e2 ⊢
  have hr : ∀ i : Fin 3, -(ReprR5.halfScale code.tiles.length + 200) ≤ rho k q i ∧
      rho k q i ≤ ReprR5.halfScale code.tiles.length + 200 := by
    clear e0 e1 e2 hpq hpw
    intro i
    fin_cases k <;> fin_cases i <;> simp [rho, MacroSeedR5Census.pos] <;> constructor <;> omega
  refine ⟨k, q, _, _, hQ', hm, rfl, rfl, ?_, ?_, by linarith, by linarith, by linarith⟩
  · exact d_cases (by omega) e0 (hr 0).1 (hr 0).2 (by omega) (by omega)
  · exact d_cases (by omega) e1 (hr 1).1 (hr 1).2 (by omega) (by omega)

/-! ## 4. `SeedLaneCoreVacant` -/

open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination sideStep opp rotSide gX gY)

/-- The lane chain-frame box is in the cube. -/
theorem lanePt_inCube {q' : Position 3}
    (hb : -98 ≤ q' 0 ∧ q' 0 ≤ 32 * (R5PayloadScale.r5C code.tiles.length : ℤ) + 63 ∧
      -1 ≤ q' 1 ∧ q' 1 ≤ 26 ∧ -18 ≤ q' 2 ∧ q' 2 ≤ 7) (s : Side) :
    InCube (ReprR5.halfScale code.tiles.length) (R5LaneR5.lanePt code.tiles.length s q') := by
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  refine P7RegionOwned.box_inCube (C := R5PayloadScale.r5C code.tiles.length) (K := 0)
    ⟨?_, by simpa using (P7RegionOwned.scale_facts code.tiles.length).2.2.2, by omega, by omega,
      by omega, by omega, by omega, by omega⟩ s
  unfold Lz; omega

/-- **The arithmetic core of `SeedLaneCoreVacant`** (pure integers): a seed-frame cell `ρ_k q`
of seed shape never equals a lane-box cell of the receiver of side `s` of a block at offset
`(d0, d1) ∈ {-1,0,1}²`, unless the receiver faces the seed block on an emitted branch. -/
theorem lane_core_arith (s k : Fin 4) {H L C h q0 q1 q2 x0 x1 x2 d0 d1 : ℤ}
    (hH : 32 * L + 671 ≤ H) (hHh : H = 17 * h + 170) (hhL : 32 * L + 501 ≤ 17 * h) (hL : 0 ≤ L)
    (hCL : C + 2 = L)
    (hx0 : -(32 * L) - 58 ≤ q0) (hx1 : q0 ≤ 0) (hy0 : 0 ≤ q1) (hy1 : q1 ≤ H + 122)
    (hz0 : -32 ≤ q2) (hz1 : q2 ≤ 18)
    (hin : q1 ≤ H → q0 = 0 ∧ (q2 = -32 ∨ (q1 = 0 ∧ -32 ≤ q2 ∧ q2 ≤ -14)))
    (b0 : -98 ≤ x0) (b1 : x0 ≤ 32 * C + 63) (b2 : -1 ≤ x1) (b3 : x1 ≤ 26) (b4 : -18 ≤ x2)
    (b5 : x2 ≤ 7)
    (hd0c : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) (hd1c : d1 = -1 ∨ d1 = 0 ∨ d1 = 1)
    (hface : d0 = -((dirOf s).1) → d1 = -((dirOf s).2.1) → H < q1 →
      k ≠ MacroSeedR5Lane.sideIdx (opp s))
    (e : (rho k (MacroSeedR5Census.pos q0 q1 q2) 0, rho k (MacroSeedR5Census.pos q0 q1 q2) 1,
        rho k (MacroSeedR5Census.pos q0 q1 q2) 2) =
      ((rotSide (opp s) (-32 * L - 18 + x0 + 1, -17 * h - 55 + x1 - 1, x2)).1 + 2 * H * d0,
        (rotSide (opp s) (-32 * L - 18 + x0 + 1, -17 * h - 55 + x1 - 1, x2)).2.1 + 2 * H * d1,
        (rotSide (opp s) (-32 * L - 18 + x0 + 1, -17 * h - 55 + x1 - 1, x2)).2.2)) :
    False := by
  by_cases hy : q1 ≤ H
  · obtain ⟨hq0, hq2⟩ := hin hy
    clear hface hin
    fin_cases s <;> fin_cases k <;>
      simp [rho, MacroSeedR5Census.pos, rotSide, opp] at e <;>
      rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega
  · clear hin
    fin_cases s <;> fin_cases k <;>
      simp [rho, MacroSeedR5Census.pos, rotSide, opp, dirOf, MacroSeedR5Lane.sideIdx] at e hface <;>
      rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega

/-! ## 5. `SeedRetIdle` -/

section Ret

open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.P7RegionBounds (boxB_mem box_h box_aP box_astop box_bin box_bP box_bstop
  box_cprime)
open Tile.Section4.Round3.QT (rhoPow)
open Tile.Section4.Round3.R5RetNativeJ (rotP)

/-- **RET cells low enough to meet the centre column are off it**: a walk cell at height
`≤ 0` (relative to the claim) has `x ≤ 1`, while the claim column is at `x = 32n + 49`. -/
theorem walk_low_x {n m : ℕ} {c : PassDriverReturnGenerated.Cell}
    (h : c ∈ cellsWA n m ++ cellsWB m) (hz : c.2.2 ≤ 0) : c.1 ≤ 1 := by
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [PassDriverReturn.addCell, aAnchor] at hz ⊢
      omega
    · have := boxB_mem box_aP hx
      simp only [PassDriverReturn.addCell, aAnchor] at hz ⊢
      omega
    · have := boxB_mem box_astop hx
      simp only [PassDriverReturn.addCell, aAnchor] at hz ⊢
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [PassDriverReturn.addCell, bAnchor] at hz ⊢
      omega
    · have := boxB_mem box_bP hx
      simp only [PassDriverReturn.addCell, bAnchor] at hz ⊢
      omega
    · have := boxB_mem box_bstop hx
      simp only [PassDriverReturn.addCell, bAnchor] at hz ⊢
      omega
    · have := boxB_mem box_cprime hx
      simp only [PassDriverReturn.addCell, bAnchor] at hz ⊢
      omega

/-- **The arithmetic core of `SeedRetIdle`**: a seed-frame cell of seed shape is never the
RET cell `(0,0,-14) + R_s (A, B, z)` of a block at offset `(d0, d1)`, where `(A, B, z)` is a
walk cell relative to the claim (`A ∈ [-(32M+52), 0]`, `B ∈ [-(17h+43), 0]`,
`z ∈ [-1, 12]`, and `A ≠ 0` when `z ≤ 0`). -/
theorem ret_arith (s k : Fin 4) {H L h M q0 q1 q2 A B z d0 d1 : ℤ}
    (hH : 32 * L + 671 ≤ H) (hHh : H = 17 * h + 170) (hL : 0 ≤ L) (hM : M + 1 ≤ L)
    (hx0 : -(32 * L) - 58 ≤ q0) (hx1 : q0 ≤ 0) (hy0 : 0 ≤ q1) (hy1 : q1 ≤ H + 122)
    (hz0 : -32 ≤ q2) (hz1 : q2 ≤ 18)
    (hin : q1 ≤ H → q0 = 0 ∧ (q2 = -32 ∨ (q1 = 0 ∧ -32 ≤ q2 ∧ q2 ≤ -14)))
    (hA0 : -(32 * M + 52) ≤ A) (hA1 : A ≤ 0) (hB0 : -(17 * h + 43) ≤ B) (hB1 : B ≤ 0)
    (hzl : -1 ≤ z) (hzh : z ≤ 12) (hcol : z ≤ 0 → A ≠ 0)
    (hd0c : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) (hd1c : d1 = -1 ∨ d1 = 0 ∨ d1 = 1)
    (e : (rho k (MacroSeedR5Census.pos q0 q1 q2) 0, rho k (MacroSeedR5Census.pos q0 q1 q2) 1,
        rho k (MacroSeedR5Census.pos q0 q1 q2) 2) =
      (rotP 2 s (MacroSeedR5Census.pos A B z) 0 + 2 * H * d0,
        rotP 2 s (MacroSeedR5Census.pos A B z) 1 + 2 * H * d1, -14 + z)) :
    False := by
  by_cases hy : q1 ≤ H
  · obtain ⟨hq0, hq2⟩ := hin hy
    clear hin
    fin_cases s <;> fin_cases k <;>
      simp [rho, MacroSeedR5Census.pos, rotP, rhoPow, QT.comp, QT.rho,
        QuarterTurn.rotatePosition] at e <;>
      rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega
  · clear hin
    fin_cases s <;> fin_cases k <;>
      simp [rho, MacroSeedR5Census.pos, rotP, rhoPow, QT.comp, QT.rho,
        QuarterTurn.rotatePosition] at e <;>
      rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega

/-- The quarter-turn components are signed swaps. -/
theorem rotP_comp (s : Fin 4) (A B z : ℤ) :
    (rotP 2 s (MacroSeedR5Census.pos A B z) 0 = A ∨ rotP 2 s (MacroSeedR5Census.pos A B z) 0 = -A ∨
      rotP 2 s (MacroSeedR5Census.pos A B z) 0 = B ∨ rotP 2 s (MacroSeedR5Census.pos A B z) 0 = -B) ∧
    (rotP 2 s (MacroSeedR5Census.pos A B z) 1 = A ∨ rotP 2 s (MacroSeedR5Census.pos A B z) 1 = -A ∨
      rotP 2 s (MacroSeedR5Census.pos A B z) 1 = B ∨ rotP 2 s (MacroSeedR5Census.pos A B z) 1 = -B) ∧
    rotP 2 s (MacroSeedR5Census.pos A B z) 2 = z := by
  fin_cases s <;>
    simp [MacroSeedR5Census.pos, rotP, rhoPow, QT.comp, QT.rho, QuarterTurn.rotatePosition]

/-- Translating a block point. -/
theorem translate_at (n : ℕ) (Q : Position 3) (w : ScaleR5.Pt) (u : Position 3) :
    Position.translate (at_ n Q w) u = at_ n Q (w.1 + u 0, w.2.1 + u 1, w.2.2 + u 2) := by
  funext i
  fin_cases i <;> simp [at_, vec, Position.translate] <;> ring

/-- Translating a block point (vector first). -/
theorem translate_at' (n : ℕ) (Q : Position 3) (w : ScaleR5.Pt) (u : Position 3) :
    Position.translate u (at_ n Q w) = at_ n Q (w.1 + u 0, w.2.1 + u 1, w.2.2 + u 2) := by
  funext i
  fin_cases i <;> simp [at_, vec, Position.translate] <;> ring

end Ret

/-! ## 6. `SeedStarQuiet` -/

theorem step_bound (f : Direction 3) (i : Fin 3) : -1 ≤ f.step i ∧ f.step i ≤ 1 := by
  unfold Direction.step
  by_cases h : i = f.axis
  · subst h
    rw [Pi.single_eq_same]
    cases f.sign <;> simp [AxisSign.coefficient]
  · rw [Pi.single_eq_of_ne h]
    omega

/-- **The arithmetic core of `SeedStarQuiet`**: a seed-frame cell of seed shape at a point
within one step of the centre `(0,0,-14)` of a block at offset `(d0, d1)` forces `d = 0`. -/
theorem star_arith (k : Fin 4) {H L q0 q1 q2 u0 u1 d0 d1 : ℤ}
    (hH : 32 * L + 671 ≤ H) (hL : 0 ≤ L)
    (hx0 : -(32 * L) - 58 ≤ q0) (hx1 : q0 ≤ 0) (hy0 : 0 ≤ q1) (hy1 : q1 ≤ H + 122)
    (hu0 : -1 ≤ u0 ∧ u0 ≤ 1) (hu1 : -1 ≤ u1 ∧ u1 ≤ 1)
    (hd0c : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) (hd1c : d1 = -1 ∨ d1 = 0 ∨ d1 = 1)
    (e0 : rho k (MacroSeedR5Census.pos q0 q1 q2) 0 = u0 + 2 * H * d0)
    (e1 : rho k (MacroSeedR5Census.pos q0 q1 q2) 1 = u1 + 2 * H * d1) :
    d0 = 0 ∧ d1 = 0 := by
  fin_cases k <;> simp [rho, MacroSeedR5Census.pos] at e0 e1 <;>
    rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega

/-! ## 7. `SeedQ6Cut`, vacant half: the fed lanes are vacant at the seed -/

section Q6Vacant

open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination sideStep opp rotSide gX gY)

/-- A station's placed moves are row moves. -/
theorem placed_sub_rowMoves {QL : Type} [DecidableEq QL] (Q : Driver 3 QL) :
    ∀ (s : Q.State) (w : List Bool) (t : Q.State × Bool × List Bool), t ∈ Q.stations s w →
      ∀ m ∈ Q.placed t.1 t.2.1 t.2.2.length, m ∈ R5LaneR5.rowMoves Q s w
  | _, [], t, ht, _, _ => by simp at ht
  | s, b :: w, t, ht, m, hm => by
      rw [Driver.stations_cons, List.mem_cons] at ht
      show m ∈ Q.placed s b w.length ++ R5LaneR5.rowMoves Q (Q.step s b) w
      rcases ht with rfl | ht
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (placed_sub_rowMoves Q _ w t ht m hm)

end Q6Vacant

/-! ## 8. Input 8 with the static seed facts discharged -/


/-! ## 9. The receipt table: classification of seed receipts (soundness, edge and parity) -/

section Receipt

open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination receivingSide opp gateCell)
open Tile.Section4.Round3.R5ServiceGate (Receipt)
open Tile.Section4.Round3.R5ServiceModel (pubReceipt)

/-- **Every occupied gate cell of the seed belongs to an edge out of the seed block.** -/
theorem seed_gate_sender {e : Edge}
    (h : (nD code hcode hseed scalePred decoder).simulator.seedState.1
      (gateCell code.tiles.length e.1 e.2) ≠ none) :
    e.1 = Y₀ code hseed := by
  by_contra hne
  set b := destination e
  set s := receivingSide e
  have hinc : incoming b s = e := R5ServiceInstallLayout.incoming_destination e
  set q' : Position 3 := Checker.TreeStock.pos (-1) 1 0 with hq'
  have hg : gateCell code.tiles.length e.1 e.2 = R5LaneR5.laneCell code.tiles.length e q' :=
    (R5LaneR5.laneCell_gate _ e rfl rfl rfl).symm
  rw [hg, ← hinc] at h
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  have hbx : -98 ≤ q' 0 ∧ q' 0 ≤ 32 * (R5PayloadScale.r5C code.tiles.length : ℤ) + 63 ∧
      -1 ≤ q' 1 ∧ q' 1 ≤ 26 ∧ -18 ≤ q' 2 ∧ q' 2 ≤ 7 := by
    simp only [hq', Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    omega
  have hdest := (R5ServiceInstallLayout.destination_incoming b s).1
  have hpw : R5LaneR5.laneCell code.tiles.length (incoming b s) q' =
      at_ code.tiles.length (R5ServiceInstallLayout.slice.embed b)
        (R5LaneR5.lanePt code.tiles.length (incoming b s).2 q') := by
    unfold R5LaneR5.laneCell; rw [hdest]
  obtain ⟨k, q, d0, d1, hQ, hm, hd0, hd1, hd0c, hd1c, e0, e1, e2⟩ :=
    seed_hit code hcode hseed scalePred decoder h b _ (lanePt_inCube code hbx _) hpw
  have hface : d0 = -((dirOf s).1) → d1 = -((dirOf s).2.1) →
      ReprR5.halfScale code.tiles.length < q 1 → k ≠ MacroSeedR5Lane.sideIdx (opp s) := by
    intro h0 h1 _ _
    apply hne
    rw [← hinc]
    show Position.translate (R5ServiceInstallLayout.sideStep s) b = Y₀ code hseed
    funext i
    fin_cases i <;> simp [Position.translate, R5ServiceInstallLayout.sideStep] <;> omega
  have hsc := P7RegionOwned.scale_facts code.tiles.length
  have hCL : (R5PayloadScale.r5C code.tiles.length : ℤ) + 2 = Lz code.tiles.length := by
    unfold Lz; omega
  have hqpos : q = MacroSeedR5Census.pos (q 0) (q 1) (q 2) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1, -, -⟩, hin⟩ := hQ
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbx
  rw [hqpos] at e0 e1 e2
  exact lane_core_arith s k (half_ge _) hsc.1 hsc.2.1 hsc.2.2.1 hCL hx0 hx1 hy0 hy1 hz0 hz1 hin
    b0 b1 b2 b3 b4 b5 hd0c hd1c hface (Prod.ext e0 (Prod.ext e1 e2))

end Receipt

end Tile.Section4.Round3.R5SeedStaticFacts

#print axioms Tile.Section4.Round3.R5SeedStaticFacts.seed_gate_sender