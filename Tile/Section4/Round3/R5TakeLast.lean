/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CommitLegal
public import Tile.Section4.Round3.R5SelectSites
public import Tile.Section4.Round3.R5ServiceModel
public import Tile.ATAM.FiniteWindow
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
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# take_last from two enabling premises (the source analysis C3–C6; BOARD P9/P15, I2)

`R5CommitLegal.TakeLastPositional` asks, at every producible state, that a SELECT take at
the in-range station `k` of side `d` of block `b` come with an occupied centre and, if
that centre gates `d`, occupied earlier stations.  This file reduces it to two
**one-step** premises about enabled placements (the smallest form: they speak only of the
state in which a take is attachable, never of a producible history):

* `ClaimBeforeSelect` (C3): whenever a take type of `(d, k)` is attachable at the station
  cell of `(b, d, k)`, the centre of `b` is occupied;
* `InOrderScan` (C4/C5): whenever it is attachable and the centre gates `d`, every
  earlier station `j < k` of `(b, d)` is occupied;
* `SeedTakeReady`: the seed satisfies the same for the takes it contains (the macroseed
  has none: its only centre-plane cell is `SEEDC`, `MacroSeedR5Census`).

Both premises quantify over **every** attachable take-type placement at a station cell,
whoever would place it, so C6 (no foreign writes at station cells) is part of their
discharge, not a separate hypothesis.  The persistence step (`persist_of_enabled`, generic
ATAM: a monotone property that holds whenever a tile of a class is attachable holds for
every such tile in every producible state, finite or limit) and the derivation
(`takeLast_of_enabled`) are proved.

## Geometry, every `n` (for the C6 discharge)

* `station_ne_station_side`: in-range station cells of different sides of one block are
  different cells (native `x < 0`, `y = -a + 17 < 0`; quarter turns separate them);
* `station_centred`: the centred coordinates of the station cell are
  `rotQn d (commitNative n k)`;
* `station_deep`: every in-range station cell is at receiver depth `≥ 130` from all four
  faces (`y = -a + 17 = -(c/2) + 130`, `|x| ≤ 32L + 17 - 32·131 < c/2 - 130`);
* `station_not_cross`: hence no sender crossing cell (receiver depth `≤ 122`,
  `R5ServiceModel.transit_depth_le`) of any block is a station cell of any block
  (`R5ServiceModel.cross_not_recv_of_deep`).

What remains of C6 is same-block: no other job of block `b` (another side's SELECT,
Q6SER, RET, C'/D', RACE, FUP/FAN/OUT) enables a take type at a station cell.  Cells of
other sides are different cells (`station_ne_station_side`); the other families' cells
need the in-block writer table (I2 `R5Writers.recvOwn`), not yet split by family.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TakeLast

open Tile.ATAM Tile.Geometry

/-! ## 1. Persistence of enabling facts -/

section Persist

variable {SL : Type} [DecidableEq SL]

/-- **Persistence**: `Q p τ` is monotone in the assembly; it holds at the seed for the
seed's `T`-tiles and holds whenever a `T`-tile is attachable. Then every `T`-tile of
every producible state satisfies it. -/
theorem persist_of_enabled (S : System 3 SL)
    (T : Position 3 → TileType 3 (GluePort SL) → Prop)
    (Q : Position 3 → TileType 3 (GluePort SL) → RawAssembly 3 (GluePort SL) → Prop)
    (hmono : ∀ p τ x y, Q p τ x → Configuration.IsSubconfiguration x y → Q p τ y)
    (hseed : ∀ p τ, S.seed p = some τ → T p τ → Q p τ S.seed)
    (hen : ∀ x : S.State, S.Producible x → ∀ p τ, T p τ → S.CanAttach x p τ → Q p τ x.1)
    {st : S.State} (hst : S.Producible st) (p : Position 3)
    (τ : TileType 3 (GluePort SL)) (hp : st.1 p = some τ) (hT : T p τ) : Q p τ st.1 := by
  have key : ∀ y : S.State, S.FiniteProduces S.seedState y →
      ∀ (q : Position 3) (σ : TileType 3 (GluePort SL)), y.1 q = some σ → T q σ → Q q σ y.1 := by
    intro y hy
    change Relation.ReflTransGen S.OneStep S.seedState y at hy
    induction hy with
    | refl => exact hseed
    | @tail a c ha hac ih =>
        have hsub := hac.isSubconfiguration S
        obtain ⟨r, t, hcan, rfl⟩ := (S.oneStep_iff_exists_canAttach a c).1 hac
        intro q σ hq hσ
        by_cases hqr : q = r
        · subst hqr
          rw [S.attachState_val, Configuration.place_same] at hq
          cases hq
          exact hmono _ _ _ _ (hen a (System.FiniteProduces.toProduces S ha) q t hσ hcan) hsub
        · rw [S.attachState_val, Configuration.place_of_ne _ _ hqr] at hq
          exact hmono _ _ _ _ (ih q σ hq hσ) hsub
  obtain ⟨fin, hfin, hsub, hagree⟩ := S.finite_window {p} hst
  exact hmono _ _ _ _ (key fin hfin p τ (by rw [hagree p (by simp)]; exact hp) hT) hsub

end Persist

/-! ## 2. take_last -/

section TakeLast

open Tile.Simulation
open Tile.Section4.Round3.CommitDecoder

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type} {code : CanonicalTargetCode 2}
  (S : System 3 SL)
  (Lp : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- The readiness a take of `(b, d, k)` needs, read in an assembly `x`. -/
def Ready (x : RawAssembly 3 (GluePort SL)) (b : Position 3) (d : Side) (k : ℕ) : Prop :=
  ∃ σ, x (Blocks.cellOf scale b Lp.center) = some σ ∧
    (Lp.sideOf σ = some d → ∀ j < k, ∃ ρ, x (Blocks.cellOf scale b (Lp.station d j)) = some ρ)

/-- **C3, claim before SELECT**: an attachable take has an occupied centre. -/
def ClaimBeforeSelect : Prop :=
  ∀ x : S.State, S.Producible x → ∀ (b : Position 3) (d : Side) (k : ℕ) τ,
    k < Lp.entryCount d → Lp.IsTake d k τ →
      S.CanAttach x (Blocks.cellOf scale b (Lp.station d k)) τ →
        ∃ σ, x.1 (Blocks.cellOf scale b Lp.center) = some σ

/-- **C4/C5, in-order scan**: an attachable take behind a centre gating its side has every
earlier station of that side occupied. -/
def InOrderScan : Prop :=
  ∀ x : S.State, S.Producible x → ∀ (b : Position 3) (d : Side) (k : ℕ) τ σ,
    k < Lp.entryCount d → Lp.IsTake d k τ →
      S.CanAttach x (Blocks.cellOf scale b (Lp.station d k)) τ →
        x.1 (Blocks.cellOf scale b Lp.center) = some σ → Lp.sideOf σ = some d →
          ∀ j < k, ∃ ρ, x.1 (Blocks.cellOf scale b (Lp.station d j)) = some ρ

/-- The seed's own takes are ready. -/
def SeedTakeReady : Prop :=
  ∀ (b : Position 3) (d : Side) (k : ℕ) τ, k < Lp.entryCount d → Lp.IsTake d k τ →
    S.seed (Blocks.cellOf scale b (Lp.station d k)) = some τ → Ready Lp S.seed b d k

omit [DecidableEq SL] in
theorem ready_mono {x y : RawAssembly 3 (GluePort SL)} (hxy : Configuration.IsSubconfiguration x y)
    {b : Position 3} {d : Side} {k : ℕ} (h : Ready Lp x b d k) : Ready Lp y b d k := by
  obtain ⟨σ, hσ, hs⟩ := h
  refine ⟨σ, hxy _ _ hσ, fun hd j hj => ?_⟩
  obtain ⟨ρ, hρ⟩ := hs hd j hj
  exact ⟨ρ, hxy _ _ hρ⟩

/-- **take_last from the two enabling premises.** -/
theorem takeLast_of_enabled (hclaim : ClaimBeforeSelect S Lp) (hscan : InOrderScan S Lp)
    (hseed : SeedTakeReady S Lp) : R5CommitLegal.TakeLastPositional S Lp := by
  intro st hst b d k τ hk hτ htake
  -- hτ : the take tile is at the station; htake : it is a take type
  let T : Position 3 → TileType 3 (GluePort SL) → Prop := fun p τ =>
    p = Blocks.cellOf scale b (Lp.station d k) ∧ Lp.IsTake d k τ
  let Q : Position 3 → TileType 3 (GluePort SL) → RawAssembly 3 (GluePort SL) → Prop :=
    fun _ _ x => Ready Lp x b d k
  have hR : Ready Lp st.1 b d k := by
    refine persist_of_enabled S T Q (fun _ _ _ _ h hxy => ready_mono Lp hxy h) ?_ ?_ hst
      (Blocks.cellOf scale b (Lp.station d k)) τ hτ ⟨rfl, htake⟩
    · rintro p τ' hp ⟨rfl, hτ'⟩
      exact hseed b d k τ' hk hτ' hp
    · rintro x hx p τ' ⟨rfl, hτ'⟩ hcan
      obtain ⟨σ, hσ⟩ := hclaim x hx b d k τ' hk hτ' hcan
      exact ⟨σ, hσ, fun hd => hscan x hx b d k τ' σ hk hτ' hcan hσ hd⟩
  obtain ⟨σ, hσ, hs⟩ := hR
  refine ⟨⟨σ, hσ⟩, fun σ' hσ' hd => ?_⟩
  have : σ' = σ := by
    have h1 : Blocks.extract scale st.1 b Lp.center = some σ := hσ
    rw [h1] at hσ'
    exact (Option.some.inj hσ').symm
  subst this
  exact hs hd

end TakeLast

/-! ## 3. Station geometry, every `n` -/

section Geometry

open Tile.Section4.Round3.R5SelectSites
open Tile.Section4.Round3.RetentionR5Home (Lz hz)

/-- Every in-range native station has `x ≤ -17`, `x ≥ -(32L+17) + 32·131`, `y = -a + 17`. -/
theorem commitNative_coords (n k : ℕ) (hk : k < siteCount n) :
    commitNative n k 1 = -(ScaleR5.radiusR5 n : ℤ) + 17 ∧ commitNative n k 2 = 0 ∧
      -(32 * Lz n + 17) + 32 * 131 ≤ commitNative n k 0 ∧ commitNative n k 0 ≤ -17 := by
  have hle := siteBit_add_le_wordLength n (ScaleR5.widths n).1 (ScaleR5.widths n).2 k hk
  have hL : ScaleR5.wordLengthR5 n =
      ScaleR5.wordLength n (ScaleR5.widths n).1 (ScaleR5.widths n).2 := rfl
  rw [← hL] at hle
  have h131 : 131 ≤ siteBit n (ScaleR5.widths n).1 k := by unfold siteBit; omega
  simp only [commitNative, ReprR5.selectCommitRel, Tile.Section4.Round3.PassDriverRaceGenerated.pos,
    Lz]
  refine ⟨by simp; ring, by simp, by simp; omega, by simp; omega⟩

/-- Deep from all four faces. -/
def Deep (n : ℕ) (w : Position 3) : Prop :=
  130 ≤ ReprR5.halfScale n + w 0 ∧ 130 ≤ ReprR5.halfScale n + w 1 ∧
    130 ≤ ReprR5.halfScale n - w 0 ∧ 130 ≤ ReprR5.halfScale n - w 1

theorem deep_rotQ {n : ℕ} {w : Position 3} (h : Deep n w) : Deep n (rotQ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Deep, rotQ, Tile.Section4.Round3.PassDriverRaceGenerated.pos]
  simp
  omega

theorem deep_rotQn {n : ℕ} (j : ℕ) {w : Position 3} (h : Deep n w) : Deep n (rotQn j w) := by
  unfold rotQn
  induction j % 4 generalizing w with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (deep_rotQ h)

theorem commitNative_deep (n k : ℕ) (hk : k < siteCount n) : Deep n (commitNative n k) := by
  obtain ⟨hy, -, hx1, hx2⟩ := commitNative_coords n k hk
  have hH := RetentionR5Home.halfScale_eq n
  have hw := RetentionR5Home.width_lt_half n
  have ha : (ScaleR5.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    have := (ScaleR5.scaleR5_closed_form n).1
    unfold hz; omega
  unfold Deep
  rw [hy]
  omega

theorem station_deep (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Deep n (rotQn d (commitNative n k)) :=
  deep_rotQn _ (commitNative_deep n k hk)

/-- **The centred coordinates of a station cell** are the rotated native cell. -/
theorem station_centred (n : ℕ) (q : Position 3) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    R5ServiceModel.centred n q (Blocks.cellOf (ReprR5.blockScale n) q (station n d k)) =
      ((rotQn d (commitNative n k)) 0, (rotQn d (commitNative n k)) 1,
        (rotQn d (commitNative n k)) 2) := by
  have hb := station_bounded n d k hk
  simp only [R5ServiceModel.centred, Blocks.cellOf, station]
  rw [blockOff_coe_of_bounded hb 0, blockOff_coe_of_bounded hb 1, blockOff_coe_of_bounded hb 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The station cells of block `c`, all sides, in range. -/
def stationCells (n : ℕ) (c : R5Service.Macro) : Set R5Service.Cell :=
  {p | ∃ (d : Fin 4) (k : ℕ), k < siteCount n ∧
    p = Blocks.cellOf (ReprR5.blockScale n) (R5ServiceInstallLayout.slice.embed c) (station n d k)}

/-- **No sender crossing cell is a station cell**, for every `n` (depth 130 > 122). -/
theorem station_not_cross (n : ℕ) (tpl : RetentionR5Home.PassTemplates n) (b c : R5Service.Macro)
    (p : R5Service.Cell) (hb : p ∈ R5ServiceModel.crossCells n tpl b) (hc : p ∈ stationCells n c) :
    False := by
  refine R5ServiceModel.cross_not_recv_of_deep (stationCells n) ?_ ?_ hb hc
  · rintro c p ⟨d, k, -, rfl⟩
    exact Blocks.blockIndex_cellOf _ _ _
  · rintro c f p ⟨d, k, hk, rfl⟩
    rw [station_centred n _ d k hk]
    obtain ⟨h1, h2, h3, h4⟩ := station_deep n d k hk
    fin_cases f <;> simp only [RetentionR5Notch.depthOf] <;> omega

/-- The native station lies strictly left of the axis and below it. -/
theorem commitNative_neg (n k : ℕ) (hk : k < siteCount n) :
    commitNative n k 0 < 0 ∧ commitNative n k 1 < 0 := by
  obtain ⟨hy, -, -, hx2⟩ := commitNative_coords n k hk
  have ha : (ScaleR5.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    have := (ScaleR5.scaleR5_closed_form n).1
    unfold hz; omega
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  omega

theorem rotQn_fin (d : Fin 4) (w : Position 3) :
    rotQn d w = (rotQ^[(d : ℕ)]) w := by
  unfold rotQn
  rw [Nat.mod_eq_of_lt d.isLt]

/-- **Station cells of different sides of one block are different cells**, every `n`. -/
theorem station_ne_station_side (n : ℕ) {d d' : Fin 4} (hdd : d ≠ d') {k k' : ℕ}
    (hk : k < siteCount n) (hk' : k' < siteCount n) : station n d k ≠ station n d' k' := by
  intro h
  have he := blockOff_injOn (station_bounded n d k hk) (station_bounded n d' k' hk') h
  obtain ⟨hx, hy⟩ := commitNative_neg n k hk
  obtain ⟨hx', hy'⟩ := commitNative_neg n k' hk'
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  rw [rotQn_fin, rotQn_fin] at h0 h1
  fin_cases d <;> fin_cases d' <;>
    first
    | exact absurd rfl hdd
    | (simp [rotQ, Tile.Section4.Round3.PassDriverRaceGenerated.pos] at h0 h1; omega)

end Geometry

end Tile.Section4.Round3.R5TakeLast

#print axioms Tile.Section4.Round3.R5TakeLast.persist_of_enabled
#print axioms Tile.Section4.Round3.R5TakeLast.takeLast_of_enabled
#print axioms Tile.Section4.Round3.R5TakeLast.station_deep
#print axioms Tile.Section4.Round3.R5TakeLast.station_centred
#print axioms Tile.Section4.Round3.R5TakeLast.station_not_cross
#print axioms Tile.Section4.Round3.R5TakeLast.station_ne_station_side
