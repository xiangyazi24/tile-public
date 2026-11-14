/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Anchored

/-!
# Pump words

Plan §7.3 ("Pumping") and §7.10 row `ATAM/Paths/Pump` (nodes PUMP1–PUMP4; MW17 Definition
2.4 and Lemma 2.5 as repaired by E1).

Let `P` be a typed path and `i < j < |P|`, with period `d = j − i` and displacement
`Δ = pos P_j − pos P_i`.  The **pump word** `q = P.pumpWord i j` is the `ℕ`-indexed node
sequence

```text
q_n = P_n                                                   (n ≤ i)
q_n = P_(i+1+((n−i−1) mod d)) translated by ⌊(n−i−1)/d⌋ · Δ   (n > i)
```

Translation moves positions only; tile types are copied.

* **PUMP1** (`TypedPath.pumpWord`, `pumpWord_prefix`): the definition; `q[0..j] = P[0..j]`.
  No simplicity, seed avoidance or production is part of the definition.
* **PUMP2** (`pumpWord_period`): `pos q_(n+d) = pos q_n + Δ` for `n ≥ i`, and the full
  typed recurrence `q_(n+d) = q_n + Δ` for `n > i` only.  The typed identity at `n = i` is
  false in general (E1: `q_j = P_j` need not have the type of `P_i`).
* **PUMP3** (`pumpWord_positive`): if the step `P_i → P_(i+1)` goes in direction `e` (seen
  from `P_(i+1)`) and `P_j` carries on its output face `e.opposite` the same glue label as
  `P_i` ("equal oriented output glue"), then every pump node uses a tile of `P` (so lies in
  any set `U` containing `P`'s tiles) and every consecutive pair `q_n, q_(n+1)` is an oriented
  positive core step.  Inside a period the step is a translated original step; at a period
  seam the child is a translate of `P_(i+1)` and the parent a translate of `P_j`, and the
  equal output glue gives the bond originally used at `P_i → P_(i+1)`.  The plan's form
  (both original bonds at `i` and at `j < |P| − 1` in the same direction with the same output
  label) implies these two hypotheses; the bond at `j` itself is not needed.
* **PUMP4** (`pumpWord_maximalPrefixOrRay`): at temperature one, for a seed-anchored `P`:
  either there is a least index `r` at which `q_r` lies on the seed or repeats an earlier
  position (an agreeing repeated position still stops), then `r > j`, the prefixes
  `q[0..r')` that are simple and seed-avoiding are exactly those with `r' ≤ r`, and
  `Q = q[0..r)` is a seed-anchored typed path realised by an exact `PlacementRun` from the
  seed, with `q_r` on the seed or on `Q`; or there is no such index, and `q` is an injective
  seed-avoiding typed ray with a genuine omega production from the seed whose limit is
  exactly seed ∪ q.

## Exported declarations (plan §7.10 row `ATAM/Paths/Pump`)

* `Tile.ATAM.Paths.Node.translate_zero`, `Tile.ATAM.Paths.Node.translate_translate` —
  translation algebra of nodes.
* `Tile.ATAM.Paths.pump_decomp`, `Tile.ATAM.Paths.getElem_of_idx_eq` — index helpers.
* `Tile.ATAM.Paths.TypedPath.pumpVector` — `Δ = pos P_j − pos P_i` [PUMP1].
* `Tile.ATAM.Paths.TypedPath.pumpWord` — the pump word [PUMP1].
* `Tile.ATAM.Paths.TypedPath.pumpWord_eq` — closed form at `i + 1 + (d·s + r)`, `r < d`
  [PUMP1].
* `Tile.ATAM.Paths.TypedPath.pumpWord_prefix` — `q_n = P_n` for `n ≤ j` [PUMP1].
* `Tile.ATAM.Paths.TypedPath.pumpWord_period` — PUMP2.
* `Tile.ATAM.Paths.TypedPath.pumpWord_positive` — PUMP3.
* `Tile.ATAM.Paths.PrefixSimpleAvoiding` — `q[0..r)` is position-simple and vacant in a
  configuration [PUMP4].
* `Tile.ATAM.Paths.TypedPath.pumpWord_maximalPrefixOrRay` — PUMP4.
* Non-vacuity examples in `Tile.ATAM.Paths.Example` (the line system: `P = [1, 2, 3]`,
  `i = 0`, `j = 1`, pump word `1, 2, 3, …`, the ray branch of PUMP4).
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

@[simp]
theorem Node.translate_zero (n : Node d PortState) : n.translate 0 = n := by
  ext <;> simp [Node.translate, Position.translate]

theorem Node.translate_translate (u v : Position d) (n : Node d PortState) :
    (n.translate u).translate v = n.translate (v + u) := by
  ext <;> simp [Node.translate, Position.translate_translate]

/-- Every index after `i` has the closed form of `TypedPath.pumpWord_eq`. -/
theorem pump_decomp {i j n : ℕ} (hij : i < j) (hn : i < n) :
    ∃ s r, r < j - i ∧ n = i + 1 + ((j - i) * s + r) :=
  ⟨(n - i - 1) / (j - i), (n - i - 1) % (j - i), Nat.mod_lt _ (by omega), by
    have := Nat.div_add_mod (n - i - 1) (j - i)
    omega⟩

/-- Rewriting a list index inside `getElem`. -/
theorem getElem_of_idx_eq {α : Type*} (l : List α) {a b : ℕ} (h : a = b) (ha : a < l.length) :
    l[a] = l[b]'(h ▸ ha) := by
  subst h
  rfl

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- The pump displacement `Δ = pos P_j − pos P_i`. -/
def pumpVector (P : TypedPath d law) (i j : ℕ) (hi : i < P.nodes.length)
    (hj : j < P.nodes.length) : Position d :=
  (P.nodes[j]).1 - (P.nodes[i]).1

/-- **PUMP1.** The pump word of `P` between `i < j < |P|` (MW17 Definition 2.4). -/
def pumpWord (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (n : ℕ) : Node d PortState :=
  if hn : n ≤ i then P.nodes[n]'(by omega)
  else
    (P.nodes[i + 1 + (n - i - 1) % (j - i)]'(by
        have := Nat.mod_lt (n - i - 1) (show 0 < j - i by omega)
        omega)).translate
      (((n - i - 1) / (j - i)) • P.pumpVector i j (by omega) hj)

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

theorem pumpWord_of_le {n : ℕ} (hn : n ≤ i) :
    P.pumpWord i j hij hj n = P.nodes[n]'(by omega) := by
  unfold pumpWord
  rw [dif_pos hn]

/-- Closed form of the pump word after `i`. -/
theorem pumpWord_eq (s r : ℕ) (hr : r < j - i) :
    P.pumpWord i j hij hj (i + 1 + ((j - i) * s + r)) =
      (P.nodes[i + 1 + r]'(by omega)).translate
        (s • P.pumpVector i j (by omega) hj) := by
  unfold pumpWord
  rw [dif_neg (by omega)]
  have hm : i + 1 + ((j - i) * s + r) - i - 1 = (j - i) * s + r := by omega
  have hmod : ((j - i) * s + r) % (j - i) = r := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr
  have hdiv : ((j - i) * s + r) / (j - i) = s := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  simp only [hm, hmod, hdiv]

/-- **PUMP1.** The pump word starts with `P[0..j]`. -/
theorem pumpWord_prefix {n : ℕ} (hn : n ≤ j) :
    P.pumpWord i j hij hj n = P.nodes[n]'(by omega) := by
  by_cases hni : n ≤ i
  · exact P.pumpWord_of_le i j hij hj hni
  · have h := P.pumpWord_eq i j hij hj 0 (n - i - 1) (by omega)
    have hidx : i + 1 + ((j - i) * 0 + (n - i - 1)) = n := by omega
    simp only [hidx, zero_nsmul, Node.translate_zero] at h
    rw [h]
    exact getElem_of_idx_eq _ (by omega) _

theorem pumpVector_add :
    Position.translate (P.pumpVector i j (by omega) hj) (P.nodes[i]'(by omega)).1 =
      (P.nodes[j]).1 := by
  unfold pumpVector Position.translate
  exact sub_add_cancel _ _

/-- **PUMP2 (Lemma 2.5 repaired).** Positions recur with period `d = j − i` and vector `Δ`
from index `i` on; full typed nodes recur only from index `i + 1` on. -/
theorem pumpWord_period :
    (∀ n, i ≤ n → (P.pumpWord i j hij hj (n + (j - i))).1 =
        Position.translate (P.pumpVector i j (by omega) hj) (P.pumpWord i j hij hj n).1) ∧
      ∀ n, i < n → P.pumpWord i j hij hj (n + (j - i)) =
        (P.pumpWord i j hij hj n).translate (P.pumpVector i j (by omega) hj) := by
  have htyped : ∀ n, i < n → P.pumpWord i j hij hj (n + (j - i)) =
      (P.pumpWord i j hij hj n).translate (P.pumpVector i j (by omega) hj) := by
    intro n hn
    rcases pump_decomp hij hn with ⟨s, r, hr, rfl⟩
    have hidx : i + 1 + ((j - i) * s + r) + (j - i) = i + 1 + ((j - i) * (s + 1) + r) := by
      rw [Nat.mul_succ]
      omega
    rw [hidx, P.pumpWord_eq i j hij hj (s + 1) r hr, P.pumpWord_eq i j hij hj s r hr,
      Node.translate_translate, succ_nsmul, add_comm]
  refine ⟨?_, htyped⟩
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · rw [show i + (j - i) = j by omega, P.pumpWord_prefix i j hij hj (le_refl j),
      P.pumpWord_of_le i j hij hj (le_refl i)]
    exact (P.pumpVector_add i j hij hj).symm
  · rw [htyped n hn]
    rfl

/-- **PUMP3 (positive seams).**  Suppose the original step `P_i → P_(i+1)` has direction
`e` (seen from the child) and `P_j` carries on face `e.opposite` the glue label of `P_i`.
Then every pump node has the tile type of a node of `P` (so lies in `U` whenever all tiles of
`P` do), and every consecutive pair of the pump word is an oriented positive core step. -/
theorem pumpWord_positive (U : Set (TileType d PortState)) (hU : ∀ n ∈ P.nodes, n.2 ∈ U)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite) :
    (∀ n, (P.pumpWord i j hij hj n).2 ∈ U) ∧
      ∀ n, PositiveRouteStep law (P.pumpWord i j hij hj n) (P.pumpWord i j hij hj (n + 1)) := by
  refine ⟨?_, ?_⟩
  · intro n
    unfold pumpWord
    split
    · exact hU _ (List.getElem_mem _)
    · rw [Node.translate_snd]
      exact hU _ (List.getElem_mem _)
  · intro n
    by_cases hnj : n < j
    · rw [P.pumpWord_prefix i j hij hj (Nat.le_of_lt hnj),
        P.pumpWord_prefix i j hij hj (Nat.succ_le_of_lt hnj)]
      exact P.chain.getElem n (by omega)
    · rcases pump_decomp hij (show i < n by omega) with ⟨s, r, hr, rfl⟩
      by_cases hr1 : r + 1 < j - i
      · have hidx : i + 1 + ((j - i) * s + r) + 1 = i + 1 + ((j - i) * s + (r + 1)) := by
          omega
        rw [hidx, P.pumpWord_eq i j hij hj s r hr, P.pumpWord_eq i j hij hj s (r + 1) hr1]
        have hstep := P.chain.getElem (i + 1 + r) (by omega)
        exact hstep.translate _
      · have hrd : r = j - i - 1 := by omega
        have hidx : i + 1 + ((j - i) * s + r) + 1 = i + 1 + ((j - i) * (s + 1) + 0) := by
          rw [Nat.mul_succ]
          omega
        rw [hidx, P.pumpWord_eq i j hij hj s r hr,
          P.pumpWord_eq i j hij hj (s + 1) 0 (by omega)]
        have hjidx : (P.nodes[i + 1 + r]'(by omega)) = P.nodes[j] :=
          getElem_of_idx_eq _ (by omega) _
        rw [hjidx]
        rcases P.chain.getElem i (by omega) with ⟨e', he', hpos⟩
        have hee : e' = e := by
          apply Direction.step_injective
          have h1 : Position.translate e'.step (P.nodes[i + 1]'(by omega)).1 =
              Position.translate e.step (P.nodes[i + 1]'(by omega)).1 := by
            simpa [Nat.add_zero] using he'.trans hei.symm
          unfold Position.translate at h1
          exact add_right_cancel h1
        subst hee
        refine ⟨e', ?_, ?_⟩
        · simp only [Node.translate, Nat.add_zero]
          rw [Position.translate_commute, hei, succ_nsmul,
            ← Position.translate_translate, P.pumpVector_add i j hij hj]
        · simp only [Node.translate_snd, Nat.add_zero]
          unfold bondStrength at hpos ⊢
          rw [hlab]
          simpa using hpos

end TypedPath

/-! ## PUMP4 -/

/-- The prefix `f[0..r)` of a node sequence is position-simple and vacant in `σ`. -/
def PrefixSimpleAvoiding (σ : Configuration (Position d) (TileType d PortState))
    (f : ℕ → Node d PortState) (r : ℕ) : Prop :=
  (∀ k < r, Configuration.Vacant σ (f k).1) ∧
    ∀ k₁ < r, ∀ k₂ < r, (f k₁).1 = (f k₂).1 → k₁ = k₂

variable {Label : Type*} [DecidableEq Label]

namespace TypedPath

/-- **PUMP4 (maximal prefix or ray).**  At temperature one let `P` be seed-anchored through
`parent`, with the PUMP3 seam data at `i < j`.  Let `q` be the pump word.  Either

* there is a least index `r` with `q_r` on the seed or at an earlier position of `q`; then
  `j < r`, the simple seed-avoiding prefixes are exactly `q[0..r')` with `r' ≤ r`,
  `Q = q[0..r)` is a seed-anchored typed path realised by an exact `PlacementRun` from the
  seed state (placing `Q`, nothing else), and `q_r` lies on the seed or on `Q`; or
* no such index exists: every prefix is simple and seed-avoiding, `q` is the node sequence of
  a seed-anchored typed ray, and the seed omega-produces exactly seed ∪ q. -/
theorem pumpWord_maximalPrefixOrRay (S : System d Label) (htemperature : S.TemperatureOne)
    {parent : Node d (GluePort Label)} (P : TypedPath d S.glue.interactionLaw)
    (hP : SeedAnchored S parent P) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite) :
    (∃ r, j < r ∧
        ((P.pumpWord i j hij hj r).1 ∈ S.seed.support ∨
          ∃ s < r, (P.pumpWord i j hij hj s).1 = (P.pumpWord i j hij hj r).1) ∧
        (∀ s < r, (P.pumpWord i j hij hj s).1 ∉ S.seed.support ∧
          ∀ s' < s, (P.pumpWord i j hij hj s').1 ≠ (P.pumpWord i j hij hj s).1) ∧
        (∀ r', PrefixSimpleAvoiding S.seed (P.pumpWord i j hij hj) r' ↔ r' ≤ r) ∧
        ∃ Q : TypedPath d S.glue.interactionLaw,
          Q.nodes = (List.range r).map (P.pumpWord i j hij hj) ∧ SeedAnchored S parent Q ∧
          (∃ β : S.State,
            S.PlacementRun S.seedState (Q.nodes.map (System.placementOfNode S)) β ∧
              (∀ n ∈ Q.nodes, β.1 n.1 = some n.2) ∧
              ∀ p, p ∉ Q.nodes.map Prod.fst → β.1 p = S.seed p) ∧
          ((P.pumpWord i j hij hj r).1 ∈ S.seed.support ∨
            (P.pumpWord i j hij hj r).1 ∈ TypedWord.positions Q.nodes)) ∨
      ((∀ r', PrefixSimpleAvoiding S.seed (P.pumpWord i j hij hj) r') ∧
        ∃ R : TypedRay d S.glue.interactionLaw,
          R.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent R ∧
          ∃ β : S.State, S.OmegaProduces S.seedState β ∧
            (∀ n, β.1 (P.pumpWord i j hij hj n).1 = some (P.pumpWord i j hij hj n).2) ∧
            ∀ p, (∀ n, (P.pumpWord i j hij hj n).1 ≠ p) → β.1 p = S.seed p) := by
  classical
  set q := P.pumpWord i j hij hj with hqdef
  obtain ⟨hinv, hstep⟩ := P.pumpWord_positive i j hij hj S.tileSet hP.inventory e hei hlab
  have hvacseed : ∀ {x : Position d}, Configuration.Vacant S.seed x ↔ x ∉ S.seed.support := by
    intro x
    simp [Configuration.Vacant, Configuration.support]
  let Bad : ℕ → Prop := fun r => (q r).1 ∈ S.seed.support ∨ ∃ s < r, (q s).1 = (q r).1
  have hgood_le : ∀ n, n ≤ j → ¬ Bad n := by
    intro n hn hbad
    have hqn : q n = P.nodes[n]'(by omega) := P.pumpWord_prefix i j hij hj hn
    rcases hbad with hseed | ⟨s, hs, hpos⟩
    · have := hP.vacant _ (List.getElem_mem (show n < P.nodes.length by omega))
      rw [hqn] at hseed
      exact (hvacseed.mp this) hseed
    · have hqs : q s = P.nodes[s]'(by omega) := P.pumpWord_prefix i j hij hj (by omega)
      rw [hqn, hqs] at hpos
      have hinj := (List.Nodup.getElem_inj_iff P.nodup (i := s) (j := n)
        (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using hpos)
      omega
  -- prefixes below a good index are simple and seed-avoiding
  have hok_of : ∀ r', (∀ s < r', ¬ Bad s) → PrefixSimpleAvoiding S.seed q r' := by
    intro r' hgood
    refine ⟨fun k hk => hvacseed.mpr fun h => hgood k hk (Or.inl h), ?_⟩
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | heq' | hgt
    · exact absurd (Or.inr ⟨k₁, hlt, heq⟩) (hgood k₂ hk₂)
    · exact heq'
    · exact absurd (Or.inr ⟨k₂, hgt, heq.symm⟩) (hgood k₁ hk₁)
  have hq0 : q 0 = P.head := by
    rw [hqdef, P.pumpWord_prefix i j hij hj (Nat.zero_le j), TypedPath.head_eq_getElem]
  by_cases hex : ∃ r, Bad r
  · left
    let r := Nat.find hex
    have hr : Bad r := Nat.find_spec hex
    have hmin : ∀ s < r, ¬ Bad s := fun s hs => Nat.find_min hex hs
    have hjr : j < r := by
      by_contra hcon
      exact hgood_le r (by omega) hr
    have hokr : PrefixSimpleAvoiding S.seed q r := hok_of r hmin
    have hiff : ∀ r', PrefixSimpleAvoiding S.seed q r' ↔ r' ≤ r := by
      intro r'
      constructor
      · intro hok
        by_contra hcon
        rcases hr with hseed | ⟨s, hs, hpos⟩
        · exact hvacseed.mp (hok.1 r (by omega)) hseed
        · have := hok.2 s (by omega) r (by omega) hpos
          omega
      · intro hle
        exact hok_of r' fun s hs => hmin s (by omega)
    have hrpos : 0 < r := by omega
    let Q : TypedPath d S.glue.interactionLaw :=
      { nodes := (List.range r).map q
        ne_nil := by simp; omega
        simple := by
          refine ⟨?_, ?_⟩
          · have : TypedWord.positions ((List.range r).map q) =
                (List.range r).map (fun k => (q k).1) := by
              simp [TypedWord.positions, Function.comp_def]
            rw [this]
            refine List.Nodup.map_on ?_ List.nodup_range
            intro x hx y hy hxy
            exact hokr.2 x (List.mem_range.mp hx) y (List.mem_range.mp hy) hxy
          · rw [List.isChain_iff_getElem]
            intro k hk
            simp only [List.getElem_map, List.getElem_range]
            exact hstep k }
    have hQnodes : Q.nodes = (List.range r).map q := rfl
    have hQhead : Q.head = P.head := by
      rw [TypedPath.head_eq_getElem]
      simp only [hQnodes, List.getElem_map, List.getElem_range]
      exact hq0
    have hQanch : SeedAnchored S parent Q :=
      { parent_occupied := hP.parent_occupied
        parent_step := by rw [hQhead]; exact hP.parent_step
        inventory := by
          intro n hn
          rw [hQnodes, List.mem_map] at hn
          rcases hn with ⟨k, _, rfl⟩
          exact hinv k
        vacant := by
          intro n hn
          rw [hQnodes, List.mem_map] at hn
          rcases hn with ⟨k, hk, rfl⟩
          exact hokr.1 k (List.mem_range.mp hk) }
    refine ⟨r, hjr, hr, ?_, hiff, Q, rfl, hQanch, ?_, ?_⟩
    · intro s hs
      refine ⟨fun h => hmin s hs (Or.inl h), fun s' hs' h => hmin s hs (Or.inr ⟨s', hs', h⟩)⟩
    · rcases anchored_placementRun S htemperature hQanch with ⟨β, hrun, _, hplaced, hoff⟩
      exact ⟨β, hrun, hplaced, hoff⟩
    · rcases hr with hseed | ⟨s, hs, hpos⟩
      · exact Or.inl hseed
      · refine Or.inr (TypedWord.mem_positions.mpr ⟨q s, ?_, hpos⟩)
        rw [hQnodes]
        exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
  · right
    have hgood : ∀ s, ¬ Bad s := fun s hs => hex ⟨s, hs⟩
    have hall : ∀ r', PrefixSimpleAvoiding S.seed q r' := fun r' => hok_of r' fun s _ => hgood s
    let R : TypedRay d S.glue.interactionLaw :=
      { node := q
        injective := by
          intro m n hmn
          exact (hall (max m n + 1)).2 m (by omega) n (by omega) hmn
        step := hstep }
    have hRanch : RayAnchored S S.seedState parent R :=
      { parent_occupied := hP.parent_occupied
        parent_step := by
          change PositiveRouteStep _ parent (q 0)
          rw [hq0]
          exact hP.parent_step
        inventory := hinv
        vacant := fun n => (hall (n + 1)).1 n (by omega) }
    refine ⟨hall, R, rfl, hRanch, ?_⟩
    rcases anchored_omegaRun S htemperature hRanch with ⟨run, _, hprod, hplaced, hoff⟩
    exact ⟨_, hprod, hplaced, hoff⟩

end TypedPath

/-! ## Non-vacuity -/

namespace Example

/-- The three-node path `1, 2, 3` of the line system. -/
def threePath : TypedPath 1 lineSystem.glue.interactionLaw where
  nodes := [(pt 1, lineTile), (pt 2, lineTile), (pt 3, lineTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))⟩
    · simp [TypedWord.positions, pt]
    · simpa using pt_step 1
    · simpa using pt_step 2

theorem threePath_anchored : SeedAnchored lineSystem seedNode threePath where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, threePath, TypedPath.head] using pt_step 0
  inventory := by
    intro n hn
    simp only [threePath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact Finset.mem_singleton_self _
  vacant := by
    intro n hn
    simp only [threePath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact pt_vacant (by decide)
    · exact pt_vacant (by decide)
    · exact pt_vacant (by decide)

/-- The seam data at `i = 0`, `j = 1`: the step `1 → 2` points (from the child) in the
negative direction, and both tiles carry the same glue. -/
theorem threePath_seam :
    Position.translate (⟨0, AxisSign.negative⟩ : Direction 1).step (threePath.nodes[1]).1 =
        (threePath.nodes[0]).1 ∧
      (threePath.nodes[1]).2 (⟨0, AxisSign.negative⟩ : Direction 1).opposite =
        (threePath.nodes[0]).2 (⟨0, AxisSign.negative⟩ : Direction 1).opposite := by
  refine ⟨?_, rfl⟩
  funext k
  fin_cases k
  simp [threePath, pt, Position.translate, Direction.step, AxisSign.coefficient]

/-- PUMP2–PUMP4 on the line system with `i = 0`, `j = 1`: the pump word is `1, 2, 3, …`
(position period one), and PUMP4 lands in its ray branch: the seed omega-produces a state
containing every pump node. -/
example : ∃ β : lineSystem.State, lineSystem.OmegaProduces lineSystem.seedState β ∧
    ∀ n, β.1 (threePath.pumpWord 0 1 (by decide) (by decide) n).1 =
      some (threePath.pumpWord 0 1 (by decide) (by decide) n).2 := by
  rcases threePath.pumpWord_maximalPrefixOrRay lineSystem lineSystem_temperatureOne
      threePath_anchored 0 1 (by decide) (by decide) ⟨0, AxisSign.negative⟩
      threePath_seam.1 threePath_seam.2 with
    ⟨r, _, hbad, hmin, _⟩ | ⟨_, _, _, _, β, hprod, hplaced, _⟩
  · exfalso
    -- every pump node sits at `r + 1`, so no index is bad
    have hpos : ∀ n, (threePath.pumpWord 0 1 (by decide) (by decide) n).1 = pt (n + 1) := by
      intro n
      induction n with
      | zero =>
          rw [threePath.pumpWord_prefix 0 1 (by decide) (by decide) (Nat.zero_le 1)]
          rfl
      | succ n ih =>
          have h := (threePath.pumpWord_period 0 1 (by decide) (by decide)).1 n (Nat.zero_le n)
          simp only [Nat.sub_zero] at h
          rw [h, ih]
          funext k
          fin_cases k
          simp [TypedPath.pumpVector, threePath, pt, Position.translate]
          try omega
    rcases hbad with hseed | ⟨s, hs, heq⟩
    · rw [hpos] at hseed
      have hss : ∀ S : System 1 Unit, S.seedState.1 = S.seed := fun _ => rfl
      have hv := pt_vacant (k := (r : ℤ) + 1) (by omega)
      unfold Configuration.Vacant at hv
      rw [hss] at hv
      exact hseed hv
    · rw [hpos, hpos] at heq
      have := pt_injective heq
      omega
  · exact ⟨β, hprod, hplaced⟩

end Example

end Paths
end ATAM
end Tile
