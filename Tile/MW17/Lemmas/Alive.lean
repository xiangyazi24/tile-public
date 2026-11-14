/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.TNPrefix
import Tile.MW17.Lemmas.NLarge
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# The open step of node GB4, fixed as a Lean statement

* `Alive R S`: from every producible state `β` of the simulator `S`, every target cell
  `(k, 0)` of the flipped L with `1 ≤ k ≤ N + 1` is still reachable: some producible
  extension of `β` has a represented image (slice `sameDimension 2`) containing `(k, 0)`,
  i.e. block `(k, 0)` decodes.
* `alive_of_equivalentProductions`: `EquivalentProductions R (sameDimension 2) S T_N` implies
  `Alive R S`.  Proof: take a terminal extension `γ` of `β`
  (`System.exists_terminalExtension`, finite or omega); `γ` is producible
  (`System.Produces.trans`); its image is a terminal producible `T_N` state
  (`terminal_sound`); a terminal producible `T_N` state contains every cell `lpos N k`,
  `k ≤ N + 1` (`terminal_full`, from D1 and one forward attachment).
* `OpenStep`: no temperature-one production core of `T_N` (`20 (q + 1) ≤ N`) is `Alive`.
* `section6_blocker_of_openStep`: `OpenStep` gives the exact statement of
  `MW17.section6_blocker` (ex falso through `alive_of_equivalentProductions`).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

namespace FlippedL

variable (N : ℕ)

theorem lval_east {j : ℕ} (hj : j ≤ N) : lval.{u} N j east = some (glue.{u} N j) := by
  unfold lval
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp [seedTile]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [if_neg (by omega), if_pos hj]
    simp [armTile]

theorem lval_west_succ {j : ℕ} (hj : j ≤ N) :
    lval.{u} N (j + 1) west = some (glue.{u} N j) := by
  unfold lval
  by_cases h : j + 1 ≤ N
  · rw [if_neg (by omega), if_pos h]
    simp [armTile]
  · rw [if_neg (by omega), if_neg h, if_pos (by omega)]
    obtain rfl : j = N := by omega
    simp [cornerTile]

theorem lval_mem (n : ℕ) : lval.{u} N n ∈ tileSet.{u} N := by
  unfold lval
  split_ifs with h0 h1 h2
  · simp [tileSet]
  · simp only [tileSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩))
  · simp [tileSet]
  · simp [tileSet]

/-- Consecutive cells of the horizontal arm (and the corner) are joined by a positive step. -/
theorem step_lval {j : ℕ} (hj : j ≤ N) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw (lpos N j, lval.{u} N j)
      (lpos N (j + 1), lval.{u} N (j + 1)) := by
  refine routeStep N west (glue.{u} N j) ?_ (lval_west_succ N hj) ?_
  · show Position.translate west.step (lpos N (j + 1)) = lpos N j
    rw [lpos_of_le N (by omega), lpos_of_le N (by omega), Nat.cast_succ]
    exact translate_west_step _ _
  · rw [west_opposite]
    exact lval_east N hj

/-- **A terminal producible `T_N` state contains the whole horizontal arm and the corner.** -/
theorem terminal_full {τ : (system.{u} N).State} (hτ : (system.{u} N).Producible τ)
    (hterm : (system.{u} N).Terminal τ) : ∀ k, k ≤ N + 1 → τ.1 (lpos N k) ≠ none
  | 0, _ => by
      have hsub : Configuration.IsSubconfiguration (system.{u} N).seed τ.1 :=
        System.Produces.isSubconfiguration _ hτ
      have hseed : (system.{u} N).seed Position.origin = some (seedTile.{u} N) := by
        show System.SingletonRoot.raw Position.origin (seedTile.{u} N) Position.origin = _
        exact System.SingletonRoot.raw_root _ _
      rw [lpos_zero, hsub Position.origin (seedTile.{u} N) hseed]
      simp
  | j + 1, hj => by
      intro hv
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (terminal_full hτ hterm j (by omega))
      obtain rfl := value_eq_lval N hτ ht
      have hatt := System.CanAttach.of_positiveRouteStep (system.{u} N) rfl τ
        (parent := (lpos N j, lval.{u} N j)) (child := (lpos N (j + 1), lval.{u} N (j + 1)))
        ht (lval_mem N (j + 1)) hv (step_lval N (by omega))
      exact ((system.{u} N).terminal_iff_no_canAttach τ).mp hterm _ _ hatt

end FlippedL

/-- **Alive.**  From every producible state `β` of `S`, every target cell `(k, 0)`,
`1 ≤ k ≤ N + 1`, is reached by the represented image (slice `sameDimension 2`) of some
producible extension of `β`. -/
def Alive {Label : Type v} [DecidableEq Label] {N : ℕ} {m : ℕ+}
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (S : System 2 Label) : Prop :=
  ∀ β : S.State, S.Producible β → ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
    ∃ γ : S.State, S.Produces β γ ∧ S.Producible γ ∧
      R.represented (SliceEmbedding.sameDimension 2) γ.1 (FlippedL.lpos N k) ≠ none

/-- **Equivalent productions are alive**: a terminal extension exists, its image is a terminal
producible `T_N` state, and such a state contains the whole horizontal arm. -/
theorem alive_of_equivalentProductions {Label : Type v} [DecidableEq Label] {N : ℕ} {m : ℕ+}
    {R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
    {S : System 2 Label}
    (hEP : Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N)) :
    Alive R S := by
  intro β hβ k _ hkN
  obtain ⟨γ, hβγ, hterm⟩ := S.exists_terminalExtension β
  have hγ : S.Producible γ := System.Produces.trans S hβ hβγ
  obtain ⟨τ, hτ, hτterm, hτv⟩ := hEP.terminal_sound hγ hterm
  refine ⟨γ, hβγ, hγ, ?_⟩
  rw [← hτv]
  exact FlippedL.terminal_full N hτ hτterm k hkN

/-- **The open step of GB4.**  No temperature-one planar system `S` with `20 (q + 1) ≤ N` has
a production core against `T_N` that is `Alive`. -/
def OpenStep : Prop :=
  ∀ {Label : Type v} [DecidableEq Label] (S : System 2 Label), S.TemperatureOne →
    ∀ N : ℕ, 20 * (S.tileSet.card + 1) ≤ N → ∀ (m : ℕ+)
      (R : Representation 2 2 m (TileType 2 (GluePort Label))
        (TileType 2 (GluePort (FlippedL.Label.{u} N)))),
      Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S (FlippedL.system.{u} N) →
      Alive R S → False

/-- `OpenStep` gives the exact statement of `MW17.section6_blocker`. -/
theorem section6_blocker_of_openStep (h : OpenStep.{u, v}) {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  (h S htemp N hN m R hEP.productionCore (alive_of_equivalentProductions hEP)).elim

end MW17

#print axioms MW17.FlippedL.terminal_full
#print axioms MW17.alive_of_equivalentProductions
#print axioms MW17.section6_blocker_of_openStep
