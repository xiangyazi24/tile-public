/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Pump
import Tile.ATAM.Paths.Compatible
import Mathlib.Tactic.FinCases

/-!
# MRW20 definitions: fragile and pumpable paths, witness adapters (B4–B10)

MRW20 PLAN v10 §5.11.1 rows **B4–B10** (module A3 `MRW20/Definitions`), frozen texts P6-1
rows M1.1–M1.3 and S3.1–S3.4 (`plans/mrw20/rounds/r06-pro-P6-1.md` §4, proofs §4.1), B10 in
the anchored form of PLAN §5.8.2 (P7-3:31, :79, :87); signed by P (P10-1:110–115, checks
§6.2) and D (r10-dot:125–130).  Row **B11** (node 48, Lemma B.2 corrected) has no
declaration: its contract is `TypedPath.pumpWord_period` in `ATAM/Paths/Pump`
(both ranges: positions for `n ≥ i`, typed nodes for `n > i`).

* **B4** `FragilePath`, `FragileRay` (Def. 4): some finitely produced state conflicts with
  the path (for a ray: with some finite prefix).  `Conflict` is the existing typed
  disagreement of `ATAM/Paths/Compatible`.  No producibility of the source path and no
  temperature hypothesis are part of the predicate.
* **B5** `fragilePath_of_conflict`, `fragileRay_of_conflict`: an explicit finitely
  produced state with a different tile at a node's position witnesses fragility.
* **B6** `fragilePath_of_lastPlacement`: appending the conflicting attachment `z` to an
  exact run `J` gives the run `J ++ [z]` to `β = attachState α z`, finite production of `β`
  and fragility witnessed by `β` at the same occurrence; `J = []` allowed.
* **B7** (i) `fragilePath_of_subword`, `fragileRay_of_subword`: target lifting with the
  identical witness; (ii) `conflict_persists`: source persistence — the same differing tile
  stays in every state that `β` produces (no claim that the extension is finitely
  produced).
* **B8** `exists_finiteProduces_of_produces`, `fragilePath_iff_produces`: finite birth — a
  tile of a finitely or omega produced state is already present in a finitely produced
  state; hence fragility over `Produces` equals fragility over `FiniteProduces`.  No
  fairness and no finiteness of the whole limit is used.
* **B9** `prefixPath_pumpWord_eq`: the paper pump of a ray source at `i < j` is the existing
  `(R.prefixPath j).pumpWord i j`; any longer prefix gives the same word.
* **B10** `PumpsAt`, `Pumpable`, `RayPumpable` (Def. 6, anchored form) and
  `pumpsAt_iff_produced` at temperature one: pumping at `(i, j)` means the whole pump word
  is the node sequence of a typed ray anchored at the seed (seed vacancy and the first seed
  bond retained), equivalently, of such a ray whose seed omega-production has exactly
  seed ∪ q as its limit.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## B4 -/

/-- **B4.** A finite typed path is fragile when some finitely produced state conflicts
with it. -/
def FragilePath (S : System d Label) (P : TypedPath d S.glue.interactionLaw) : Prop :=
  ∃ β : S.State, S.FiniteProduces S.seedState β ∧ Conflict β.1 P.nodes

/-- **B4.** A typed ray is fragile when some finitely produced state conflicts with one
of its finite prefixes. -/
def FragileRay (S : System d Label) (R : TypedRay d S.glue.interactionLaw) : Prop :=
  ∃ β : S.State, ∃ n, S.FiniteProduces S.seedState β ∧ Conflict β.1 (R.prefixPath n).nodes

/-! ## B5 -/

/-- **B5 (finite target).** A finitely produced `β` carrying `t ≠ tile z` at the position of
a node `z` of `P` witnesses fragility of `P` (by exactly `β`, `z`, `t`). -/
theorem fragilePath_of_conflict (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) {z : Node d (GluePort Label)}
    (hz : z ∈ P.nodes) {t : TileType d (GluePort Label)} (ht : β.1 z.1 = some t)
    (hne : t ≠ z.2) : FragilePath S P :=
  ⟨β, hβ, z, hz, t, ht, hne⟩

theorem mem_prefixPath_nodes {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay d law) (n : ℕ) : R.node n ∈ (R.prefixPath n).nodes := by
  simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  exact ⟨n, Nat.lt_succ_self n, rfl⟩

/-- **B5 (ray target).** The same at a specified occurrence `R.node n`, through the prefix
`R[0..n]`. -/
theorem fragileRay_of_conflict (S : System d Label) (R : TypedRay d S.glue.interactionLaw)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (n : ℕ)
    {t : TileType d (GluePort Label)} (ht : β.1 (R.node n).1 = some t)
    (hne : t ≠ (R.node n).2) : FragileRay S R :=
  ⟨β, n, hβ, R.node n, mem_prefixPath_nodes R n, t, ht, hne⟩

/-! ## B6 -/

/-- **B6.** The final conflicting placement is kept: from an exact run `J` from the seed
state to `α` and an enabled placement `z` at the position of a node `n` of `P` with a
different tile, `β = attachState α z` is reached by the run `J ++ [z]`, is finitely
produced, carries `z` at that position, and witnesses fragility of `P`.  `J` may be empty. -/
theorem fragilePath_of_lastPlacement (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) {J : List S.Placement} {α : S.State}
    (run : S.PlacementRun S.seedState J α) (z : S.Placement)
    (h : S.CanAttach α z.position z.tile) {n : Node d (GluePort Label)} (hn : n ∈ P.nodes)
    (hpos : z.position = n.1) (hne : z.tile ≠ n.2) :
    S.PlacementRun S.seedState (J ++ [z]) (S.attachState α z.position z.tile h) ∧
      S.FiniteProduces S.seedState (S.attachState α z.position z.tile h) ∧
      (S.attachState α z.position z.tile h).1 n.1 = some z.tile ∧
      Conflict (S.attachState α z.position z.tile h).1 P.nodes ∧ FragilePath S P := by
  have hrun := System.PlacementRun.snoc S run h rfl
  have hfin := System.PlacementRun.toFiniteProduces S hrun
  have hval : (S.attachState α z.position z.tile h).1 n.1 = some z.tile := by
    rw [System.attachState_val, ← hpos, Configuration.place_same]
  have hc : Conflict (S.attachState α z.position z.tile h).1 P.nodes := ⟨n, hn, z.tile, hval, hne⟩
  exact ⟨hrun, hfin, hval, hc, _, hfin, hc⟩

/-! ## B7 -/

/-- **B7 (i), finite target.**  If every typed occurrence of `P` occurs in `Q`, a conflict
with `P` is a conflict with `Q`; the witness state is unchanged. -/
theorem conflict_of_subword {β : Configuration (Position d) (TileType d (GluePort Label))}
    {w w' : TypedWord d (GluePort Label)} (hsub : ∀ n ∈ w, n ∈ w') (hc : Conflict β w) :
    Conflict β w' := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hsub n hn, t, ht, hne⟩

theorem fragilePath_of_subword (S : System d Label)
    {P Q : TypedPath d S.glue.interactionLaw} (hsub : ∀ n ∈ P.nodes, n ∈ Q.nodes)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (hc : Conflict β.1 P.nodes) :
    Conflict β.1 Q.nodes ∧ FragilePath S Q :=
  ⟨conflict_of_subword hsub hc, β, hβ, conflict_of_subword hsub hc⟩

/-- **B7 (i), ray target.**  If every typed occurrence of `P` occurs in the ray `R`, a
finitely produced conflict with `P` makes `R` fragile, with the same state, through the
prefix ending at the occurrence of the conflicting node. -/
theorem fragileRay_of_subword (S : System d Label) {P : TypedPath d S.glue.interactionLaw}
    {R : TypedRay d S.glue.interactionLaw} (hsub : ∀ n ∈ P.nodes, ∃ k, R.node k = n)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (hc : Conflict β.1 P.nodes) :
    ∃ k, Conflict β.1 (R.prefixPath k).nodes ∧ FragileRay S R := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  obtain ⟨k, rfl⟩ := hsub n hn
  have hc' : Conflict β.1 (R.prefixPath k).nodes := ⟨R.node k, mem_prefixPath_nodes R k, t, ht, hne⟩
  exact ⟨k, hc', β, k, hβ, hc'⟩

/-- **B7 (ii), source persistence.**  If a legal `β` has the conflict `(n, t)` with `P` and
`β` produces `γ` (finitely or omega), then `γ` carries the same differing tile at the same
position; this asserts nothing about finite production of `γ`. -/
theorem conflict_persists (S : System d Label) {β γ : S.State} (hprod : S.Produces β γ)
    {n : Node d (GluePort Label)} {t : TileType d (GluePort Label)}
    (ht : β.1 n.1 = some t) : γ.1 n.1 = some t :=
  System.Produces.isSubconfiguration S hprod n.1 t ht

theorem conflict_persists_word (S : System d Label) {β γ : S.State} (hprod : S.Produces β γ)
    {w : TypedWord d (GluePort Label)} (hc : Conflict β.1 w) : Conflict γ.1 w := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hn, t, conflict_persists S hprod ht, hne⟩

/-! ## B8 -/

/-- **B8 (finite birth).**  A tile of a state produced (finitely or by an omega sequence)
from the seed state is already present in some finitely produced state. -/
theorem exists_finiteProduces_of_produces (S : System d Label) {β : S.State}
    (hprod : S.Produces S.seedState β) {x : Position d} {t : TileType d (GluePort Label)}
    (ht : β.1 x = some t) :
    ∃ γ : S.State, S.FiniteProduces S.seedState γ ∧ γ.1 x = some t := by
  rcases hprod with hfin | ⟨run, rfl⟩
  · exact ⟨β, hfin, ht⟩
  · rw [System.OmegaSequence.limitState_val,
      System.OmegaSequence.limitRaw_eq_some_iff] at ht
    obtain ⟨n, hn⟩ := ht
    exact ⟨run.state n, Model.Dynamics.OmegaRun.finiteProduces_state run n, hn⟩

/-- **B8 (consequence).**  Fragility may equivalently be witnessed by a finitely or omega
produced state. -/
theorem fragilePath_iff_produces (S : System d Label) (P : TypedPath d S.glue.interactionLaw) :
    FragilePath S P ↔ ∃ β : S.State, S.Produces S.seedState β ∧ Conflict β.1 P.nodes := by
  constructor
  · rintro ⟨β, hβ, hc⟩
    exact ⟨β, System.FiniteProduces.toProduces S hβ, hc⟩
  · rintro ⟨β, hβ, n, hn, t, ht, hne⟩
    obtain ⟨γ, hγ, hγt⟩ := exists_finiteProduces_of_produces S hβ ht
    exact ⟨γ, hγ, n, hn, t, hγt, hne⟩

/-! ## B9 -/

/-- **B9.**  For a ray source, the pump word at `i < j` read off the prefix through `j`
(`j + 1` nodes) is the word read off any longer prefix: the pump depends on the ray only
through `R[0..j]`. -/
theorem prefixPath_pumpWord_eq {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay d law) {i j k : ℕ} (hij : i < j) (hjk : j ≤ k) :
    (R.prefixPath j).pumpWord i j hij (by simp) =
      (R.prefixPath k).pumpWord i j hij (by simp; omega) := by
  funext n
  simp only [TypedPath.pumpWord, TypedPath.pumpVector, TypedRay.prefixPath_nodes,
    List.getElem_map, List.getElem_range]

/-! ## B10 -/

/-- **B10 (Def. 6, anchored form).**  `P` pumps at `i < j` when the whole pump word is the
node sequence of a typed ray anchored at the seed state through some parent: inventory
tiles, every node vacant in the seed, the first node bonded to an occupied seed tile. -/
def PumpsAt (S : System d Label) (P : TypedPath d S.glue.interactionLaw) (i j : ℕ)
    (hij : i < j) (hj : j < P.nodes.length) : Prop :=
  ∃ parent : Node d (GluePort Label), ∃ Q : TypedRay d S.glue.interactionLaw,
    Q.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent Q

/-- **B10.** A finite path is pumpable when it pumps at some admissible pair `i < j`. -/
def Pumpable (S : System d Label) (P : TypedPath d S.glue.interactionLaw) : Prop :=
  ∃ i j, ∃ (hij : i < j) (hj : j < P.nodes.length), PumpsAt S P i j hij hj

/-- **B10.** A ray source is pumpable when some finite prefix is (the pump through `j`
uses the prefix with `j + 1` nodes, B9). -/
def RayPumpable (S : System d Label) (R : TypedRay d S.glue.interactionLaw) : Prop :=
  ∃ j, Pumpable S (R.prefixPath j)

/-- The seed state carries the seed (at a variable system). -/
theorem seedState_val (S : System d Label) : S.seedState.1 = S.seed := rfl

/-- **B10 (semantic form, temperature one).**  Pumping at `(i, j)` is equivalent to: the
pump word is the node sequence of a seed-anchored typed ray, and the seed state
omega-produces a state carrying every pump node and agreeing with the seed elsewhere. -/
theorem pumpsAt_iff_produced (S : System d Label) (htemperature : S.TemperatureOne)
    (P : TypedPath d S.glue.interactionLaw) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    PumpsAt S P i j hij hj ↔
      ∃ parent : Node d (GluePort Label), ∃ Q : TypedRay d S.glue.interactionLaw,
        Q.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent Q ∧
          ∃ β : S.State, S.OmegaProduces S.seedState β ∧
            (∀ n, β.1 (Q.node n).1 = some (Q.node n).2) ∧
            ∀ x, (∀ n, (Q.node n).1 ≠ x) → β.1 x = S.seed x := by
  constructor
  · rintro ⟨parent, Q, hQ, hanch⟩
    obtain ⟨run, -, hprod, hon, hoff⟩ := anchored_omegaRun S htemperature hanch
    refine ⟨parent, Q, hQ, hanch, run.limitState S, hprod, hon, fun x hx => ?_⟩
    rw [hoff x hx, seedState_val]
  · rintro ⟨parent, Q, hQ, hanch, -⟩
    exact ⟨parent, Q, hQ, hanch⟩

/-! ## Non-vacuity

On the line system of `ATAM/Paths` (`Example`): `P = 1, 2, 3` pumps at `(0, 1)` (B10, via
B3's certificate witness of PUMP4's ray branch), and on the two-type line system the path
`mixedPath` is fragile (B5, B6, B8). -/

namespace Example

open ATAM.Paths.Example

/-- Positions of the line pump word at `(0, 1)`: `q_n` sits at `n + 1`. -/
theorem threePath_pumpPos (n : ℕ) :
    (threePath.pumpWord 0 1 (by decide) (by decide) n).1 = pt ((n : ℤ) + 1) := by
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

/-- B10: the three-node line path pumps at `(0, 1)`; hence it is pumpable. -/
example : Pumpable lineSystem threePath := by
  rcases TypedPath.pumpWord_maximalPrefixOrRay lineSystem lineSystem_temperatureOne threePath
      threePath_anchored 0 1 (by decide) (by decide) ⟨0, AxisSign.negative⟩
      threePath_seam.1 threePath_seam.2 with
    ⟨r, hr, hbad, -⟩ | ⟨-, R, hR, hanch, -⟩
  · exfalso
    rcases hbad with hs | ⟨s, hs, hpos⟩
    · rw [threePath_pumpPos] at hs
      have hv : Configuration.Vacant lineSystem.seedState.1 (pt ((r : ℤ) + 1)) :=
        pt_vacant (by omega)
      rw [seedState_val] at hv
      exact hs hv
    · rw [threePath_pumpPos, threePath_pumpPos] at hpos
      have := pt_injective hpos
      omega
  · exact ⟨0, 1, by decide, by decide, seedNode, R, hR, hanch⟩

/-- B5 and B8: on the two-type line system, growing `(1, line), (2, line)` from the seed
gives a finitely produced state that conflicts with `mixedPath = (1, line), (2, half)` at
position `2`; so `mixedPath` is fragile, also in the `Produces` form. -/
example : FragilePath twoTypeSystem mixedPath ∧
    ∃ β : twoTypeSystem.State, twoTypeSystem.Produces twoTypeSystem.seedState β ∧
      Conflict β.1 mixedPath.nodes := by
  rcases anchored_placementRun twoTypeSystem twoTypeSystem_temperatureOne twoPath₂_anchored with
    ⟨α, _, hprod, hplaced, _⟩
  have hα2 : α.1 (pt 2) = some lineTile := hplaced (pt 2, lineTile) (by simp [twoPath₂])
  have hfr : FragilePath twoTypeSystem mixedPath :=
    fragilePath_of_conflict twoTypeSystem mixedPath hprod (z := (pt 2, halfTile))
      (by simp [mixedPath]) hα2 lineTile_ne_halfTile
  exact ⟨hfr, (fragilePath_iff_produces twoTypeSystem mixedPath).1 hfr⟩

/-- The step `(0, lineTile) → (1, halfTile)` of the two-type system. -/
theorem half_step₀ :
    PositiveRouteStep twoTypeSystem.glue.interactionLaw (pt 0, lineTile) (pt 1, halfTile) := by
  refine ⟨⟨0, AxisSign.negative⟩, ?_, ?_⟩
  · funext j
    fin_cases j
    simp [pt, Position.translate, Direction.step, AxisSign.coefficient]
  · change 0 < bondStrength lineSystem.glue.interactionLaw halfTile lineTile _
    simp [bondStrength, lineSystem, lineTile, halfTile, GluePhysics.interactionLaw,
      GluePhysics.bond]

/-- The one-node path `(1, halfTile)`, anchored at the seed. -/
def halfOne : TypedPath 1 twoTypeSystem.glue.interactionLaw := TypedPath.single (pt 1, halfTile)

theorem halfOne_anchored : SeedAnchored twoTypeSystem seedNode halfOne where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, halfOne, TypedPath.head] using half_step₀
  inventory := by
    intro n hn
    simp only [halfOne, TypedPath.single_nodes, List.mem_singleton] at hn
    subst hn
    simp [twoTypeSystem]
  vacant := by
    intro n hn
    simp only [halfOne, TypedPath.single_nodes, List.mem_singleton] at hn
    subst hn
    exact pt_vacant (by decide)

/-- B6: from the empty run (`J = []`), the enabled placement of `halfTile` at `1` next to
the seed conflicts with the node `(1, lineTile)` of `twoPath₂`; B6 keeps that placement
and gives fragility of `twoPath₂`. -/
example : FragilePath twoTypeSystem twoPath₂ := by
  obtain ⟨β, hrun, -⟩ :=
    anchored_placementRun twoTypeSystem twoTypeSystem_temperatureOne halfOne_anchored
  simp only [halfOne, TypedPath.single_nodes, List.map_cons, List.map_nil] at hrun
  cases hrun with
  | cons enabled _ =>
    exact (fragilePath_of_lastPlacement twoTypeSystem twoPath₂ (System.PlacementRun.nil _) _
      enabled (n := (pt 1, lineTile)) (by simp [twoPath₂]) rfl
      (Ne.symm lineTile_ne_halfTile)).2.2.2.2

end Example

end MRW20
end Tile
