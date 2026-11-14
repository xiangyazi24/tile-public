/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Setup
import Tile.ATAM.Paths.Splice
import Tile.Geometry.Planar.Visibility
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval

/-!
# MW17: h-successful paths

Plan §7.10 row `MW17/Successful` (contract: *generic finiteness first*), nodes H1–H4.
Paper source: MW17 Def. 5.7 and the finiteness remark on p. 23 (repaired), F r01 §3.4
(H1–H4), P r01 H/H1/H2, P r06 D4.1 (H4: unit-step crossing of each intermediate column);
frozen one-line statements PLAN §7.8 rows 33–36.

* **H1** (`HSucc`).  A typed planar path `P` is *h-successful* when it is seed-anchored
  (inventory tiles, vacant in the seed, a positive bond from an occupied seed node to its
  first node; `ATAM.Paths.SeedAnchored`) and height-last at `h` along the vertical axis
  (`ATAM.Paths.TypedPath.HeightLast 1 h`: the last node is at height `h`, all earlier nodes
  strictly below).  This is `HeightLast` from `ATAM/Paths/Splice` plus seed anchoring, as
  required by the controller note (docs/mw17-b1-notes.md).
* **H2** (`TypedPath.finite_of_finitePositions`, `HSucc.finite_of_finitePositions`,
  `HSucc.finite`).  Generic: typed paths whose positions lie in a finite set and whose
  tiles lie in a finite set are finitely many (positions are pairwise distinct, so the
  length is bounded by the size of the position set).  MW17 instance: under
  `EquivalentProductions` with the flipped-L target, every node of an h-successful path is
  a tile of a finitely produced state (PATH2), hence in the zone `Z` (Z2), and at height
  `≤ h`; `Z ∩ {y ≤ h}` is finite, so the set `H` of h-successful paths is finite, for every
  integer `h`.
* **H3** (`exists_hsucc_of_high_of_seedBelow`, `exists_hsucc_of_high`).  At temperature
  one, a produced state with a tile at height `≥ h` contains (tile for tile) some
  h-successful path, provided every seed cell lies at height `≤ h − 2`: PATH4 gives a
  seed-anchored path to the high tile inside the state, its first node is at most one row
  above a seed cell, and the first-height prefix (PATH6) is h-successful.  MW17 instance at
  `h = 10m`: the seed lies in `[−m, 2m−1]²` (SIM3).
* **H4** (`TypedPath.crosses_column`, `hsucc_crosses_column`).  Generic: a typed planar path
  whose first node has `x ≤ c` and whose last node has `x > c` has a horizontal bond in
  tile column `c` (between `x = c` and `x = c + 1`), namely the step into the first node
  with `x > c`.  MW17 instance at `h = 10m`: the first node has `x ≤ 2m` (one step from the
  seed, SIM3) and the last node, at height `10m ≥ 2m`, has `x ≥ Nm` (Z2 high part), so every
  column `c ∈ [2m, Nm − 1]` is crossed.

## Exported declarations (plan §7.10 row `MW17/Successful`)

* `Tile.ATAM.Paths.TypedPath.toLatticePath`, `Tile.ATAM.Paths.TypedPath.toLatticePath_vertices`,
  `Tile.ATAM.Paths.TypedPath.mem_toLatticePath_bonds` — the position path of a planar typed
  path [H4 interface to VIS0].
* `Tile.ATAM.Paths.TypedPath.ext_nodes` — a typed path is determined by its nodes [H2].
* `Tile.MW17.HSucc` — **H1**.
* `Tile.MW17.HSucc.nodes_height_le` — every node of an h-successful path is at height `≤ h` [H2].
* `Tile.MW17.HSucc.placed` — the nodes of an h-successful path are the tiles of a finitely
  produced state [H2, H4].
* `Tile.ATAM.Paths.TypedPath.finite_of_finitePositions` — **H2**, generic typed-path finiteness.
* `Tile.MW17.HSucc.finite_of_finitePositions` — **H2**, h-successful paths in a finite set.
* `Tile.MW17.zone_below_finite` — `Z ∩ {y ≤ h}` is finite [H2].
* `Tile.MW17.HSucc.finite` — **H2**, MW17 instance.
* `Tile.MW17.exists_hsucc_of_high_of_seedBelow` — **H3**, generic.
* `Tile.MW17.exists_hsucc_of_high` — **H3**, MW17 instance.
* `Tile.ATAM.Paths.TypedPath.crosses_column` — **H4**, generic.
* `Tile.MW17.hsucc_crosses_column` — **H4**, MW17 instance.
* Non-vacuity (`Tile.MW17.identity_exists_hsucc`, `Tile.MW17.identity_hsucc_finite`,
  `Tile.MW17.identity_hsucc_crosses_column`): for the scale-one identity self-simulation of
  the flipped-L target `T_N` (outside the refuted frozen setup, as in `MW17/Setup`), the
  terminal `K_∞` has the tile at `(N+1, 10)`, so H3 produces an h-successful path at
  `h = 10`; H2 and H4 apply to it.
-/

namespace Tile

open Geometry Geometry.Planar

namespace ATAM
namespace Paths

variable {d : ℕ} {PortState : Type*}

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- A typed path is determined by its node list. -/
theorem ext_nodes {P Q : TypedPath d law} (h : P.nodes = Q.nodes) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- The position path of a planar typed path: its positions, in order (consecutive
positions are grid-adjacent because consecutive nodes carry a positive step). -/
def toLatticePath (P : TypedPath 2 law) : LatticePath 2 where
  vertices := P.nodes.map Prod.fst
  ne_nil := by simpa using P.ne_nil
  chain := by
    rw [List.isChain_map]
    exact P.chain.imp fun _ _ ⟨e, he, _⟩ => Adjacent.symm ⟨e, he.symm⟩
  nodup := P.nodup

@[simp] theorem toLatticePath_vertices (P : TypedPath 2 law) :
    P.toLatticePath.vertices = P.nodes.map Prod.fst := rfl

/-- The consecutive position pair at index `k` is a bond of the position path. -/
theorem mem_toLatticePath_bonds (P : TypedPath 2 law) (k : ℕ) (hk : k + 1 < P.nodes.length) :
    ((P.nodes[k]'(by omega)).1, (P.nodes[k + 1]).1) ∈ P.toLatticePath.bonds := by
  rw [LatticePath.mem_bonds_iff]
  exact ⟨k, by simpa using hk, by simp⟩

/-- **H2 (generic).**  Typed paths all of whose positions lie in a finite set `X` and all
of whose tiles lie in a finite set `T` are finitely many. -/
theorem finite_of_finitePositions {X : Set (Position d)} (hX : X.Finite)
    {T : Set (TileType d PortState)} (hT : T.Finite) :
    {P : TypedPath d law | ∀ n ∈ P.nodes, n.1 ∈ X ∧ n.2 ∈ T}.Finite := by
  classical
  let A : Set (Node d PortState) := X ×ˢ T
  have hA : A.Finite := hX.prod hT
  haveI : Finite A := hA.to_subtype
  let L : Set (TypedWord d PortState) :=
    (List.map Subtype.val) '' {l : List A | l.length ≤ hX.toFinset.card}
  have hL : L.Finite := (List.finite_length_le (α := A) (n := hX.toFinset.card)).image _
  have hinj : Set.InjOn (TypedPath.nodes (law := law)) ((TypedPath.nodes (law := law)) ⁻¹' L) :=
    fun P _ Q _ h => ext_nodes h
  refine (hL.preimage hinj).subset ?_
  intro P hP
  show P.nodes ∈ L
  refine ⟨P.nodes.attach.map (fun x => ⟨x.1, Set.mem_prod.mpr (hP x.1 x.2)⟩), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, List.length_map, List.length_attach]
    have hsub : (P.nodes.map Prod.fst).toFinset ⊆ hX.toFinset := by
      intro v hv
      rw [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact hX.mem_toFinset.mpr (hP n hn).1
    calc P.nodes.length = (P.nodes.map Prod.fst).length := (List.length_map _).symm
      _ = (P.nodes.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup P.nodup).symm
      _ ≤ hX.toFinset.card := Finset.card_le_card hsub
  · rw [List.map_map]
    exact List.attach_map_subtype_val P.nodes

/-- **H4 (generic).**  If the first node of a planar typed path has `x ≤ c` and its last
node has `x > c`, the path has a horizontal bond in tile column `c`: the step into the first
node with `x > c` goes from `x = c` to `x = c + 1` within one row. -/
theorem crosses_column (P : TypedPath 2 law) {c : ℤ} (hhead : P.head.1 0 ≤ c)
    (hlast : c < P.last.1 0) :
    ∃ s ∈ P.toLatticePath.bonds, ∃ r, HorizontalAt s c r := by
  rcases TypedWord.exists_firstIndex P.nodes (fun p => c < p 0)
      ⟨P.last, P.last_mem, hlast⟩ with ⟨s, hs, hsq, hbefore⟩
  have hspos : s ≠ 0 := by
    rintro rfl
    rw [head_eq_getElem] at hhead
    exact absurd hsq (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hprev : ¬c < (P.nodes[t]'(by omega)).1 0 := hbefore t (Nat.lt_succ_self t)
  have hstep := P.chain.getElem t hs
  have hle := PositiveRouteStep.coord_le hstep 0
  have hx : (P.nodes[t]'(by omega)).1 0 = c := by omega
  have hx' : (P.nodes[t + 1]).1 0 = c + 1 := by omega
  refine ⟨_, P.mem_toLatticePath_bonds t hs, (P.nodes[t]'(by omega)).1 1, rfl, ?_,
    Or.inl ⟨hx, hx'⟩⟩
  show (P.nodes[t + 1]).1 1 = (P.nodes[t]'(by omega)).1 1
  obtain ⟨⟨ax, sg⟩, hpos, -⟩ := hstep
  have h0 := congrFun hpos 0
  have h1 := congrFun hpos 1
  fin_cases ax <;> cases sg <;>
    simp [Position.translate_apply, Direction.step, Pi.single_apply, AxisSign.coefficient]
      at h0 h1 <;> omega

end TypedPath

end Paths
end ATAM

namespace MW17

open ATAM ATAM.Paths Simulation

universe u v

variable {Label : Type v} [DecidableEq Label]

/-- **H1.**  A planar typed path is *h-successful*: it is seed-anchored (inventory tiles,
vacant in the seed, positive bond from an occupied seed node to its first node) and
height-last at `h` (last node at height `h`, all earlier nodes strictly below). -/
def HSucc (S : System 2 Label) (h : ℤ) (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  (∃ parent, SeedAnchored S parent P) ∧ P.HeightLast 1 h

namespace HSucc

variable {S : System 2 Label} {h : ℤ} {P : TypedPath 2 S.glue.interactionLaw}

/-- Every node of an h-successful path is at height at most `h`. -/
theorem nodes_height_le (hP : HSucc S h P) : ∀ n ∈ P.nodes, n.1 1 ≤ h := by
  intro n hn
  have hsplit := List.dropLast_append_getLast P.ne_nil
  rw [← hsplit, List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl
  · exact le_of_lt (hP.2.2 n hn)
  · exact le_of_eq hP.2.1

/-- At temperature one the nodes of an h-successful path are exactly placed in a finitely
produced state (PATH2). -/
theorem placed (htemp : S.TemperatureOne) (hP : HSucc S h P) :
    ∃ β : S.State, S.Producible β ∧ ∀ n ∈ P.nodes, β.1 n.1 = some n.2 := by
  obtain ⟨⟨parent, hanch⟩, -⟩ := hP
  obtain ⟨β, -, hfin, hplaced, -⟩ := anchored_placementRun S htemp hanch
  exact ⟨β, hfin.toProduces S, hplaced⟩

/-- **H2 (h-successful paths in a finite set).**  If every node of every h-successful path
lies in a finite position set `X`, the set of h-successful paths is finite. -/
theorem finite_of_finitePositions (S : System 2 Label) (h : ℤ) {X : Set (Position 2)}
    (hX : X.Finite) (hsub : ∀ P, HSucc S h P → ∀ n ∈ P.nodes, n.1 ∈ X) :
    {P | HSucc S h P}.Finite := by
  refine (TypedPath.finite_of_finitePositions (law := S.glue.interactionLaw) hX
    (T := (S.tileSet : Set (TileType 2 (GluePort Label)))) S.tileSet.finite_toSet).subset ?_
  intro P hP n hn
  obtain ⟨parent, hanch⟩ := hP.1
  exact ⟨hsub P hP n hn, hanch.inventory n hn⟩

end HSucc

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

/-- The zone below height `h` is finite. -/
theorem zone_below_finite (N : ℕ) {m : ℤ} (hm : 0 < m) (h : ℤ) :
    {v : Position 2 | v ∈ zone N m ∧ v 1 ≤ h}.Finite := by
  refine (((Set.finite_Icc (-m) ((N + 3) * m - 1)).prod (Set.finite_Icc (-m) h)).image
    (fun q : ℤ × ℤ => Witness.FlippedL.point q.1 q.2)).subset ?_
  rintro v ⟨hv, hvh⟩
  refine ⟨(v 0, v 1), ?_, (Witness.FlippedL.eq_point v).symm⟩
  simp only [zone, Set.mem_ofPred_eq] at hv
  simp only [Set.mem_prod, Set.mem_Icc]
  rcases hv with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, c⟩
  · refine ⟨⟨by linarith, by nlinarith⟩, by linarith, hvh⟩
  · refine ⟨⟨a, by nlinarith⟩, by linarith, hvh⟩
  · refine ⟨⟨by nlinarith, b⟩, by linarith, hvh⟩

/-- **H2 (MW17 instance).**  At temperature one, under `EquivalentProductions` with the
flipped-L target, the set `H` of h-successful simulator paths is finite, for every `h`. -/
theorem HSucc.finite (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    (h : ℤ) : {P | HSucc S h P}.Finite := by
  refine HSucc.finite_of_finitePositions S h
    (zone_below_finite N (Blocks.scaleInt_pos scale) h) ?_
  intro P hP n hn
  obtain ⟨β, hβ, hplaced⟩ := hP.placed htemp
  refine ⟨support_subset_zone heq hβ ?_, hP.nodes_height_le n hn⟩
  rw [Configuration.mem_support, hplaced n hn]
  exact Option.some_ne_none _

end Instance

/-- **H3 (generic).**  At temperature one, let every seed cell lie at height `≤ h − 2`.  If a
produced state `β` has a tile at height `≥ h`, then some h-successful path consists of tiles
of `β`. -/
theorem exists_hsucc_of_high_of_seedBelow (S : System 2 Label) (htemp : S.TemperatureOne)
    {h : ℤ} (hseed : ∀ p ∈ S.seed.support, p 1 + 1 < h) {β : S.State} (hβ : S.Producible β)
    {v : Position 2} {t : TileType 2 (GluePort Label)} (hv : β.1 v = some t)
    (hhigh : h ≤ v 1) :
    ∃ P : TypedPath 2 S.glue.interactionLaw, HSucc S h P ∧ ∀ n ∈ P.nodes, β.1 n.1 = some n.2 := by
  have hvseed : v ∉ S.seed.support := fun hm => by
    have := hseed v hm
    omega
  obtain ⟨parent, P, hP, hlast, hβP⟩ := produced_existsAnchoredPath S htemp hβ hv hvseed
  have hpar : parent.1 ∈ S.seed.support := by
    have hocc := hP.parent_occupied
    change S.seed parent.1 = some parent.2 at hocc
    rw [Configuration.mem_support, hocc]
    exact Option.some_ne_none _
  have hhead : P.head.1 1 < h := by
    have h1 := PositiveRouteStep.coord_le hP.parent_step 1
    have h2 := hseed _ hpar
    omega
  have hreach : ∃ n ∈ P.nodes, h ≤ n.1 1 := ⟨P.last, P.last_mem, by rw [hlast]; exact hhigh⟩
  obtain ⟨s, hs, -, hsh, hbelow, -⟩ := firstHeight_prefix P 1 h hhead hreach
  refine ⟨P.take (s + 1) (Nat.succ_pos s), ⟨⟨parent, hP.take (s + 1) (Nat.succ_pos s)⟩, ?_, ?_⟩,
    fun n hn => hβP n (P.take_subset _ _ n hn)⟩
  · rw [TypedPath.take_last P (s + 1) (Nat.succ_pos s) (by omega)]
    exact hsh
  · intro n hn
    rw [TypedPath.take_nodes, List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some,
      List.dropLast_concat] at hn
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
    rw [List.getElem_take]
    rw [List.length_take] at hk
    exact hbelow k (by omega)

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

/-- **H3 (MW17 instance).**  At temperature one, under `EquivalentProductions` with the
flipped-L target, a produced simulator state with a tile at height `≥ h = 10m` contains
some h-successful path. -/
theorem exists_hsucc_of_high (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {β : S.State} (hβ : S.Producible β) {v : Position 2}
    {t : TileType 2 (GluePort SimulatorLabel)} (hv : β.1 v = some t)
    (hhigh : height (Blocks.scaleInt scale) ≤ v 1) :
    ∃ P : TypedPath 2 S.glue.interactionLaw,
      HSucc S (height (Blocks.scaleInt scale)) P ∧ ∀ n ∈ P.nodes, β.1 n.1 = some n.2 := by
  refine exists_hsucc_of_high_of_seedBelow S htemp ?_ hβ hv hhigh
  intro p hp
  have hb := ((seed_support_cross heq (Witness.FlippedL.seed_support N)).2 p hp).2.2.2
  have hm := Blocks.scaleInt_pos scale
  simp only [height]
  omega

/-- **H4 (MW17 instance).**  At temperature one, under `EquivalentProductions` with the
flipped-L target, every h-successful path at `h = 10m` has a horizontal bond in every tile
column `c ∈ [2m, Nm − 1]`. -/
theorem hsucc_crosses_column (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {P : TypedPath 2 S.glue.interactionLaw} (hP : HSucc S (height (Blocks.scaleInt scale)) P)
    {c : ℤ} (hc1 : 2 * Blocks.scaleInt scale ≤ c)
    (hc2 : c ≤ (N : ℤ) * Blocks.scaleInt scale - 1) :
    ∃ s ∈ P.toLatticePath.bonds, ∃ r, HorizontalAt s c r := by
  have hm := Blocks.scaleInt_pos scale
  refine P.crosses_column ?_ ?_
  · obtain ⟨⟨parent, hanch⟩, -⟩ := hP
    have hpar : parent.1 ∈ S.seed.support := by
      have hocc := hanch.parent_occupied
      change S.seed parent.1 = some parent.2 at hocc
      rw [Configuration.mem_support, hocc]
      exact Option.some_ne_none _
    have h1 := PositiveRouteStep.coord_le hanch.parent_step 0
    have h2 := ((seed_support_cross heq (Witness.FlippedL.seed_support N)).2 _ hpar).2.1
    omega
  · obtain ⟨β, hβ, hplaced⟩ := hP.placed htemp
    have hz := support_subset_zone heq hβ (v := P.last.1) (by
      rw [Configuration.mem_support, hplaced _ P.last_mem]
      exact Option.some_ne_none _)
    have hy : 2 * Blocks.scaleInt scale ≤ P.last.1 1 := by
      rw [hP.2.1]; simp only [height]; omega
    have := (zone_high hz hy).1
    omega

end Instance

/-! ### Non-vacuity: the scale-one identity self-simulation of `T_N` -/

/-- H3 is non-vacuous: for the identity self-simulation of `T_N` at scale one
(`h = 10`), the terminal `K_∞` has a tile at `(N+1, 10)`, so it contains an h-successful
path. -/
theorem identity_exists_hsucc (N : ℕ) :
    ∃ P : TypedPath 2 (Witness.FlippedL.system.{u} N).glue.interactionLaw,
      HSucc (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) P ∧
        ∀ n ∈ P.nodes, (Witness.FlippedL.full.{u} N).1 n.1 = some n.2 := by
  have hpos : Witness.FlippedL.pos N (N + 1 + 10) = Witness.FlippedL.point (N + 1) 10 := by
    rw [Witness.FlippedL.pos_of_lt (by omega)]
    congr 1
    push_cast
    ring
  refine exists_hsucc_of_high (Witness.FlippedL.temperature_one N)
    (identity_equivalentProductions _) (Witness.FlippedL.full_producible N) (v := Witness.FlippedL.point (N + 1) 10)
    (by rw [← hpos]; exact Witness.FlippedL.full_pos N (N + 1 + 10)) ?_
  simp [height, Blocks.scaleInt, Witness.FlippedL.point_one]

/-- H2 is non-vacuous on the same witness: the set of h-successful paths of `T_N` at
`h = 10` is finite (and nonempty by `identity_exists_hsucc`). -/
theorem identity_hsucc_finite (N : ℕ) :
    {P | HSucc (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) P}.Finite :=
  HSucc.finite (Witness.FlippedL.temperature_one N) (identity_equivalentProductions _) _

/-- H4 is non-vacuous on the same witness: the h-successful path from
`identity_exists_hsucc` crosses every column `c ∈ [2, N − 1]`. -/
theorem identity_hsucc_crosses_column (N : ℕ) :
    ∃ P : TypedPath 2 (Witness.FlippedL.system.{u} N).glue.interactionLaw,
      HSucc (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) P ∧
        ∀ c : ℤ, 2 ≤ c → c ≤ (N : ℤ) - 1 →
          ∃ s ∈ P.toLatticePath.bonds, ∃ r, HorizontalAt s c r := by
  obtain ⟨P, hP, -⟩ := identity_exists_hsucc.{u} N
  refine ⟨P, hP, fun c hc1 hc2 => ?_⟩
  exact hsucc_crosses_column (Witness.FlippedL.temperature_one N)
    (identity_equivalentProductions _) hP
    (by simpa [Blocks.scaleInt] using hc1) (by simpa [Blocks.scaleInt] using hc2)

end MW17
end Tile
