/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegion
import Tile.ATAM.Paths.Anchored

/-!
# MRW20 Claim 3.14: one common route word growing after both prefixes, or a conflict (row 34)

MRW20 PLAN v10 §2 row **34** (Claim 3.14, mrw. 1659–1772).

> There is a path `R` such that `P_{0..i}R` and `P_{0..j}(R + P_iP_j)` are producible paths, and
> exactly one of: `pos(R) = r` and `R` conflicts with neither `P_{i+1..k}` nor
> `P_{j+1..k} + P_jP_i`; or `pos(R)` is a strict prefix of `r` and `P` is fragile.

Reading (S23/SL10 repairs, readings S2a §4 and an earlier draft `TwoWay/STATEMENTS`):

* `r` is the DEG-normalised route `r̂ = Route.cutRoute h` (row 28a).
* `R` (`commonWord h`) is a possibly empty `TypedWord`: on the longest conflict-free prefix of `r̂`
  (`cleanPrefix h`) the tile at `r̂_s` is `P_a` if `r̂_s = pos(P_a)`, `i+1 ≤ a ≤ k`, and
  `P_b + P_jP_i` otherwise (`routeTile`); a conflict at a position is two different tile types
  of the two copies there (`ConflictAt`).
* Each produced object is an existing `TypedPath` with an exact node list, seed-anchored through
  the parent of `P` (`SeedAnchored`): `P_{0..i} R` and `P_{0..j} (R + P_iP_j)`.
* In the conflict branch the **actual conflicting tile is appended** (S23): the first
  conflicting route vertex `x = r̂_{|R|}` is entered along a route edge of `G'`.  If that edge is
  a translated edge `{P_n, P_{n+1}} + P_jP_i`, the tile `P_b + P_jP_i` is appended after
  `P_{0..i} R` at `x = pos(P_a)` (conflict with `P_a`); if it is an original edge, the tile
  `P_a + P_iP_j` is appended after `P_{0..j}(R + P_iP_j)` at `x + P_iP_j = pos(P_b)` (conflict
  with `P_b`).  When `R` is empty, `x = pos(P_{i+1})`, `b = j+1`, and `P_{j+1} + P_jP_i` is
  appended after `P_{0..i}` through the common east glue of `P_i` and `P_j`.  (The printed
  index "`P_{a+1}`" of mrw. 1722/1757 is the tile of the edge into `r_{s₀}`, which need not be
  the successor of the tile at `r_{s₀−1}`; the edge family decides the side.)  `RouteConflict`
  records both directions with the appended placement, its workspace (`C`, resp. `D`) membership
  and the differing source tile.

Hypotheses.  `P` is seed-anchored (producible); `(i, j, k)` a shield.  The `i`-side facts use
Claim 3.3 (`IsShield.claim33`) only and are unconditional (`common_route_i`).  The `j`-side
facts (`P_{0..j}(R + P_iP_j)` producible, and the `j`-side appended tile) need the translated
route to avoid `σ ∪ P_{0..j}`, which the paper gets from Claim 3.13 (`R ⊂ D`) and Claim 3.12;
here Claim 3.13 is the explicit premise `Route.TranslatedRouteInD h` (row 33, statement in
`RouteRegion`; open).  Fragility is read with temperature one (`anchored_placementRun`).

Exported: `TwoWay.common_route_or_conflict` (row 34), `TwoWay.common_route_i`,
`TwoWay.RouteConflict.fragile`, `TwoWay.workspaceConflict_finite` (the conflicting placement
appended to an exact run from the seed, `fragilePath_of_lastPlacement`).
-/

namespace Tile
namespace MRW20
namespace TwoWay

open Geometry Geometry.Planar ATAM ATAM.Paths Route

variable {Label : Type*} [DecidableEq Label]

/-! ## Path steps -/

section Steps

variable {law : Model.InteractionLaw (GluePort Label)}

/-- Consecutive nodes of a typed path carry a positive route step. -/
theorem pathNode_step (P : TypedPath 2 law) {n : ℕ} (hn : n + 1 < P.nodes.length) :
    PositiveRouteStep law (pathNode P n) (pathNode P (n + 1)) := by
  rw [pathNode_eq_getElem P (by omega), pathNode_eq_getElem P hn]
  exact List.isChain_iff_getElem.mp P.chain n hn

/-- A positive route step read backwards (the bond is symmetric). -/
theorem positiveRouteStep_symm {a b : Node 2 (GluePort Label)}
    (hs : PositiveRouteStep law a b) : PositiveRouteStep law b a := by
  obtain ⟨dir, hpos, hstr⟩ := hs
  refine ⟨dir.opposite, ?_, ?_⟩
  · rw [← hpos, Direction.step_opposite]
    unfold Position.translate
    funext c; simp only [Pi.add_apply, Pi.neg_apply]; omega
  · rw [bondStrength_reverse]; exact hstr

/-- **The east seam.**  If glues `a` and `b` both point east with the same east port of `P_a`
and `P_b`, then `P_a` binds the tile type of `P_{b+1}` placed at `pos(P_{a+1})`. -/
theorem east_seam (P : TypedPath 2 law) {a b : ℕ} (ha : GluePoints P a east)
    (hb : GluePoints P b east) (hglue : (pathNode P a).2 east = (pathNode P b).2 east) :
    PositiveRouteStep law (pathNode P a) (pathPos P (a + 1), (pathNode P (b + 1)).2) := by
  obtain ⟨dir, hpos, hstr⟩ := pathNode_step P hb.1
  have e2 : (west : Direction 2).step = -(east : Direction 2).step := by
    rw [show (west : Direction 2) = east.opposite from rfl, Direction.step_opposite]
  have hdir : dir = west := by
    apply Direction.step_injective
    have h1 : dir.step + pathPos P (b + 1) = pathPos P b := hpos
    rw [hb.2] at h1
    unfold Position.translate at h1
    rw [e2]
    funext c
    have := congrFun h1 c
    simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
    omega
  subst hdir
  refine ⟨west, ?_, ?_⟩
  · show west.step + pathPos P (a + 1) = pathPos P a
    rw [ha.2]
    unfold Position.translate
    rw [e2]
    funext c; simp only [Pi.add_apply, Pi.neg_apply]; omega
  · have hs : 0 < law.strength ((pathNode P (b + 1)).2 west) ((pathNode P b).2 east) := hstr
    show 0 < law.strength ((pathNode P (b + 1)).2 west) ((pathNode P a).2 east)
    rw [hglue]; exact hs

end Steps

/-! ## Growing a word after a prefix of `P` -/

section Grow

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

theorem take_succ_nodes {a : ℕ} (ha : a < P.nodes.length) :
    P.nodes.take (a + 1) = P.nodes.take a ++ [pathNode P a] := by
  rw [pathNode_eq_getElem P ha]
  exact List.take_succ_eq_append_getElem ha

theorem mem_take_nodes {a : ℕ} {n : Node 2 (GluePort Label)} (hn : n ∈ P.nodes.take (a + 1)) :
    ∃ m ≤ a, m < P.nodes.length ∧ n = pathNode P m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hn
  rw [List.length_take] at hm
  refine ⟨m, by omega, by omega, ?_⟩
  rw [List.getElem_take, pathNode_eq_getElem P (by omega)]

/-- **Growth after a prefix.**  A simple positive word `Q` that binds to `P_a`, uses inventory
tiles, avoids the seed and avoids `P_{0..a}` extends the seed-anchored `P_{0..a}`: the node list
`P_{0..a} Q` is a seed-anchored typed path through the parent of `P`. -/
theorem grow_after {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) {a : ℕ}
    (ha : a < P.nodes.length) (Q : TypedWord 2 (GluePort Label))
    (hQ : TypedWord.SimplePositive S.glue.interactionLaw Q)
    (hseam : ∀ y ∈ Q.head?, PositiveRouteStep S.glue.interactionLaw (pathNode P a) y)
    (hinv : ∀ n ∈ Q, n.2 ∈ S.tileSet) (hseed : ∀ n ∈ Q, n.1 ∉ S.seed.support)
    (hpre : ∀ n ∈ Q, ∀ m ≤ a, n.1 ≠ pathPos P m) :
    ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (a + 1) ++ Q := by
  have htake : P.nodes.take (a + 1) ≠ [] := by
    rw [take_succ_nodes ha]; simp
  have hsimple : TypedWord.SimplePositive S.glue.interactionLaw (P.nodes.take (a + 1) ++ Q) := by
    refine (TypedWord.simplePositive_append _ _).mpr ⟨P.simple.take _, hQ, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨n, hn, rfl⟩ := TypedWord.mem_positions.mp hx
      obtain ⟨n', hn', rfl⟩ := TypedWord.mem_positions.mp hy
      obtain ⟨m, hm, -, rfl⟩ := mem_take_nodes hn
      exact hpre n' hn' m hm hxy.symm
    · intro x hx y hy
      rw [take_succ_nodes ha, List.getLast?_concat, Option.mem_some_iff] at hx
      subst hx
      exact hseam y hy
  let W : TypedPath 2 S.glue.interactionLaw :=
    ⟨P.nodes.take (a + 1) ++ Q, List.append_ne_nil_of_left_ne_nil htake Q, hsimple⟩
  have hhead : W.head = P.head := by
    rw [TypedPath.head_eq_getElem, TypedPath.head_eq_getElem]
    show (P.nodes.take (a + 1) ++ Q)[0]'_ = _
    rw [List.getElem_append_left (by rw [List.length_take]; have := P.nodes_length_pos; omega),
      List.getElem_take]
  refine ⟨W, ⟨hP.parent_occupied, ?_, ?_, ?_⟩, rfl⟩
  · rw [hhead]; exact hP.parent_step
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hP.inventory n (List.mem_of_mem_take hn)
    · exact hinv n hn
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hP.vacant n (List.mem_of_mem_take hn)
    · have := hseed n hn
      simp only [Configuration.support, Set.mem_ofPred_eq, not_not] at this
      exact this

end Grow

/-! ## Facts on the normalised route `r̂` -/

section RouteFacts

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem route_facts (h : IsShield S P i j k) :
    (route h).Nodup ∧ (route h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ route h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ route h, h.cut.ClosedRight (scale4Position x) := by
  have hq := qStar_admissible h
  have he := qStar_eq_cons h
  have hnd := hq.nodup
  rw [he, List.nodup_cons] at hnd
  have hch := hq.edges
  rw [he] at hch
  refine ⟨hnd.2, hch.tail, fun x hx => ⟨hq.vertices x (by rw [he]; exact List.mem_cons_of_mem _ hx),
    fun e => hnd.1 (e ▸ hx)⟩, fun x hx => hq.curve _ (Or.inr (Or.inl ⟨x, ?_, rfl⟩))⟩
  rw [he]; exact hx

theorem cutRoute_facts (h : IsShield S P i j k) :
    (cutRoute h).Nodup ∧ (cutRoute h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ cutRoute h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ cutRoute h, h.cut.ClosedRight (scale4Position x) := by
  obtain ⟨t, ht⟩ := cutRoute_prefix h
  obtain ⟨h1, h2, h3, h4⟩ := route_facts h
  rw [← ht] at h1 h2 h3 h4
  exact ⟨(List.nodup_append.mp h1).1, (List.isChain_append.mp h2).1,
    fun x hx => h3 x (List.mem_append_left _ hx), fun x hx => h4 x (List.mem_append_left _ hx)⟩

/-- Edges of `r̂` are original or translated source edges (never the entry edge). -/
theorem edge_cases (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) :
    (∃ n n', i + 1 ≤ n ∧ n ≤ k ∧ i + 1 ≤ n' ∧ n' ≤ k ∧ y = pathPos P n ∧ x = pathPos P n' ∧
        PositiveRouteStep S.glue.interactionLaw (pathNode P n) (pathNode P n')) ∨
      ∃ n n', j + 1 ≤ n ∧ n ≤ k ∧ j + 1 ≤ n' ∧ n' ≤ k ∧
        y = Position.translate (backShift P i j) (pathPos P n) ∧
        x = Position.translate (backShift P i j) (pathPos P n') ∧
        PositiveRouteStep S.glue.interactionLaw (pathNode P n) (pathNode P n') := by
  have hk := h.lt_len
  rcases he with hE | ⟨n, hn1, hn2, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rcases Sym2.eq_iff.mp hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hy
    · exact absurd rfl hx
  · left
    rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, n + 1, hn1, by omega, by omega, by omega, rfl, rfl, pathNode_step P (by omega)⟩
    · exact ⟨n + 1, n, by omega, by omega, hn1, by omega, rfl, rfl,
        positiveRouteStep_symm (pathNode_step P (by omega))⟩
  · right
    rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, n + 1, hn1, by omega, by omega, by omega, rfl, rfl, pathNode_step P (by omega)⟩
    · exact ⟨n + 1, n, by omega, by omega, hn1, by omega, rfl, rfl,
        positiveRouteStep_symm (pathNode_step P (by omega))⟩

end RouteFacts

/-! ## The common route word -/

section Common

variable {S : System 2 Label}

section Defs

variable (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ)

/-- `x = pos(P_a)` for some `i+1 ≤ a ≤ k`. -/
def OrigAt (x : Position 2) : Prop := ∃ a, i + 1 ≤ a ∧ a ≤ k ∧ pathPos P a = x

/-- `x = pos(P_b) + P_jP_i` for some `j+1 ≤ b ≤ k`. -/
def TransAt (x : Position 2) : Prop :=
  ∃ b, j + 1 ≤ b ∧ b ≤ k ∧ Position.translate (backShift P i j) (pathPos P b) = x

/-- **Row 34 (mrw. 1673–1676).**  The two copies `P_{i+1..k}` and `P_{j+1..k} + P_jP_i` put
different tile types at `x`. -/
def ConflictAt (x : Position 2) : Prop :=
  ∃ a b, i + 1 ≤ a ∧ a ≤ k ∧ j + 1 ≤ b ∧ b ≤ k ∧ pathPos P a = x ∧
    Position.translate (backShift P i j) (pathPos P b) = x ∧ (pathNode P a).2 ≠ (pathNode P b).2

/-- **Row 34 (mrw. 1678–1684).**  The tile of `R` at a route position: `P_a` if `x = pos(P_a)`,
else `P_b + P_jP_i`. -/
noncomputable def routeTile (x : Position 2) : TileType 2 (GluePort Label) := by
  classical exact
    if hx : OrigAt P i k x then (pathNode P hx.choose).2
    else if hx' : TransAt P i j k x then (pathNode P hx'.choose).2 else P.head.2

/-- The node of `R` at a route position. -/
noncomputable def routeNode (x : Position 2) : Node 2 (GluePort Label) := (x, routeTile P i j k x)

/-- **Row 34, "R conflicts with neither copy"**: a node agrees with every tile of
`P_{i+1..k}` and of `P_{j+1..k} + P_jP_i` at its position. -/
def AgreesBoth (n : Node 2 (GluePort Label)) : Prop :=
  (∀ a, i + 1 ≤ a → a ≤ k → pathPos P a = n.1 → (pathNode P a).2 = n.2) ∧
    ∀ b, j + 1 ≤ b → b ≤ k → Position.translate (backShift P i j) (pathPos P b) = n.1 →
      (pathNode P b).2 = n.2

end Defs

variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem routeTile_agrees (hk : k < P.nodes.length) {x : Position 2}
    (hx : OrigAt P i k x ∨ TransAt P i j k x) (hc : ¬ConflictAt P i j k x) :
    AgreesBoth P i j k (routeNode P i j k x) := by
  classical
  unfold routeNode routeTile
  by_cases ho : OrigAt P i k x
  · rw [dif_pos ho]
    obtain ⟨h1, h2, h3⟩ := ho.choose_spec
    refine ⟨fun a ha1 ha2 ha => ?_, fun b hb1 hb2 hb => ?_⟩
    · have : a = ho.choose := pathPos_inj P (by omega) (by omega) (ha.trans h3.symm)
      rw [this]
    · by_contra hne
      exact hc ⟨_, b, h1, h2, hb1, hb2, h3, hb, fun e => hne e.symm⟩
  · rw [dif_neg ho]
    have ht : TransAt P i j k x := hx.resolve_left ho
    rw [dif_pos ht]
    obtain ⟨h1, h2, h3⟩ := ht.choose_spec
    refine ⟨fun a ha1 ha2 ha => absurd ⟨a, ha1, ha2, ha⟩ ho, fun b hb1 hb2 hb => ?_⟩
    have e : pathPos P b = pathPos P ht.choose :=
      Position.translate_injective _ (hb.trans h3.symm)
    rw [pathPos_inj P (by omega) (by omega) e]

theorem routeTile_mem (x : Position 2) : ∃ n ∈ P.nodes, n.2 = routeTile P i j k x := by
  classical
  unfold routeTile
  have mem : ∀ m, m ≤ k → m < P.nodes.length → pathNode P m ∈ P.nodes := fun m _ hm => by
    rw [pathNode_eq_getElem P hm]; exact List.getElem_mem hm
  by_cases ho : OrigAt P i k x
  · rw [dif_pos ho]
    by_cases hm : ho.choose < P.nodes.length
    · exact ⟨_, mem _ ho.choose_spec.2.1 hm, rfl⟩
    · refine ⟨P.head, ?_, ?_⟩
      · rw [P.head_eq_getElem]; exact List.getElem_mem _
      · unfold pathNode
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  · rw [dif_neg ho]
    by_cases ht : TransAt P i j k x
    · rw [dif_pos ht]
      by_cases hm : ht.choose < P.nodes.length
      · exact ⟨_, mem _ ht.choose_spec.2.1 hm, rfl⟩
      · refine ⟨P.head, ?_, ?_⟩
        · rw [P.head_eq_getElem]; exact List.getElem_mem _
        · unfold pathNode
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    · rw [dif_neg ht]
      exact ⟨P.head, by rw [P.head_eq_getElem]; exact List.getElem_mem _, rfl⟩

/-- Vertices of `r̂` are positions of one of the two copies. -/
theorem orig_or_trans (h : IsShield S P i j k) {x : Position 2} (hx : x ∈ cutRoute h) :
    OrigAt P i k x ∨ TransAt P i j k x := by
  obtain ⟨hv, hne⟩ := (cutRoute_facts h).2.2.1 x hx
  rcases hv with rfl | ⟨n, h1, h2, rfl⟩ | ⟨n, h1, h2, rfl⟩
  · exact absurd rfl hne
  · exact Or.inl ⟨n, h1, h2, rfl⟩
  · exact Or.inr ⟨n, h1, h2, rfl⟩

/-- Two agreeing nodes on a route edge are bonded. -/
theorem routeBond (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ∈ cutRoute h) (hx : x ∈ cutRoute h) {ty tx : TileType 2 (GluePort Label)}
    (hay : AgreesBoth P i j k (y, ty)) (hax : AgreesBoth P i j k (x, tx)) :
    PositiveRouteStep S.glue.interactionLaw (y, ty) (x, tx) := by
  rcases edge_cases h he ((cutRoute_facts h).2.2.1 y hy).2 ((cutRoute_facts h).2.2.1 x hx).2 with
    ⟨n, n', h1, h2, h3, h4, rfl, rfl, hs⟩ | ⟨n, n', h1, h2, h3, h4, rfl, rfl, hs⟩
  · have e1 : (pathNode P n).2 = ty := hay.1 n h1 h2 rfl
    have e2 : (pathNode P n').2 = tx := hax.1 n' h3 h4 rfl
    rw [← e1, ← e2]; exact hs
  · have e1 : (pathNode P n).2 = ty := hay.2 n h1 h2 rfl
    have e2 : (pathNode P n').2 = tx := hax.2 n' h3 h4 rfl
    rw [← e1, ← e2]; exact hs.translate _

theorem mem_takeWhile_imp' {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · assumption
      · exact mem_takeWhile_imp' hx
    · simp at hx

open Classical in
/-- **Row 34.**  The longest prefix of `r̂` without a conflict position (`r̂_{0..s₀−1}`). -/
noncomputable def cleanPrefix (h : IsShield S P i j k) : List (Position 2) :=
  (cutRoute h).takeWhile fun x => !decide (ConflictAt P i j k x)

/-- **Row 34 — the common route word `R`** (mrw. 1678–1684). -/
noncomputable def commonWord (h : IsShield S P i j k) : TypedWord 2 (GluePort Label) :=
  (cleanPrefix h).map (routeNode P i j k)

theorem cleanPrefix_prefix (h : IsShield S P i j k) : cleanPrefix h <+: cutRoute h :=
  List.takeWhile_prefix _

theorem mem_cleanPrefix (h : IsShield S P i j k) {x : Position 2} (hx : x ∈ cleanPrefix h) :
    x ∈ cutRoute h ∧ ¬ConflictAt P i j k x := by
  classical
  refine ⟨(cleanPrefix_prefix h).subset hx, ?_⟩
  have := mem_takeWhile_imp' hx
  simpa using this

theorem positions_commonWord (h : IsShield S P i j k) :
    TypedWord.positions (commonWord h) = cleanPrefix h := by
  simp [TypedWord.positions, commonWord, routeNode, Function.comp_def]

theorem agrees_commonWord (h : IsShield S P i j k) :
    ∀ n ∈ commonWord h, AgreesBoth P i j k n := by
  intro n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hx1, hx2⟩ := mem_cleanPrefix h hx
  exact routeTile_agrees (by have := h.lt_len; omega) (orig_or_trans h hx1) hx2

theorem chain_of_mem {α : Type*} {R R' : α → α → Prop} {l : List α} (hc : l.IsChain R)
    (himp : ∀ x ∈ l, ∀ y ∈ l, R x y → R' x y) : l.IsChain R' := by
  rw [List.isChain_iff_getElem] at hc ⊢
  intro m hm
  exact himp _ (List.getElem_mem _) _ (List.getElem_mem _) (hc m hm)

theorem cleanPrefix_nodup (h : IsShield S P i j k) : (cleanPrefix h).Nodup :=
  (cutRoute_facts h).1.sublist (cleanPrefix_prefix h).sublist

theorem cleanPrefix_chain (h : IsShield S P i j k) :
    (cleanPrefix h).IsChain (GraphEdge P i j k) := by
  obtain ⟨t, ht⟩ := cleanPrefix_prefix h
  have := (cutRoute_facts h).2.1
  rw [← ht] at this
  exact (List.isChain_append.mp this).1

theorem commonWord_simple (h : IsShield S P i j k) :
    TypedWord.SimplePositive S.glue.interactionLaw (commonWord h) := by
  refine ⟨by rw [positions_commonWord]; exact cleanPrefix_nodup h, ?_⟩
  unfold commonWord
  rw [List.isChain_map]
  refine chain_of_mem (cleanPrefix_chain h) fun y hy x hx he => ?_
  have hk := h.lt_len
  obtain ⟨hy1, hy2⟩ := mem_cleanPrefix h hy
  obtain ⟨hx1, hx2⟩ := mem_cleanPrefix h hx
  exact routeBond h he hy1 hx1 (routeTile_agrees (by omega) (orig_or_trans h hy1) hy2)
    (routeTile_agrees (by omega) (orig_or_trans h hx1) hx2)

theorem routeNode_succ (h : IsShield S P i j k) (hc : ¬ConflictAt P i j k (pathPos P (i + 1))) :
    routeNode P i j k (pathPos P (i + 1)) = pathNode P (i + 1) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have ha := routeTile_agrees (P := P) (i := i) (j := j) (k := k) (by omega)
    (Or.inl ⟨i + 1, le_rfl, by omega, rfl⟩) hc
  have e : (pathNode P (i + 1)).2 = routeTile P i j k (pathPos P (i + 1)) :=
    ha.1 (i + 1) le_rfl (by omega) rfl
  unfold routeNode
  rw [← e]
  rfl

/-- The first node of `R` (if any) is `P_{i+1}`. -/
theorem commonWord_head (h : IsShield S P i j k) :
    ∀ y ∈ (commonWord h).head?, y = pathNode P (i + 1) := by
  intro y hy
  obtain ⟨rest, hr⟩ := cutRoute_head h
  have hp := cleanPrefix_prefix h
  unfold commonWord at hy
  cases hcp : cleanPrefix h with
  | nil => rw [hcp] at hy; simp at hy
  | cons x t =>
    rw [hcp] at hy hp
    rw [hr] at hp
    have hx : x = pathPos P (i + 1) := (List.cons_prefix_cons.mp hp).1
    simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hy
    subst hy hx
    have hmem : pathPos P (i + 1) ∈ cleanPrefix h := by rw [hcp]; exact List.mem_cons_self ..
    exact routeNode_succ h (mem_cleanPrefix h hmem).2

end Common

/-! ## Row 34: the conflict witness -/

section Witness

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 34, conflict branch (S23: the actual conflicting tile is appended).**  Either
`P_{0..i} R z` is seed-anchored with `z` in the workspace `C` at `pos(P_a)`, `i+1 ≤ a ≤ k`, with
a tile type different from `P_a`; or `P_{0..j}(R + P_iP_j) z` is seed-anchored with `z` in `D`
at `pos(P_b)`, `j+1 ≤ b ≤ k`, with a tile type different from `P_b`.  In both cases `z` sits on
the next route vertex: `pos(R) ++ [z.1] <+: r̂` (resp. `pos(R) ++ [z.1 + P_jP_i] <+: r̂`). -/
def RouteConflict (h : IsShield S P i j k) (parent : Node 2 (GluePort Label))
    (R : TypedWord 2 (GluePort Label)) : Prop :=
  (∃ z : Node 2 (GluePort Label), ∃ W : TypedPath 2 S.glue.interactionLaw,
      SeedAnchored S parent W ∧ W.nodes = P.nodes.take (i + 1) ++ R ++ [z] ∧
      TypedWord.positions R ++ [z.1] <+: cutRoute h ∧ h.cut.ClosedRight (scale4Position z.1) ∧
      ∃ a, i + 1 ≤ a ∧ a ≤ k ∧ z.1 = pathPos P a ∧ z.2 ≠ (pathNode P a).2) ∨
    ∃ z : Node 2 (GluePort Label), ∃ W : TypedPath 2 S.glue.interactionLaw,
      SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) R ++ [z] ∧
      TypedWord.positions R ++ [Position.translate (backShift P i j) z.1] <+: cutRoute h ∧
      h.cutD.ClosedRight (scale4Position z.1) ∧
      ∃ b, j + 1 ≤ b ∧ b ≤ k ∧ z.1 = pathPos P b ∧ z.2 ≠ (pathNode P b).2

/-- **Row 34, fragility in the conflict branch** (mrw. 1751–1752, 1769–1770): the appended
anchored path produces `σ ∪ W` from the seed, which carries `z.2 ≠ type(P_a)` at `pos(P_a)`. -/
theorem lastNode_fragile (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    {W : TypedPath 2 S.glue.interactionLaw} (hW : SeedAnchored S parent W)
    {z : Node 2 (GluePort Label)} (hz : z ∈ W.nodes) {a : ℕ} (ha : a < P.nodes.length)
    (hpos : z.1 = pathPos P a) (hne : z.2 ≠ (pathNode P a).2) : FragilePath S P := by
  obtain ⟨β, -, hfin, hon, -⟩ := anchored_placementRun S htemperature hW
  refine ⟨β, hfin, pathNode P a, ?_, z.2, ?_, hne⟩
  · rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha
  · rw [show (pathNode P a).1 = z.1 from hpos.symm]; exact hon z hz

theorem RouteConflict.fragile (htemperature : S.TemperatureOne) {h : IsShield S P i j k}
    {parent : Node 2 (GluePort Label)} {R : TypedWord 2 (GluePort Label)}
    (hc : RouteConflict h parent R) : FragilePath S P := by
  have hk := h.lt_len
  rcases hc with ⟨z, W, hW, hWn, -, -, a, -, ha, hpos, hne⟩ | ⟨z, W, hW, hWn, -, -, b, -, hb, hpos,
      hne⟩
  · exact lastNode_fragile htemperature hW (by rw [hWn]; simp) (by omega) hpos hne
  · exact lastNode_fragile htemperature hW (by rw [hWn]; simp) (by omega) hpos hne

/-- **Row 34, finite witness** (B6, `fragilePath_of_lastPlacement`): for an anchored `W` whose
last node `z` conflicts with `P_a`, the run of `W` without `z` from the seed reaches `α`, `z` is
attachable to `α`, and `α + z` is finitely produced, carries `z` and conflicts with `P`. -/
theorem workspaceConflict_finite (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} {W : TypedPath 2 S.glue.interactionLaw}
    (hW : SeedAnchored S parent W) {pre : TypedWord 2 (GluePort Label)}
    {z : Node 2 (GluePort Label)} (hWn : W.nodes = pre ++ [z]) {a : ℕ} (ha : a < P.nodes.length)
    (hpos : z.1 = pathPos P a) (hne : z.2 ≠ (pathNode P a).2) :
    ∃ (J : List S.Placement) (α : S.State) (hz : S.CanAttach α z.1 z.2),
      S.PlacementRun S.seedState J α ∧
      S.PlacementRun S.seedState (J ++ [System.placementOfNode S z]) (S.attachState α z.1 z.2 hz) ∧
      S.FiniteProduces S.seedState (S.attachState α z.1 z.2 hz) ∧
      TypedWord.Conflict (S.attachState α z.1 z.2 hz).1 P.nodes ∧ FragilePath S P := by
  obtain ⟨β, hrun, -, -, -⟩ := anchored_placementRun S htemperature hW
  rw [hWn, List.map_append] at hrun
  obtain ⟨α, hJ, hzrun⟩ := System.PlacementRun.splitAppend S _ _ hrun
  cases hzrun with
  | cons enabled tail =>
    have hmem : pathNode P a ∈ P.nodes := by
      rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha
    obtain ⟨r1, r2, -, r4, r5⟩ := fragilePath_of_lastPlacement S P hJ
      (System.placementOfNode S z) enabled hmem hpos hne
    exact ⟨_, α, enabled, hJ, r1, r2, r4, r5⟩

end Witness

/-! ## Row 34: the theorem -/

section Main

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem not_seed_of_closedRight_cut (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {x : Position 2} (hx : h.cut.ClosedRight (scale4Position x)) :
    x ∉ S.seed.support ∧ ∀ m ≤ i, x ≠ pathPos P m := by
  refine ⟨fun hs => not_closedRight_of_strictLeft _ ((h.claim33 ⟨parent, hP⟩).1 x hs) hx,
    fun m hm e => ?_⟩
  rw [e] at hx
  exact not_closedRight_of_strictLeft _ ((h.claim33 ⟨parent, hP⟩).2 m hm) hx

theorem not_seed_of_closedRight_cutD (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {x : Position 2} (hx : h.cutD.ClosedRight (scale4Position x)) :
    x ∉ S.seed.support ∧ ∀ m ≤ j, x ≠ pathPos P m := by
  refine ⟨fun hs => not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).1 x hs) hx,
    fun m hm e => ?_⟩
  rw [e] at hx
  exact not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).2 m hm) hx

theorem inventory_commonWord (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) : ∀ n ∈ commonWord h, n.2 ∈ S.tileSet := by
  intro n hn
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
  obtain ⟨m, hm, e⟩ := routeTile_mem (P := P) (i := i) (j := j) (k := k) x
  unfold routeNode; rw [← e]; exact hP.inventory m hm

/-- **Row 34, the `i`-side** (unconditional; Claim 3.3 only).  `P_{0..i} R` is seed-anchored,
`pos(R) <+: r̂`, and `R` agrees with both copies. -/
theorem common_route_i (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) :
    TypedWord.positions (commonWord h) <+: cutRoute h ∧
      (∀ n ∈ commonWord h, AgreesBoth P i j k n) ∧
      ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ commonWord h := by
  have hk := h.lt_len
  have hik := h.lt_ik
  refine ⟨by rw [positions_commonWord]; exact cleanPrefix_prefix h, agrees_commonWord h, ?_⟩
  refine grow_after hP (by omega) _ (commonWord_simple h) ?_ (inventory_commonWord h hP) ?_ ?_
  · intro y hy
    rw [commonWord_head h y hy]
    exact pathNode_step P (by omega)
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact (not_seed_of_closedRight_cut h hP ((cutRoute_facts h).2.2.2 x
      (mem_cleanPrefix h hx).1)).1
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact (not_seed_of_closedRight_cut h hP ((cutRoute_facts h).2.2.2 x
      (mem_cleanPrefix h hx).1)).2

theorem translate_nodes_mem {v : Position 2} {R : TypedWord 2 (GluePort Label)}
    {n : Node 2 (GluePort Label)} (hn : n ∈ TypedWord.translate v R) :
    ∃ m ∈ R, n = Node.translate v m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  exact ⟨m, hm, rfl⟩

/-- **Row 34, the `j`-side** (needs row 33).  `P_{0..j}(R + P_iP_j)` is seed-anchored. -/
theorem common_route_j (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h) :
    ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) (commonWord h) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hD : ∀ n ∈ TypedWord.translate (fwdShift P i j) (commonWord h),
      h.cutD.ClosedRight (scale4Position n.1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := translate_nodes_mem hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact h33.vertex (mem_cleanPrefix h hx).1
  refine grow_after hP (by omega) _ ((commonWord_simple h).translate _) ?_ ?_ ?_ ?_
  · intro y hy
    have hy' : y ∈ ((commonWord h).head?).map (Node.translate (fwdShift P i j)) := by
      unfold TypedWord.translate at hy; rwa [List.head?_map] at hy
    obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy'
    rw [commonWord_head h y0 hy0]
    have hs := east_seam P h.east_j h.east_i h.same_glue.symm
    show PositiveRouteStep _ _ (Position.translate (fwdShift P i j) (pathPos P (i + 1)), _)
    rw [h.fwd_succ]; exact hs
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := translate_nodes_mem hn
    exact inventory_commonWord h hP m hm
  · intro n hn
    exact (not_seed_of_closedRight_cutD h hP (hD n hn)).1
  · intro n hn
    exact (not_seed_of_closedRight_cutD h hP (hD n hn)).2

/-- The first conflict position of `r̂`: `r̂ = clean ++ x :: rest` with `x` a conflict. -/
theorem exists_first_conflict (h : IsShield S P i j k) (hne : cleanPrefix h ≠ cutRoute h) :
    ∃ x rest, cutRoute h = cleanPrefix h ++ x :: rest ∧ ConflictAt P i j k x := by
  classical
  set p : Position 2 → Bool := fun x => !decide (ConflictAt P i j k x) with hp
  have e := List.takeWhile_append_dropWhile (p := p) (l := cutRoute h)
  have hd : (cutRoute h).dropWhile p ≠ [] := by
    intro hd
    rw [hd, List.append_nil] at e
    exact hne e
  refine ⟨((cutRoute h).dropWhile p).head hd, ((cutRoute h).dropWhile p).tail, ?_, ?_⟩
  · rw [List.cons_head_tail]; exact e.symm
  · have := List.head_dropWhile_not p hd
    simpa [hp] using this

theorem seam_i (h : IsShield S P i j k) :
    ∀ y ∈ (commonWord h).head?, PositiveRouteStep S.glue.interactionLaw (pathNode P i) y := by
  have hk := h.lt_len
  have hik := h.lt_ik
  intro y hy
  rw [commonWord_head h y hy]
  exact pathNode_step P (by omega)

theorem seam_j (h : IsShield S P i j k) :
    ∀ y ∈ (TypedWord.translate (fwdShift P i j) (commonWord h)).head?,
      PositiveRouteStep S.glue.interactionLaw (pathNode P j) y := by
  intro y hy
  have hy' : y ∈ ((commonWord h).head?).map (Node.translate (fwdShift P i j)) := by
    unfold TypedWord.translate at hy; rwa [List.head?_map] at hy
  obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy'
  rw [commonWord_head h y0 hy0]
  have hs := east_seam P h.east_j h.east_i h.same_glue.symm
  show PositiveRouteStep _ _ (Position.translate (fwdShift P i j) (pathPos P (i + 1)), _)
  rw [h.fwd_succ]; exact hs

theorem head?_append_left {α : Type*} {l l' : List α} (hl : l ≠ []) :
    (l ++ l').head? = l.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

theorem simple_snoc {law : Model.InteractionLaw (GluePort Label)} {R : TypedWord 2 (GluePort Label)}
    {z : Node 2 (GluePort Label)} (hR : TypedWord.SimplePositive law R)
    (hz : ∀ x ∈ TypedWord.positions R, x ≠ z.1)
    (hseam : ∀ y ∈ R.getLast?, PositiveRouteStep law y z) :
    TypedWord.SimplePositive law (R ++ [z]) := by
  refine (TypedWord.simplePositive_append _ _).mpr ⟨hR, ⟨by simp [TypedWord.positions],
    List.isChain_singleton _⟩, ?_, ?_⟩
  · intro x hx y hy
    simp only [TypedWord.positions, List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy; exact hz x hx
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy; exact hseam x hx

theorem pathNode_mem' {a : ℕ} (ha : a < P.nodes.length) : pathNode P a ∈ P.nodes := by
  rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha

/-- **Row 34, conflict branch** (mrw. 1715–1772, repaired S23): when `pos(R) ≠ r̂`, the
conflicting tile of the edge into the first conflict vertex is appended on one side. -/
theorem conflict_branch (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h ≠ cutRoute h) : RouteConflict h parent (commonWord h) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨x, rest, hl, a, b, ha1, ha2, hb1, hb2, hxa, hxb, hne⟩ := exists_first_conflict h hfull
  have hx : x ∈ cutRoute h := by rw [hl]; simp
  have hxpre : x ∉ cleanPrefix h := by
    have hnd := (cutRoute_facts h).1
    rw [hl, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 x hm x (List.mem_cons_self ..) rfl
  have hpref : cleanPrefix h ++ [x] <+: cutRoute h := ⟨rest, by rw [hl]; simp⟩
  have hC := (cutRoute_facts h).2.2.2 x hx
  have hDx := h33.vertex hx
  have hbx : pathPos P b = Position.translate (fwdShift P i j) x := translate_back_eq_iff.mp hxb
  rw [← hbx] at hDx
  have hRpos := positions_commonWord h
  by_cases hpn : cleanPrefix h = []
  · -- `R` is empty: the conflict is at `r̂_0 = pos(P_{i+1})`
    have hR : commonWord h = [] := by unfold commonWord; rw [hpn]; rfl
    obtain ⟨rest', hr⟩ := cutRoute_head h
    rw [hpn, List.nil_append, hr] at hl
    have hx1 : x = pathPos P (i + 1) := (List.cons.inj hl).1.symm
    have hai : a = i + 1 := pathPos_inj P (by omega) (by omega) (hxa.trans hx1)
    have hbj : b = j + 1 := pathPos_inj P (by omega) (by omega) (by rw [hbx, hx1, h.fwd_succ])
    subst hai hbj
    left
    obtain ⟨W, hW, hWn⟩ := grow_after hP (a := i) (by omega)
      [(pathPos P (i + 1), (pathNode P (j + 1)).2)]
      ⟨by simp [TypedWord.positions], List.isChain_singleton _⟩
      (by
        intro y hy
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy; exact east_seam P h.east_i h.east_j h.same_glue)
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; exact hP.inventory (pathNode P (j + 1)) (pathNode_mem' (by omega)))
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; rw [← hx1]; exact (not_seed_of_closedRight_cut h hP hC).1)
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; rw [← hx1]; exact (not_seed_of_closedRight_cut h hP hC).2)
    refine ⟨(pathPos P (i + 1), (pathNode P (j + 1)).2), W, hW,
      by rw [hWn, hR, List.append_nil], ?_, by rw [← hx1]; exact hC,
      i + 1, le_rfl, by omega, rfl, fun e => hne e.symm⟩
    rw [hR]
    show [pathPos P (i + 1)] <+: cutRoute h
    rw [hr]; exact ⟨rest', rfl⟩
  · -- `R` is nonempty: its last vertex `y` is joined to `x` by a route edge
    have hy := List.getLast_mem hpn
    set y := (cleanPrefix h).getLast hpn with hydef
    obtain ⟨hy1, hy2⟩ := mem_cleanPrefix h hy
    have hE : GraphEdge P i j k y x := by
      have hch := (cutRoute_facts h).2.1
      rw [hl, List.isChain_append] at hch
      exact hch.2.2 y (by rw [List.getLast?_eq_some_getLast hpn]; rfl) x rfl
    have hay := routeTile_agrees (P := P) (i := i) (j := j) (k := k) (by omega)
      (orig_or_trans h hy1) hy2
    have hRne : commonWord h ≠ [] := by unfold commonWord; simpa using hpn
    have hlast : (commonWord h).getLast? = some (routeNode P i j k y) := by
      unfold commonWord
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hpn]; rfl
    have hinvR := inventory_commonWord h hP
    rcases edge_cases h hE ((cutRoute_facts h).2.2.1 y hy1).2 ((cutRoute_facts h).2.2.1 x hx).2
      with ⟨n, n', h1, h2, h3, h4, hyn, hxn, hs⟩ | ⟨n, n', h1, h2, h3, h4, hyn, hxn, hs⟩
    · -- original edge: append `P_a + P_iP_j` after `P_{0..j}(R + P_iP_j)`
      have han : a = n' := pathPos_inj P (by omega) (by omega) (hxa.trans hxn)
      subst han
      have hty : routeTile P i j k y = (pathNode P n).2 := (hay.1 n h1 h2 hyn.symm).symm
      right
      set z : Node 2 (GluePort Label) := (pathPos P b, (pathNode P a).2) with hz
      have hsimple : TypedWord.SimplePositive S.glue.interactionLaw
          (TypedWord.translate (fwdShift P i j) (commonWord h) ++ [z]) := by
        refine simple_snoc ((commonWord_simple h).translate _) ?_ ?_
        · intro x' hx' e
          obtain ⟨m, hm, rfl⟩ := TypedWord.mem_positions.mp hx'
          obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
          obtain ⟨x'', hx'', rfl⟩ := List.mem_map.mp hm'
          have : x'' = x := Position.translate_injective _ (e.trans hbx)
          exact hxpre (this ▸ hx'')
        · intro y' hy'
          have : y' ∈ ((commonWord h).getLast?).map (Node.translate (fwdShift P i j)) := by
            unfold TypedWord.translate at hy'; rwa [List.getLast?_map] at hy'
          rw [hlast] at this
          simp only [Option.map_some, Option.mem_some_iff] at this
          subst this
          have e1 : Node.translate (fwdShift P i j) (routeNode P i j k y) =
              (Position.translate (fwdShift P i j) (pathPos P n), (pathNode P n).2) := by
            unfold routeNode Node.translate; rw [hty, hyn]
          rw [e1, hz, hbx, hxn]
          exact hs.translate _
      obtain ⟨W, hW, hWn⟩ := grow_after hP (a := j) (by omega) _ hsimple
        (by
          intro y' hy'
          rw [head?_append_left (by unfold TypedWord.translate; simpa using hRne)] at hy'
          exact seam_j h y' hy')
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            exact hinvR m' hm'
          · simp only [List.mem_singleton] at hm
            subst hm; exact hP.inventory (pathNode P a) (pathNode_mem' (by omega)))
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm'
            exact (not_seed_of_closedRight_cutD h hP (h33.vertex (mem_cleanPrefix h hx').1)).1
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cutD h hP hDx).1)
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm'
            exact (not_seed_of_closedRight_cutD h hP (h33.vertex (mem_cleanPrefix h hx').1)).2
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cutD h hP hDx).2)
      refine ⟨z, W, hW, by rw [hWn, List.append_assoc], ?_, hDx, b, hb1, hb2, rfl, hne⟩
      rw [hRpos]
      show cleanPrefix h ++ [Position.translate (backShift P i j) (pathPos P b)] <+: cutRoute h
      rw [hxb]; exact hpref
    · -- translated edge: append `P_b + P_jP_i` after `P_{0..i} R`
      have hbn : b = n' := pathPos_inj P (by omega) (by omega)
        (Position.translate_injective _ (hxb.trans hxn))
      subst hbn
      have hty : routeTile P i j k y = (pathNode P n).2 := (hay.2 n h1 h2 hyn.symm).symm
      left
      set z : Node 2 (GluePort Label) := (x, (pathNode P b).2) with hz
      have hsimple : TypedWord.SimplePositive S.glue.interactionLaw (commonWord h ++ [z]) := by
        refine simple_snoc (commonWord_simple h) ?_ ?_
        · intro x' hx' e
          rw [hRpos] at hx'
          have e' : x' = x := e
          exact hxpre (e' ▸ hx')
        · intro y' hy'
          rw [hlast, Option.mem_some_iff] at hy'
          subst hy'
          have e1 : routeNode P i j k y =
              (Position.translate (backShift P i j) (pathPos P n), (pathNode P n).2) := by
            unfold routeNode; rw [hty, hyn]
          rw [e1, hz, hxn]
          exact hs.translate _
      obtain ⟨W, hW, hWn⟩ := grow_after hP (a := i) (by omega) _ hsimple
        (by
          intro y' hy'
          rw [head?_append_left hRne] at hy'
          exact seam_i h y' hy')
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hinvR m hm
          · simp only [List.mem_singleton] at hm
            subst hm; exact hP.inventory (pathNode P b) (pathNode_mem' (by omega)))
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm
            exact (not_seed_of_closedRight_cut h hP
              ((cutRoute_facts h).2.2.2 x' (mem_cleanPrefix h hx').1)).1
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cut h hP hC).1)
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm
            exact (not_seed_of_closedRight_cut h hP
              ((cutRoute_facts h).2.2.2 x' (mem_cleanPrefix h hx').1)).2
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cut h hP hC).2)
      refine ⟨z, W, hW, by rw [hWn, List.append_assoc], ?_, hC, a, ha1, ha2, hxa.symm,
        fun e => hne e.symm⟩
      rw [hRpos]; exact hpref

/-- **Row 34 — Claim 3.14** (mrw. 1659–1772; repaired per S23/SL10).  For a seed-anchored `P`
with shield `(i, j, k)`, given row 33 (`E[r̂] + P_iP_j ⊆ D`): there is a common route word `R`
with `pos(R) <+: r̂`, agreeing with both copies `P_{i+1..k}` and `P_{j+1..k} + P_jP_i`, such that
`P_{0..i} R` and `P_{0..j}(R + P_iP_j)` are seed-anchored typed paths, and either `pos(R) = r̂`,
or `pos(R) ≠ r̂` and a conflicting tile is appended on one side (`RouteConflict`), so `P` is
fragile.  The two branches exclude each other. -/
theorem common_route_or_conflict (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (h33 : TranslatedRouteInD h) :
    ∃ R : TypedWord 2 (GluePort Label),
      TypedWord.positions R <+: cutRoute h ∧ (∀ n ∈ R, AgreesBoth P i j k n) ∧
      (∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ R) ∧
      (∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) R) ∧
      (TypedWord.positions R = cutRoute h ∨
        (TypedWord.positions R ≠ cutRoute h ∧ RouteConflict h parent R ∧ FragilePath S P)) := by
  obtain ⟨hpre, hagree, hWi⟩ := common_route_i h hP
  refine ⟨commonWord h, hpre, hagree, hWi, common_route_j h hP h33, ?_⟩
  by_cases hfull : cleanPrefix h = cutRoute h
  · left; rw [positions_commonWord, hfull]
  right
  have hc : RouteConflict h parent (commonWord h) := conflict_branch h hP h33 hfull
  exact ⟨by rw [positions_commonWord]; exact hfull, hc, hc.fragile htemperature⟩

end Main

end TwoWay
end MRW20
end Tile
