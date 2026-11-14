/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Visibility
import Tile.ATAM.Paths.Priority

/-!
# MW17: enclosing branches, pump escapes and the endpoint-aware candidate leaves

Plan §7.10 row `MW17/Branch` (contract: *exact EC-GRAM, same-call words, endpoint excluded
successor; ENDPT-P9 not exported*), §7.8 rows 41–46, nodes B0, B.P1–B.P4 (EC form), P9.mem.
Paper sources: MW17 Lemma 5.10 (pp. 25–32) and Definition 5.9; P r04 B1.2–B1.6 (the
endpoint-aware search), P r07 C2.7 (complete binders), D r08 B1 and C2 (EC-GRAM and the B.P4 /
P9.mem interface notes), D r09 C2 (same-call words, endpoint excluded successor, complete-word
visibility, P8 a member), F r04 §B1.1, F r04 §D.2, D r04 D.2 (P9 membership).

**Departures** (`GeoBeatsAt`, `DepartsAt`).  `GeoBeatsAt ε k A B`: the words agree before node
index `k` (typed), and at `k` the node of `B` is a strictly `ε`-later geometric continuation of
the common incoming edge than the node of `A` (`TurnBeats`; a type-only difference is not a
turn).  A candidate `V` departs from a grown reference `E` with excluded proposed successor
`z` at vertex `b` (`DepartsAt ε E z b V`) iff `GeoBeatsAt ε (b + 1) (E ++ [z]) V`: it agrees
with `E` through `b` and turns strictly `ε`-later than `E[b+1]`, or than `z` when `b` is the
last vertex of `E`.  Composition (`GeoBeatsAt.compose`) is P9.cmp restricted to geometric
turns: at unequal indices the earlier difference survives, at equal indices the turn order is
transitive.

**EC-GRAM** (`EnlargedCandidate`, D r07 B1.1 / D r08 B1 / P r09 B6).  For a reference word `E`,
excluded successor `z`, cutoff index `k`, the column `c` of `ℓ` and the row `y` of the lowest
`ℓ`-edge `g`: `V ∈ C(E, z, k, g)` iff `V` is h-successful (`HSucc`: seed-anchored simple
positive path, last node at height `h`, all earlier below), departs from `(E, z)` at some
vertex `b ∈ [k+1, |E|−1]`, keeps the cutoff edge `E[k] E[k+1]` south-visible in the complete
`V` (`CutVisible`: every bond of `V`, joins included, is an obstacle), and has no horizontal
bond in column `c` below row `y` (`¬LowerCrossing`).  **EC** for `(E, z, k)` (`EC`): every
h-successful `V` departing at an allowed vertex hides the cutoff edge or has a lower
`ℓ`-crossing; `ec_iff_enlargedCandidates_empty`: EC is exactly emptiness of `C(E, z, k, g)`.

* **B0** (`EnclBranch`).  The branch record of Definition 5.9 for `P ∈ H` with lowest
  `ℓ`-edge index `p`, cutoff `k` (`p + 1 ≤ k`, `k + 1 < |P|`) and a typed simple positive branch
  `D`, `|D| ≥ 2`, with grown reference `E = P[0..k] D⁻` (`D⁻` omits the final proposed node):
  `E` is seed-anchored (hence replayable, PATH2); `pos D₀ = pos P_(k+1)`; the cutoff bond is
  south-visible in `E`; the last proposed node lies on the seed or on `P[0..k]`, or its
  incoming edge crosses `ℓ` strictly below `g_p`.  The cutoff bond `P_k → D₀` is a positive
  bond from the original tile `P_k` in the original direction (`EnclBranch.cutoff_bond`).  No
  SLC/FHE/seal, nowhere-h, conflict or EC field: those are separate certificate properties.
* **B.P1** (`pump_infinite_escape`).  With supplied REP data (`εΔ_x ≥ 3m > 0`) and PUMP4's
  infinite alternative (a seed-anchored ray whose nodes are the pump word), some finite
  seed-anchored prefix of the ray has a node outside the zone `Z`: the period-`s` copy of
  `P_j` has `x = x(P_j) + sΔ_x`.  Under the MW17 context (`pump_infinite_false`) this
  contradicts Z3 after the PATH2 replay of that finite prefix.
* **B.P2** (`pump_reachesHeight_escape`).  With supplied REP data, `P` height-last at
  `h = 10m`, and a pump index `s` at height `≥ h`: `s > j`, the earlier-period index
  `s − (j − i) ≥ i + 1` has height `≥ 7m`, the two `x`-coordinates differ by at least `3m`,
  so one of the two nodes lies outside `Z` (the high strip `[Nm, (N+3)m−1]` has width `3m`).
  Under the MW17 context every seed-anchored pump prefix is nowhere-h
  (`pumpPrefix_nowhereHeight`).
* **B.P3** (`pump_firstExcluded_hits`).  If `q[0..r)` is position-simple and `q_r`
  lies on a configuration `σ` or repeats an earlier position, then `q_r` lies on `σ` or on
  `P[0..j]`: a repeat at an index `a > j` rewinds both indices by one period (positions recur
  from index `i`; no typed identity at `i` is used, erratum E1) and contradicts simplicity.
* **B.P4, EC form** (`branch_of_enlargedCandidates_empty`).  With supplied REP data for
  `P ∈ H`, the maximal seed-anchored pump prefix `Q = q[0..r)` stopped at `q_r` (PUMP4's
  first-bad alternative), and `C(Q, q_r, j, g_p) = ∅`: `D = q[j+1..r]` (it includes the
  excluded node `q_r` and may span several periods) is an enclosing branch at `j` with grown
  reference `Q`; `g_p` stays the unique lowest `ℓ`-crossing of `Q` (P4L); EC holds for
  `(Q, q_r, j)`.  Visibility of the cutoff `g_j` in `Q` comes from VIS3′ (consumer form) and
  VIS3e; the stop clause from B.P3.  Nowhere-h of `Q` is the separate M-context fact
  `pumpPrefix_nowhereHeight`.
* **P9.mem** (`forwardCandidate_mem_and_beats`).  Same-call words: the reference `Q` with
  excluded successor `z`; the P5 candidate `A` departing from `(Q, z)` at `ρ > j`; the forward
  word `B` departing from `A` at `β > j`; an accepted prefix `W` of `B` with its proposed
  successor `w` (`W ++ [w]` a prefix of `B`); an h-successful `V` departing from `(W, w)` at
  `α > j` (the first branch node is retained, so `α > j` is a typed-prefix fact), keeping the
  cutoff visible in the complete `V` and without lower `ℓ`-crossing.  Then `V` departs from
  `(Q, z)` at `η = min(α, β, ρ) > j` (the excluded-successor convention applies when
  `η = |Q| − 1`), `V ∈ C(Q, z, j, g)`, and `V` has strictly more typed `ε`-priority than `A`.
  With `A` a P5 maximum of `C(Q, z, j, g)` this is a contradiction, so the P9 branch satisfies
  EC (`forwardCandidate_ec`).  P8 enters only as the member generating `B`; no P8 maximum is
  used.  ENDPT-P9 (the printed-search leaf) is not stated here.

## Exported declarations (plan §7.10 row `MW17/Branch`)

* `Tile.MW17.GeoBeatsAt`, `Tile.MW17.GeoBeatsAt.priorityAt`, `Tile.MW17.GeoBeatsAt.compose`,
  `Tile.MW17.GeoBeatsAt.congr_left`, `Tile.MW17.TurnBeats_ne_back` — geometric first
  departures [EC-GRAM, P9.cmp geometric case].
* `Tile.MW17.DepartsAt` — endpoint-aware departure from `(E, z)` [EC-GRAM].
* `Tile.MW17.CutVisible`, `Tile.MW17.CutVisible.congr`, `Tile.MW17.LowerCrossing`,
  `Tile.MW17.EnlargedCandidate`, `Tile.MW17.EC`,
  `Tile.MW17.ec_iff_enlargedCandidates_empty` — the exact enlarged candidate family
  `C(E, z, k, g)` and the EC clause [EC-GRAM].
* `Tile.MW17.EnclBranch`, `Tile.MW17.EnclBranch.cutoff_bond` — **B0**.
* `Tile.MW17.RepData.positive` — PUMP3 for supplied REP data.
* `Tile.MW17.not_mem_zone_of_x`, `Tile.MW17.RepData.exists_far` — horizontal escape of the
  pump [B.P1].
* `Tile.MW17.RayAnchored_prefixPath` — finite prefixes of an anchored ray are anchored
  [B.P1].
* `Tile.MW17.pump_infinite_escape` — **B.P1**; `Tile.MW17.pump_infinite_false` — its
  M-context contradiction.
* `Tile.MW17.pump_reachesHeight_escape` — **B.P2**; `Tile.MW17.pumpPrefix_nowhereHeight` —
  its M-context consequence.
* `Tile.MW17.anchored_escape_false` — Z3 for a node of a seed-anchored path outside `Z`.
* `Tile.MW17.pump_firstExcluded_hits` — **B.P3**.
* `Tile.MW17.branch_of_enlargedCandidates_empty` — **B.P4 (EC form)**.
* `Tile.MW17.forwardCandidate_mem_and_beats` — **P9.mem**; `Tile.MW17.forwardCandidate_ec` —
  its EC consequence with a P5 maximum.
* `Tile.MW17.bonds_row_ge`, `Tile.MW17.visible_of_rows_ge`,
  `Tile.MW17.not_lowerCrossing_of_rows_ge` — row-bound visibility helpers.
* Non-vacuity (`Tile.MW17.BranchExample`): a nine-tile temperature-one system (seed `tSd` at
  the origin; tiles with exactly two glued faces, and the all-glue `tU`).
  `example_branch` (B.P4 and B0): the path
  `(1,0),(2,0),(3,0),(3,1),(2,1),(2,2),(3,2),(4,2),(5,2),(5,1),(5,0),(6,0),(6,1),(6,2),(6,3)`
  (`h = 3`) with REP data `p = 0`, `i = 1`, `j = 10`, `Δ = (3,0)`; its pump stops at
  `q_13 = (5,1) = P_9` (`example_firstExcluded`, B.P3), and `C(Q, q_13, 10, g_0) = ∅`
  (`example_empty`: the two branch tiles have no glue off the reference directions).
  `example_infinite_escape` (B.P1): the row `(1,0)…(6,0)`, `i = 1`, `j = 4`, whose pump is an
  anchored ray.  `example_reachesHeight` (B.P2): a staircase with `Δ = (3,3)` reaching height
  `10` at `s = 21`.  `example_forward` (P9.mem): `ε = west`, three strict left-turn departures
  (`ρ = 3`, `β = 2`, `α = 3`) composing to `η = 2`.
-/

namespace Tile
namespace MW17

open ATAM ATAM.Paths Geometry Geometry.Planar Simulation

universe u v

/-! ### Geometric departures -/

section Departure

variable {PortState : Type*}

/-- `B` departs from `A` at node index `k` by a strict geometric `ε`-turn: the words agree
before `k` (as typed words), both have a node at `k`, and from the common incoming edge
`A_(k-2) → A_(k-1)` the continuation to `pos B_k` is strictly more `ε`-priority than the one to
`pos A_k`.  A type-only difference is not a departure. -/
def GeoBeatsAt (ε : AxisSign) (k : ℕ) (A B : TypedWord 2 PortState) : Prop :=
  A.take k = B.take k ∧ ∃ a b u x, A[k]? = some a ∧ B[k]? = some b ∧
    incomingEdge A k = some (u, x) ∧ TurnBeats ε u x a.1 b.1

/-- A geometric departure is a typed priority comparison (ORD1) for any fixed rank. -/
theorem GeoBeatsAt.priorityAt {ε : AxisSign} {k : ℕ} {A B : TypedWord 2 PortState}
    (R : TileRank PortState) (h : GeoBeatsAt ε k A B) : PriorityAt ε R k A B := by
  obtain ⟨ht, a, b, u, x, ha, hb, he, hturn⟩ := h
  exact ⟨ht, a, b, ha, hb, Or.inl ⟨u, x, he, hturn⟩⟩

/-- **P9.cmp, geometric case.**  If `B` departs from `T` at `β` and `V` from `B` at `α`, then
`V` departs from `T` at `min α β`. -/
theorem GeoBeatsAt.compose {ε : AxisSign} {T B V : TypedWord 2 PortState} {α β : ℕ}
    (hTB : GeoBeatsAt ε β T B) (hBV : GeoBeatsAt ε α B V) : GeoBeatsAt ε (min α β) T V := by
  obtain ⟨hTBt, t, b, u, x, ht, hb, he, hTB⟩ := hTB
  obtain ⟨hBVt, b', v, u', x', hb', hv, he', hBV⟩ := hBV
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have htake : T.take α = B.take α := take_eq_of_take_eq hTBt hlt.le
    refine ⟨htake.trans hBVt, b', v, u', x', ?_, hv, ?_, hBV⟩
    · rw [getElem?_eq_of_take_eq hTBt hlt]; exact hb'
    · rw [incomingEdge_congr htake]; exact he'
  · rw [min_self]
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    have he2 : incomingEdge T α = some (u', x') := (incomingEdge_congr hTBt).trans he'
    rw [he] at he2
    obtain ⟨rfl, rfl⟩ : u = u' ∧ x = x' := by simpa using he2
    exact ⟨hTBt.trans hBVt, t, v, u, x, ht, hv, he, hTB.trans hBV⟩
  · rw [min_eq_right hgt.le]
    have htake : B.take β = V.take β := take_eq_of_take_eq hBVt hgt.le
    refine ⟨hTBt.trans htake, t, b, u, x, ht, ?_, he, hTB⟩
    rw [← getElem?_eq_of_take_eq hBVt hgt]; exact hb

/-- A departure at `k` only reads the reference through index `k`. -/
theorem GeoBeatsAt.congr_left {ε : AxisSign} {k : ℕ} {A A' B : TypedWord 2 PortState}
    (h : A.take (k + 1) = A'.take (k + 1)) (hAB : GeoBeatsAt ε k A B) :
    GeoBeatsAt ε k A' B := by
  obtain ⟨ht, a, b, u, x, ha, hb, he, hturn⟩ := hAB
  have h1 : A.take k = A'.take k := take_eq_of_take_eq h (Nat.le_succ k)
  refine ⟨h1.symm.trans ht, a, b, u, x, ?_, hb, ?_, hturn⟩
  · rw [← getElem?_eq_of_take_eq h (Nat.lt_succ_self k)]; exact ha
  · rw [← incomingEdge_congr h1]; exact he

/-- A strictly `ε`-later continuation never backtracks onto the predecessor. -/
theorem TurnBeats_ne_back {ε : AxisSign} {u x y z : Position 2} (h : TurnBeats ε u x y z) :
    z ≠ u := by
  obtain ⟨hux, hxy, hxz, h⟩ := h
  exact ((outgoingTurnOrder_iff ε hux hxy hxz).mp h).2.1

/-- **Endpoint-aware departure** (P r04 B1.2, EC-GRAM): `V` agrees with the reference `E` as a
typed word through vertex `b` and then turns strictly `ε`-later than `E[b+1]`, or than the
excluded proposed successor `z` when `b = |E| − 1`. -/
def DepartsAt (ε : AxisSign) (E : TypedWord 2 PortState) (z : Node 2 PortState) (b : ℕ)
    (V : TypedWord 2 PortState) : Prop :=
  GeoBeatsAt ε (b + 1) (E ++ [z]) V

end Departure

/-! ### Row-bound visibility helpers -/

section Rows

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- A path all of whose nodes are at height `≥ y₀` has no horizontal bond below row `y₀`. -/
theorem bonds_row_ge {V : TypedPath 2 law} {y₀ : ℤ} (hrow : ∀ n ∈ V.nodes, y₀ ≤ n.1 1)
    {s : Segment} (hs : s ∈ V.toLatticePath.bonds) : y₀ ≤ s.1 1 := by
  have h1 := (V.toLatticePath.mem_vertices_of_mem_bonds hs).1
  simp only [TypedPath.toLatticePath_vertices, List.mem_map] at h1
  obtain ⟨n, hn, hns⟩ := h1
  rw [← hns]
  exact hrow n hn

/-- In a path whose nodes are all at height `≥ y₀`, every horizontal bond position pair at
row `y₀` is south-visible. -/
theorem visible_of_rows_ge {V : TypedPath 2 law} {y₀ c : ℤ} (hrow : ∀ n ∈ V.nodes, y₀ ≤ n.1 1)
    {a b : Position 2} (hab : HorizontalAt (a, b) c y₀) :
    VisibleFrom (pathObstacles V.toLatticePath) south a b := by
  have ha1 : a 1 = y₀ := hab.1
  have hh : HorizontalAt (a, b) c (a 1) := by rw [ha1]; exact hab
  rw [visible_south_iff (pathObstacles V.toLatticePath)
    (fun s hs => V.toLatticePath.adjacent_of_mem_bonds hs) hh]
  rintro s hs ⟨r, hr, hsr⟩
  have := bonds_row_ge hrow hs
  have hs1 : s.1 1 = r := hsr.1
  omega

end Rows

/-! ### The exact enlarged candidate family (EC-GRAM) -/

section Candidates

variable {Label : Type v} [DecidableEq Label]

/-- The cutoff edge `E[k] E[k+1]` of the reference is south-visible in the complete path `V`
(all bonds of `V`, joining edges included, are obstacles). -/
def CutVisible {PortState : Type*} {law : Model.InteractionLaw PortState}
    (E : TypedWord 2 PortState) (k : ℕ) (V : TypedPath 2 law) : Prop :=
  ∀ a a', E[k]? = some a → E[k + 1]? = some a' →
    VisibleFrom (pathObstacles V.toLatticePath) south a.1 a'.1

theorem CutVisible.congr {PortState : Type*} {law : Model.InteractionLaw PortState}
    {E E' : TypedWord 2 PortState} {k : ℕ} {V : TypedPath 2 law}
    (h : E.take (k + 2) = E'.take (k + 2)) : CutVisible E k V ↔ CutVisible E' k V := by
  unfold CutVisible
  rw [getElem?_eq_of_take_eq h (by omega), getElem?_eq_of_take_eq h (by omega)]

/-- `V` crosses the column `c` of `ℓ` strictly below row `y`. -/
def LowerCrossing {PortState : Type*} {law : Model.InteractionLaw PortState} (c y : ℤ)
    (V : TypedPath 2 law) : Prop :=
  ∃ s ∈ V.toLatticePath.bonds, ∃ r < y, HorizontalAt s c r

/-- No horizontal bond below row `y₀` when all nodes are at height `≥ y₀`. -/
theorem not_lowerCrossing_of_rows_ge {PortState : Type*} {law : Model.InteractionLaw PortState}
    {V : TypedPath 2 law} {y₀ c : ℤ} (hrow : ∀ n ∈ V.nodes, y₀ ≤ n.1 1) :
    ¬LowerCrossing c y₀ V := by
  rintro ⟨s, hs, r, hr, hsr⟩
  have := bonds_row_ge hrow hs
  rw [hsr.1] at this
  omega

/-- **EC-GRAM** (D r07 B1.1, D r08 B1, P r09 B6): `V ∈ C(E, z, k, g)`, where `c` is the
column of `ℓ` and `y` the row of the lowest `ℓ`-edge `g`.  `V` is an actual h-successful
path, departs endpoint-aware from `(E, z)` at a vertex `b ∈ [k+1, |E|−1]`, keeps the cutoff
edge `E[k] E[k+1]` south-visible in the complete `V`, and has no `ℓ`-crossing below `g`. -/
structure EnlargedCandidate (S : System 2 Label) (h : ℤ) (ε : AxisSign) (c y : ℤ)
    (E : TypedWord 2 (GluePort Label)) (z : Node 2 (GluePort Label)) (k : ℕ)
    (V : TypedPath 2 S.glue.interactionLaw) : Prop where
  succ : HSucc S h V
  depart : ∃ b, k + 1 ≤ b ∧ b + 1 ≤ E.length ∧ DepartsAt ε E z b V.nodes
  cut_visible : CutVisible E k V
  no_lower : ¬LowerCrossing c y V

/-- **EC** for the grown reference `E`, excluded successor `z` and cutoff `k`: every
h-successful path departing endpoint-aware at an allowed vertex hides the cutoff edge or
crosses `ℓ` below `g`. -/
def EC (S : System 2 Label) (h : ℤ) (ε : AxisSign) (c y : ℤ) (E : TypedWord 2 (GluePort Label))
    (z : Node 2 (GluePort Label)) (k : ℕ) : Prop :=
  ∀ V : TypedPath 2 S.glue.interactionLaw, HSucc S h V → ∀ b, k + 1 ≤ b → b + 1 ≤ E.length →
    DepartsAt ε E z b V.nodes → ¬CutVisible E k V ∨ LowerCrossing c y V

/-- EC is exactly the emptiness of the enlarged candidate family (negating precisely its two
geometric conditions). -/
theorem ec_iff_enlargedCandidates_empty {S : System 2 Label} {h : ℤ} {ε : AxisSign} {c y : ℤ}
    {E : TypedWord 2 (GluePort Label)} {z : Node 2 (GluePort Label)} {k : ℕ} :
    EC S h ε c y E z k ↔ ∀ V, ¬EnlargedCandidate S h ε c y E z k V := by
  constructor
  · rintro hEC V ⟨hs, ⟨b, hb1, hb2, hd⟩, hcut, hlow⟩
    rcases hEC V hs b hb1 hb2 hd with h | h
    · exact h hcut
    · exact hlow h
  · intro hE V hs b hb1 hb2 hd
    by_contra hcon
    rw [not_or, not_not] at hcon
    exact hE V ⟨hs, ⟨b, hb1, hb2, hd⟩, hcon.1, hcon.2⟩

end Candidates

/-! ### B0: the enclosing branch record -/

section Branch

variable {Label : Type v} [DecidableEq Label]

/-- **B0** (MW17 Definition 5.9; P r07 C2.7).  An enclosing branch of `P ∈ H` at cutoff `k`
with lowest `ℓ`-edge index `p` (column `c`): a typed simple positive branch `D`, `|D| ≥ 2`,
whose grown reference `E = P[0..k] D⁻` (`D⁻` omits the final proposed node) is seed-anchored;
`D₀` sits at `pos P_(k+1)`; the cutoff bond `P_k P_(k+1)` (same positions) is south-visible in
`E`; and the final proposed node of `D` lies on the seed or on `P[0..k]`, or its incoming edge
(from the last node of `E`) crosses `ℓ` strictly below `g_p`.  Nowhere-h, preservation of the
original `ℓ`-edge, conflict with `P`, EC and leaf provenance are separate properties. -/
structure EnclBranch (S : System 2 Label) (h c : ℤ) (P D E : TypedPath 2 S.glue.interactionLaw)
    (p k : ℕ) : Prop where
  succ : HSucc S h P
  low_horizontal : HorizontalAt (P.toLatticePath.vertexAt p, P.toLatticePath.vertexAt (p + 1)) c
    ((P.toLatticePath.vertexAt p) 1)
  low_visible : VisibleAt P.toLatticePath p
  p_lt_k : p + 1 ≤ k
  k_lt : k + 1 < P.nodes.length
  two_le : 2 ≤ D.nodes.length
  ref_nodes : E.nodes = P.nodes.take (k + 1) ++ D.nodes.dropLast
  ref_anchored : ∃ parent, SeedAnchored S parent E
  head_pos : D.head.1 = P.toLatticePath.vertexAt (k + 1)
  cut_visible : VisibleFrom (pathObstacles E.toLatticePath) south (P.toLatticePath.vertexAt k)
    (P.toLatticePath.vertexAt (k + 1))
  stop : D.last.1 ∈ S.seed.support ∨ D.last.1 ∈ TypedWord.positions (P.nodes.take (k + 1)) ∨
    ∃ r, r < (P.toLatticePath.vertexAt p) 1 ∧ HorizontalAt (E.last.1, D.last.1) c r

/-- The cutoff bond of an enclosing branch: the original tile `P_k` bonds positively to the
first branch node `D₀`, which sits at the original position `P_(k+1)` (so the bond uses the
original output face and label of `P_k`). -/
theorem EnclBranch.cutoff_bond {S : System 2 Label} {h c : ℤ}
    {P D E : TypedPath 2 S.glue.interactionLaw} {p k : ℕ} (hB : EnclBranch S h c P D E p k) :
    PositiveRouteStep S.glue.interactionLaw (P.nodes[k]'(by have := hB.k_lt; omega)) D.head ∧
      D.head.1 = P.toLatticePath.vertexAt (k + 1) := by
  refine ⟨?_, hB.head_pos⟩
  have hk := hB.k_lt
  have hD := hB.two_le
  have hc := E.chain
  rw [hB.ref_nodes, List.isChain_append] at hc
  obtain ⟨-, -, hseam⟩ := hc
  apply hseam
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_take, List.getElem?_take]
    rw [show min (k + 1) P.nodes.length - 1 = k by omega]
    simp [List.getElem?_eq_getElem (show k < P.nodes.length by omega)]
  · rw [List.head?_dropLast, if_pos (by omega)]
    simp only [TypedPath.head, Option.mem_def]
    exact List.head?_eq_head _

end Branch

/-! ### Pump positivity and horizontal escape -/

section Pump

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- **PUMP3 for supplied REP data**: every consecutive pair of the pump word is an oriented
positive step (the selected bonds at `i`, `j` are equally oriented with equal output glue). -/
theorem RepData.positive {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ} (Rp : RepData P ε c m)
    (n : ℕ) : PositiveRouteStep law (Rp.q n) (Rp.q (n + 1)) := by
  have hi1 : Rp.i + 1 < P.nodes.length := by have := Rp.i_lt_j; have := Rp.hj; omega
  have hi : Rp.i < P.nodes.length := by omega
  have hei : Position.translate (⟨0, ε.opposite⟩ : Direction 2).step (P.nodes[Rp.i + 1]).1 =
      (P.nodes[Rp.i]).1 := by
    have hs := Rp.sign_i
    rw [SignedAt, P.toLatticePath_vertexAt hi1, P.toLatticePath_vertexAt hi] at hs
    obtain ⟨h0, h1⟩ := hs
    apply position2_ext
    · simp only [Position.translate_apply, Direction.step, Pi.single_eq_same,
        AxisSign.coefficient_opposite]
      linarith
    · simp only [Position.translate_apply, Direction.step]
      rw [Pi.single_eq_of_ne (by decide)]
      linarith
  have hlab : (P.nodes[Rp.j]'Rp.hj).2 (⟨0, ε.opposite⟩ : Direction 2).opposite =
      (P.nodes[Rp.i]).2 (⟨0, ε.opposite⟩ : Direction 2).opposite := by
    simpa [Direction.opposite] using Rp.label
  exact (P.pumpWord_positive Rp.i Rp.j Rp.i_lt_j Rp.hj Set.univ (fun _ _ => Set.mem_univ _) _
    hei hlab).2 n

/-- A position whose `x`-coordinate lies outside `[−m, (N+3)m − 1]` is outside the zone. -/
theorem not_mem_zone_of_x {N : ℕ} {m : ℤ} (hm : 0 < m) {v : Position 2}
    (hv : v 0 < -m ∨ ((N : ℤ) + 3) * m - 1 < v 0) : v ∉ zone N m := by
  intro hz
  simp only [zone, Set.mem_ofPred_eq] at hz
  have hN : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
  rcases hz with ⟨a, b, -, -⟩ | ⟨a, b, -, -⟩ | ⟨a, b, -⟩ <;> rcases hv with hv | hv <;> nlinarith

/-- **Horizontal escape of the pump** (B.P1 core).  With supplied REP data and `m > 0` some
pump node lies outside the zone: the period-`s` copy of `P_j` is at `x(P_j) + sΔ_x`, and
`|Δ_x| ≥ 3m > 0`. -/
theorem RepData.exists_far {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ} (Rp : RepData P ε c m)
    (hm : 0 < m) (N : ℕ) : ∃ n, (Rp.q n).1 ∉ zone N m := by
  set xj := (P.toLatticePath.vertexAt Rp.j) 0 with hxj
  set Δ0 := (P.toLatticePath.vertexAt Rp.j) 0 - (P.toLatticePath.vertexAt Rp.i) 0 with hΔ0
  set T : ℕ := (|xj| + ((N : ℤ) + 3) * m + m + 1).toNat with hT
  have hTge : |xj| + ((N : ℤ) + 3) * m + m + 1 ≤ (T : ℤ) := by
    rw [hT]; exact Int.self_le_toNat _
  have hTnn : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hij := Rp.i_lt_j
  refine ⟨Rp.i + 1 + ((Rp.j - Rp.i) * T + (Rp.j - Rp.i - 1)), ?_⟩
  have hq := P.pumpWord_eq Rp.i Rp.j Rp.i_lt_j Rp.hj T (Rp.j - Rp.i - 1) (by omega)
  have hidx : Rp.i + 1 + (Rp.j - Rp.i - 1) = Rp.j := by omega
  have hx : (Rp.q (Rp.i + 1 + ((Rp.j - Rp.i) * T + (Rp.j - Rp.i - 1)))).1 0 = T * Δ0 + xj := by
    change (P.pumpWord Rp.i Rp.j Rp.i_lt_j Rp.hj _).1 0 = _
    rw [hq, getElem_of_idx_eq _ hidx]
    simp only [Node.translate_fst, Position.translate_apply, Pi.smul_apply,
      TypedPath.pumpVector, Pi.sub_apply]
    simp only [nsmul_eq_mul]
    rw [hxj, hΔ0, P.toLatticePath_vertexAt Rp.hj,
      P.toLatticePath_vertexAt (show Rp.i < P.nodes.length by have := Rp.hj; omega)]
  have hN : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
  have habs := abs_nonneg xj
  have hxa := le_abs_self xj
  have hxb := neg_abs_le xj
  apply not_mem_zone_of_x hm
  rw [hx]
  have hd := Rp.disp
  cases ε
  · simp only [AxisSign.coefficient] at hd
    left
    have : 3 * m ≤ -Δ0 := by rw [hΔ0]; linarith
    nlinarith
  · simp only [AxisSign.coefficient] at hd
    right
    have : 3 * m ≤ Δ0 := by rw [hΔ0]; linarith
    nlinarith

end Pump

/-! ### B.P1: the infinite pump escapes -/

section Escape

variable {Label : Type v} [DecidableEq Label]

/-- Every finite prefix of a seed-anchored ray is seed-anchored through the same parent. -/
theorem RayAnchored_prefixPath {S : System 2 Label} {parent : Node 2 (GluePort Label)}
    {ray : TypedRay 2 S.glue.interactionLaw} (h : RayAnchored S S.seedState parent ray)
    (n : ℕ) : SeedAnchored S parent (ray.prefixPath n) where
  parent_occupied := h.parent_occupied
  parent_step := by
    have : (ray.prefixPath n).head = ray.node 0 := by
      rw [TypedPath.head_eq_getElem]
      simp
    rw [this]
    exact h.parent_step
  inventory := by
    intro x hx
    simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact h.inventory k
  vacant := by
    intro x hx
    simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact h.vacant k

/-- **B.P1** (P r07 C2.7; MW17 Lemma 5.10, P1).  With supplied REP data (`m > 0`) and PUMP4's
infinite alternative — a ray anchored at the seed through `parent` whose nodes are the pump
word — some finite seed-anchored prefix of the ray has a node outside the zone `Z`. -/
theorem pump_infinite_escape {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {ε : AxisSign} {c m : ℤ} (Rp : RepData P ε c m) (hm : 0 < m) (N : ℕ)
    {parent : Node 2 (GluePort Label)} {ray : TypedRay 2 S.glue.interactionLaw}
    (hray : ray.node = Rp.q) (hanch : RayAnchored S S.seedState parent ray) :
    ∃ n, SeedAnchored S parent (ray.prefixPath n) ∧
      ∃ x ∈ (ray.prefixPath n).nodes, x.1 ∉ zone N m := by
  obtain ⟨n, hn⟩ := Rp.exists_far hm N
  refine ⟨n, RayAnchored_prefixPath hanch n, ray.node n, ?_, by rw [hray]; exact hn⟩
  simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  exact ⟨n, by omega, rfl⟩

end Escape

/-! ### B.P2: a pump reaching height `h` escapes -/

section Height

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- **B.P2** (P r07 C2.7; D r08 C2 arithmetic check).  With supplied REP data, `m > 0`, `P`
height-last at `h = 10m`, and a pump index `s` at height `≥ h`: `s > j`, the earlier-period
index `s − (j − i)` is `≥ i + 1` with height `≥ 7m`, the two `x`-coordinates differ by at
least `3m`, and one of the two nodes lies outside the zone. -/
theorem pump_reachesHeight_escape {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ}
    (Rp : RepData P ε c m) (hm : 0 < m) (N : ℕ) (hP : P.HeightLast 1 (height m)) {s : ℕ}
    (hs : height m ≤ (Rp.q s).1 1) :
    Rp.j < s ∧ Rp.i + 1 ≤ s - (Rp.j - Rp.i) ∧ 7 * m ≤ (Rp.q (s - (Rp.j - Rp.i))).1 1 ∧
      3 * m ≤ |(Rp.q s).1 0 - (Rp.q (s - (Rp.j - Rp.i))).1 0| ∧
      ((Rp.q s).1 ∉ zone N m ∨ (Rp.q (s - (Rp.j - Rp.i))).1 ∉ zone N m) := by
  have hij := Rp.i_lt_j
  have hjs : Rp.j < s := by
    by_contra hcon
    have hsj : s ≤ Rp.j := by omega
    have hqs : Rp.q s = P.nodes[s]'(by have := Rp.hj; omega) := P.pumpWord_prefix _ _ _ _ hsj
    have hmem : P.nodes[s]'(by have := Rp.hj; omega) ∈ P.nodes.dropLast := by
      have hlen : s < P.nodes.dropLast.length := by
        rw [List.length_dropLast]; have := Rp.j_succ_lt; omega
      rw [← List.getElem_dropLast (h := hlen)]
      exact List.getElem_mem hlen
    have := hP.2 _ hmem
    rw [← hqs] at this
    omega
  have hper := pumpPos_period P Rp.i_lt_j Rp.hj (s - (Rp.j - Rp.i)) (by omega)
  rw [show s - (Rp.j - Rp.i) + (Rp.j - Rp.i) = s by omega] at hper
  have h0 := congrFun hper 0
  have h1 := congrFun hper 1
  simp only [Position.translate_apply, Pi.sub_apply] at h0 h1
  have hdy := Rp.dy
  have hdx := Rp.disp
  rw [abs_le] at hdy
  have hy : 7 * m ≤ (Rp.q (s - (Rp.j - Rp.i))).1 1 := by
    simp only [height] at hs; linarith
  have hxd : 3 * m ≤ |(Rp.q s).1 0 - (Rp.q (s - (Rp.j - Rp.i))).1 0| := by
    rw [h0, add_sub_cancel_right]
    cases ε
    · simp only [AxisSign.coefficient] at hdx
      rw [abs_of_neg (by linarith)]; linarith
    · simp only [AxisSign.coefficient] at hdx
      rw [abs_of_pos (by linarith)]; linarith
  refine ⟨hjs, by omega, hy, hxd, ?_⟩
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hz1, hz2⟩ := hcon
  have hs2 : 2 * m ≤ (Rp.q s).1 1 := by simp only [height] at hs; linarith
  have hy2 : 2 * m ≤ (Rp.q (s - (Rp.j - Rp.i))).1 1 := by linarith
  obtain ⟨a1, a2⟩ := zone_high hz1 hs2
  obtain ⟨b1, b2⟩ := zone_high hz2 hy2
  rcases le_or_gt 0 ((Rp.q s).1 0 - (Rp.q (s - (Rp.j - Rp.i))).1 0) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hxd; nlinarith
  · rw [abs_of_neg hneg] at hxd; nlinarith

end Height

/-! ### B.P3: the first excluded position -/

section FirstExcluded

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- **B.P3** (P r07 C2.7; P r06 D4.2 spot-check).  Let `q` be the pump word of `P` at
`i < j`, and let the prefix `q[0..r)` be position-simple.  If `q_r` lies on a
configuration `σ` or repeats an earlier position of `q`, then it lies on `σ` or at a position
of the original prefix `P[0..j]` (no lower bound on `r` is needed).  A repeat at an index
`a > j` rewinds both indices by one
period (positions recur from index `i`) and contradicts simplicity. -/
theorem pump_firstExcluded_hits (P : TypedPath d law) {i j : ℕ} (hij : i < j)
    (hj : j < P.nodes.length) {α : Type*} (σ : Configuration (Position d) α) {r : ℕ}
    (hbad : (P.pumpWord i j hij hj r).1 ∈ σ.support ∨
      ∃ s < r, (P.pumpWord i j hij hj s).1 = (P.pumpWord i j hij hj r).1)
    (hsimple : ∀ u < r, ∀ w < r,
      (P.pumpWord i j hij hj u).1 = (P.pumpWord i j hij hj w).1 → u = w) :
    (P.pumpWord i j hij hj r).1 ∈ σ.support ∨
      (P.pumpWord i j hij hj r).1 ∈ TypedWord.positions (P.nodes.take (j + 1)) := by
  rcases hbad with hσ | ⟨s, hs, hpos⟩
  · exact Or.inl hσ
  · right
    rcases Nat.lt_or_ge j s with hjs | hsj
    · exfalso
      have hper := (P.pumpWord_period i j hij hj).1
      have h1 := hper (s - (j - i)) (by omega)
      have h2 := hper (r - (j - i)) (by omega)
      rw [show s - (j - i) + (j - i) = s by omega] at h1
      rw [show r - (j - i) + (j - i) = r by omega] at h2
      rw [h1, h2] at hpos
      unfold Position.translate at hpos
      have := hsimple _ (by omega) _ (by omega) (add_left_cancel hpos)
      omega
    · rw [← hpos, P.pumpWord_prefix i j hij hj hsj]
      refine TypedWord.mem_positions.mpr ⟨_, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨s, by simp; omega, by simp⟩

end FirstExcluded

/-! ### The MW17 context: Z3 contradictions -/

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

/-- Z3 for anchored paths: at temperature one, under `EquivalentProductions` with the
flipped-L target, a seed-anchored path has no node outside the zone (PATH2 replays it into a
produced state). -/
theorem anchored_escape_false (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {parent : Node 2 (GluePort SimulatorLabel)} {Q : TypedPath 2 S.glue.interactionLaw}
    (hQ : SeedAnchored S parent Q) {x : Node 2 (GluePort SimulatorLabel)} (hx : x ∈ Q.nodes)
    (hout : x.1 ∉ zone N (Blocks.scaleInt scale)) : False := by
  obtain ⟨β, -, hfin, hplaced, -⟩ := anchored_placementRun S htemp hQ
  exact outside_zone_false heq (hfin.toProduces S) (hplaced x hx) hout

/-- **B.P1 in the MW17 context**: PUMP4's infinite alternative is impossible for supplied REP
data at the simulation scale. -/
theorem pump_infinite_false (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {P : TypedPath 2 S.glue.interactionLaw} {ε : AxisSign} {c : ℤ}
    (Rp : RepData P ε c (Blocks.scaleInt scale))
    {parent : Node 2 (GluePort SimulatorLabel)} {ray : TypedRay 2 S.glue.interactionLaw}
    (hray : ray.node = Rp.q) (hanch : RayAnchored S S.seedState parent ray) : False := by
  obtain ⟨n, hQ, x, hx, hout⟩ :=
    pump_infinite_escape Rp (Blocks.scaleInt_pos scale) N hray hanch
  exact anchored_escape_false htemp heq hQ hx hout

/-- **B.P2 in the MW17 context**: every seed-anchored pump prefix `Q = q[0..r)` of supplied
REP data, for `P` height-last at `h = 10m`, is nowhere-h. -/
theorem pumpPrefix_nowhereHeight (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {P : TypedPath 2 S.glue.interactionLaw} {ε : AxisSign} {c : ℤ}
    (Rp : RepData P ε c (Blocks.scaleInt scale))
    (hP : P.HeightLast 1 (height (Blocks.scaleInt scale)))
    {parent : Node 2 (GluePort SimulatorLabel)} {r : ℕ} {Q : TypedPath 2 S.glue.interactionLaw}
    (hQ : Q.nodes = (List.range r).map Rp.q) (hQa : SeedAnchored S parent Q) :
    ∀ n ∈ Q.nodes, n.1 1 < height (Blocks.scaleInt scale) := by
  intro n hn
  by_contra hcon
  rw [not_lt] at hcon
  rw [hQ, List.mem_map] at hn
  obtain ⟨s, hs, rfl⟩ := hn
  rw [List.mem_range] at hs
  have hmem : ∀ t ≤ s, Rp.q t ∈ Q.nodes := fun t ht => by
    rw [hQ]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨-, -, -, -, hout⟩ :=
    pump_reachesHeight_escape Rp (Blocks.scaleInt_pos scale) N hP hcon
  rcases hout with hout | hout
  · exact anchored_escape_false htemp heq hQa (hmem s le_rfl) hout
  · exact anchored_escape_false htemp heq hQa (hmem _ (Nat.sub_le _ _)) hout

end Instance

/-! ### B.P4: the empty enlarged candidate leaf -/

section EmptyLeaf

variable {Label : Type v} [DecidableEq Label]

/-- **B.P4, EC form** (P r04 B1.4 P4+, F r04 §B1.1, D r08 C2; P r07 C2.7).  Let `P ∈ H`
carry supplied REP data (`m > 0`), let `Q = q[0..r)`, `r > j`, be the seed-anchored pump
prefix stopped at `q_r` (`q_r` on the seed or at an earlier position — PUMP4's first-bad
alternative), and let the enlarged candidate family `C(Q, q_r, j, g_p)` be empty.  Then
`D = q[j+1..r]` (including the excluded node `q_r`, possibly several periods) is an
enclosing branch of `P` at `j` with grown reference `Q`, the original `g_p` is the unique
lowest `ℓ`-crossing of `Q` with unchanged typed endpoints (P4L), and EC holds for
`(Q, q_r, j)`. -/
theorem branch_of_enlargedCandidates_empty {S : System 2 Label} {h c m : ℤ} {ε : AxisSign}
    {P : TypedPath 2 S.glue.interactionLaw} (hP : HSucc S h P) (Rp : RepData P ε c m)
    (hm : 0 < m) {r : ℕ} (hjr : Rp.j < r)
    (hbad : (Rp.q r).1 ∈ S.seed.support ∨ ∃ s < r, (Rp.q s).1 = (Rp.q r).1)
    {parent : Node 2 (GluePort Label)} {Q : TypedPath 2 S.glue.interactionLaw}
    (hQ : Q.nodes = (List.range r).map Rp.q) (hQa : SeedAnchored S parent Q)
    (hempty : ∀ V, ¬EnlargedCandidate S h ε c ((P.toLatticePath.vertexAt Rp.p) 1) Q.nodes
      (Rp.q r) Rp.j V) :
    ∃ D : TypedPath 2 S.glue.interactionLaw,
      D.nodes = (List.range (r - Rp.j)).map (fun t => Rp.q (Rp.j + 1 + t)) ∧
      EnclBranch S h c P D Q Rp.p Rp.j ∧
      (P.toLatticePath.vertexAt Rp.p, P.toLatticePath.vertexAt (Rp.p + 1)) ∈
        Q.toLatticePath.bonds ∧
      (∀ s : Segment, (s ∈ Q.toLatticePath.bonds ∧ HorizontalAt s c (s.1 1) ∧
          VisibleFrom (pathObstacles Q.toLatticePath) south s.1 s.2) ↔
        s = (P.toLatticePath.vertexAt Rp.p, P.toLatticePath.vertexAt (Rp.p + 1))) ∧
      EC S h ε c ((P.toLatticePath.vertexAt Rp.p) 1) Q.nodes (Rp.q r) Rp.j := by
  have hij := Rp.i_lt_j
  have hpi := Rp.p_lt_i
  -- `P` avoids the seed
  have hvacP : ∀ n ∈ P.nodes, n.1 ∉ S.seed.support := by
    obtain ⟨⟨parent', hPa⟩, -⟩ := hP
    intro n hn
    have h2 : S.seed n.1 = none := hPa.vacant n hn
    intro hmem
    rw [Configuration.mem_support] at hmem
    exact hmem h2
  -- VIS3′ consumer and VIS3e
  have hvis := (pump_keeps_visible_of_rep Rp hm hjr hQ).2
  obtain ⟨hj1r, -, hqj1, -, -, hcut⟩ := pump_join_visible Rp S.seed hvacP hjr hbad hQ hvis
  -- simplicity of `Q`
  have hsimp : ∀ u < r, ∀ w < r, (Rp.q u).1 = (Rp.q w).1 → u = w := fun u hu w hw h =>
    pumpPrefix_simple hQ u (by omega) w (by omega) h
  -- B.P3
  have hhit := pump_firstExcluded_hits P Rp.i_lt_j Rp.hj S.seed hbad hsimp
  have hQvac : ∀ u < r, (Rp.q u).1 ∉ S.seed.support := by
    intro u hu
    have h2 : S.seed (Rp.q u).1 = none :=
      hQa.vacant (Rp.q u) (by rw [hQ]; exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
    intro hmem
    rw [Configuration.mem_support] at hmem
    exact hmem h2
  -- positions of `q[j+1..r]` are distinct
  have hinj : ∀ a ≤ r, ∀ b ≤ r, Rp.j < a → Rp.j < b → (Rp.q a).1 = (Rp.q b).1 → a = b := by
    have key : ∀ a < r, Rp.j < a → (Rp.q a).1 ≠ (Rp.q r).1 := by
      intro a ha hja heq
      rcases hhit with hσ | hpos
      · exact hQvac a ha (heq ▸ hσ)
      · obtain ⟨n, hn, hnr⟩ := TypedWord.mem_positions.mp hpos
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hn
        simp only [List.length_take] at ht
        rw [List.getElem_take] at hnr
        have hqt : Rp.q t = P.nodes[t]'(by omega) := P.pumpWord_prefix _ _ _ _ (by omega)
        rw [← hqt, ← heq] at hnr
        have := hsimp t (by omega) a ha hnr
        omega
    intro a ha b hb hja hjb hab
    rcases Nat.lt_or_ge a r with har | har <;> rcases Nat.lt_or_ge b r with hbr | hbr
    · exact hsimp a har b hbr hab
    · exact absurd (hab.trans (by rw [show b = r by omega])) (key a har hja)
    · exact absurd (hab.symm.trans (by rw [show a = r by omega])) (key b hbr hjb)
    · omega
  -- the branch `D = q[j+1..r]`
  let D : TypedPath 2 S.glue.interactionLaw :=
    { nodes := (List.range (r - Rp.j)).map (fun t => Rp.q (Rp.j + 1 + t))
      ne_nil := by simp; omega
      simple := by
        refine ⟨?_, ?_⟩
        · have : TypedWord.positions ((List.range (r - Rp.j)).map (fun t => Rp.q (Rp.j + 1 + t))) =
              (List.range (r - Rp.j)).map (fun t => (Rp.q (Rp.j + 1 + t)).1) := by
            simp [TypedWord.positions, Function.comp_def]
          rw [this]
          refine List.Nodup.map_on ?_ List.nodup_range
          intro a ha b hb hab
          rw [List.mem_range] at ha hb
          have := hinj _ (by omega) _ (by omega) (by omega) (by omega) hab
          omega
        · rw [List.isChain_iff_getElem]
          intro k hk
          simp only [List.getElem_map, List.getElem_range]
          rw [show Rp.j + 1 + (k + 1) = Rp.j + 1 + k + 1 by omega]
          exact Rp.positive _ }
  have hDn : D.nodes = (List.range (r - Rp.j)).map (fun t => Rp.q (Rp.j + 1 + t)) := rfl
  have hDlen : D.nodes.length = r - Rp.j := by simp [hDn]
  refine ⟨D, rfl, ?_, ?_⟩
  · refine
      { succ := hP
        low_horizontal := by have := Rp.sign_p.horizontalAt; rwa [Rp.col_p] at this
        low_visible := Rp.vis_p
        p_lt_k := by omega
        k_lt := Rp.j_succ_lt
        two_le := by omega
        ref_nodes := ?_
        ref_anchored := ⟨parent, hQa⟩
        head_pos := ?_
        cut_visible := hcut
        stop := ?_ }
    · -- `Q = P[0..j] ++ q[j+1..r-1]`
      have hD : D.nodes.dropLast =
          (List.range (r - (Rp.j + 1))).map (fun t => Rp.q (Rp.j + 1 + t)) := by
        rw [hDn, show r - Rp.j = (r - (Rp.j + 1)) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.dropLast_concat]
      have hPt : P.nodes.take (Rp.j + 1) = (List.range (Rp.j + 1)).map Rp.q := by
        apply List.ext_getElem (by simp; have := Rp.hj; omega)
        intro t h1 h2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        simp only [List.length_map, List.length_range] at h2
        exact (P.pumpWord_prefix _ _ _ _ (by omega)).symm
      have hr : List.range r = List.range ((Rp.j + 1) + (r - (Rp.j + 1))) := by
        congr 1; omega
      rw [hQ, hr, List.range_add, List.map_append, List.map_map, hD, hPt]
      rfl
    · rw [TypedPath.head_eq_getElem]
      simp only [hDn, List.getElem_map, List.getElem_range, Nat.add_zero]
      exact hqj1
    · have hlast : D.last = Rp.q r := by
        rw [TypedPath.last, List.getLast_eq_getElem]
        simp only [hDn, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        congr 1
        omega
      rw [hlast]
      rcases hhit with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  · obtain ⟨-, -, hmem, huniq⟩ := pump_lowestCrossing_preserved Rp hm hjr hQ
    exact ⟨hmem, huniq, ec_iff_enlargedCandidates_empty.mpr hempty⟩

end EmptyLeaf

/-! ### P9.mem: the forward candidate is a member and beats the P5 maximum -/

section Forward

variable {Label : Type v} [DecidableEq Label]

/-- **P9.mem** (P r04 B1.6, P r03 E3; checks F r04 §D.2, D r04 D.2; interface D r08 C2,
D r09 C2).  Same-call words: reference `Q` with excluded successor `z`; the candidate `A`
departing from `(Q, z)` at `ρ > j`; the forward word `B` departing from `A` at `β > j`; an
accepted prefix `W` of `B` with proposed successor `w` (`W ++ [w]` a prefix of `B`); an
h-successful `V` departing from `(W, w)` at `α > j`, keeping the cutoff `W[j] W[j+1]` visible
in the complete `V` and with no `ℓ`-crossing below row `y`.  Then `V` departs from `(Q, z)` at
`η = min(α, β, ρ)` (endpoint convention when `η = |Q| − 1`), `V ∈ C(Q, z, j, g)`, and `V` has
strictly more typed `ε`-priority than `A` (for any fixed rank). -/
theorem forwardCandidate_mem_and_beats {S : System 2 Label} {h c y : ℤ} {ε : AxisSign}
    (Rk : TileRank (GluePort Label)) {Q B W : TypedWord 2 (GluePort Label)}
    {z w : Node 2 (GluePort Label)} {A V : TypedPath 2 S.glue.interactionLaw} {j ρ β α : ℕ}
    (hρ : j < ρ) (hρQ : ρ + 1 ≤ Q.length) (hA : DepartsAt ε Q z ρ A.nodes)
    (hβ : j < β) (hB : GeoBeatsAt ε (β + 1) A.nodes B)
    (hWB : W ++ [w] <+: B)
    (hα : j < α) (hαW : α + 1 ≤ W.length) (hV : DepartsAt ε W w α V.nodes)
    (hsucc : HSucc S h V) (hcut : CutVisible W j V) (hlow : ¬LowerCrossing c y V) :
    DepartsAt ε Q z (min α (min β ρ)) V.nodes ∧ EnlargedCandidate S h ε c y Q z j V ∧
      TypedPriority ε Rk A.nodes V.nodes := by
  obtain ⟨t, rfl⟩ := hWB
  -- `V` departs from `B` at `α`
  have hVB : GeoBeatsAt ε (α + 1) (W ++ [w] ++ t) V.nodes := by
    refine GeoBeatsAt.congr_left ?_ hV
    exact (List.take_append_of_le_length (l₁ := W ++ [w]) (l₂ := t) (by simp; omega)).symm
  have hAV := hB.compose hVB
  have hQV := hA.compose hAV
  have hmin : min (min (α + 1) (β + 1)) (ρ + 1) = min α (min β ρ) + 1 := by omega
  rw [hmin] at hQV
  have hdep : DepartsAt ε Q z (min α (min β ρ)) V.nodes := hQV
  refine ⟨hdep, ⟨hsucc, ⟨_, by omega, by omega, hdep⟩, ?_, hlow⟩, ?_⟩
  · -- the cutoff edges of `Q` and `W` coincide
    refine (CutVisible.congr ?_).mpr hcut
    have h1 : Q.take (j + 2) = (Q ++ [z]).take (j + 2) :=
      (List.take_append_of_le_length (l₁ := Q) (l₂ := [z]) (by omega)).symm
    have h2 : (Q ++ [z]).take (j + 2) = V.nodes.take (j + 2) :=
      take_eq_of_take_eq hQV.1 (by omega)
    have h3 : (W ++ [w]).take (j + 2) = V.nodes.take (j + 2) :=
      take_eq_of_take_eq hV.1 (by omega)
    have h4 : W.take (j + 2) = (W ++ [w]).take (j + 2) :=
      (List.take_append_of_le_length (l₁ := W) (l₂ := [w]) (by omega)).symm
    rw [h1, h2, ← h3, ← h4]
  · rw [min_comm] at hAV
    exact ⟨_, hAV.priorityAt Rk⟩

/-- **P9 EC** (P r04 B1.6).  If `A` is a P5 maximum of `C(Q, z, j, g)` (no member has
strictly more typed `ε`-priority) and the forward word `B` departs from `A` at `β > j`, then
for every accepted prefix `W` of `B` with proposed successor `w` the family `C(W, w, j, g)` is
empty, i.e. EC holds for `(W, w, j)`. -/
theorem forwardCandidate_ec {S : System 2 Label} {h c y : ℤ} {ε : AxisSign}
    (Rk : TileRank (GluePort Label)) {Q B W : TypedWord 2 (GluePort Label)}
    {z w : Node 2 (GluePort Label)} {A : TypedPath 2 S.glue.interactionLaw} {j β : ℕ}
    (hA : EnlargedCandidate S h ε c y Q z j A)
    (hmax : ∀ V', EnlargedCandidate S h ε c y Q z j V' → ¬TypedPriority ε Rk A.nodes V'.nodes)
    (hβ : j < β) (hB : GeoBeatsAt ε (β + 1) A.nodes B) (hWB : W ++ [w] <+: B) :
    EC S h ε c y W w j := by
  rw [ec_iff_enlargedCandidates_empty]
  intro V hV
  obtain ⟨ρ, hρ1, hρ2, hρ⟩ := hA.depart
  obtain ⟨α, hα1, hα2, hα⟩ := hV.depart
  obtain ⟨-, hmem, hbeat⟩ := forwardCandidate_mem_and_beats Rk (by omega) hρ2 hρ hβ hB hWB
    (by omega) hα2 hα hV.succ hV.cut_visible hV.no_lower
  exact hmax V hmem hbeat

end Forward

/-! ### Non-vacuity -/

namespace BranchExample

open Witness.FlippedL (mkTile)
open ATAM.Paths.PriorityExample (adj_pos2 heading_pos2)

/-- The one glue label. -/
abbrev g : GluePort Unit := some ()

/-- Strength one. -/
def physics : GluePhysics Unit := ⟨fun _ => 1⟩

/-- Seed type: east glue only. -/
def tSd : TileType 2 (GluePort Unit) := mkTile none g none none
/-- West and east glue. -/
def tH : TileType 2 (GluePort Unit) := mkTile none g none g
/-- West and north glue. -/
def tA : TileType 2 (GluePort Unit) := mkTile g none none g
/-- South and west glue. -/
def tB : TileType 2 (GluePort Unit) := mkTile none none g g
/-- East and north glue. -/
def tC : TileType 2 (GluePort Unit) := mkTile g g none none
/-- South and east glue. -/
def tD : TileType 2 (GluePort Unit) := mkTile none g g none
/-- North and south glue. -/
def tV : TileType 2 (GluePort Unit) := mkTile g none g none
/-- South glue only. -/
def tT : TileType 2 (GluePort Unit) := mkTile none none g none
/-- Glue on all four faces. -/
def tU : TileType 2 (GluePort Unit) := mkTile g g g g

/-- The inventory. -/
def tiles : Finset (TileType 2 (GluePort Unit)) := {tSd, tH, tA, tB, tC, tD, tV, tT, tU}

/-- The seed: `tSd` at the origin. -/
def seed : RawAssembly 2 (GluePort Unit) :=
  fun p => if p = Position.origin then some tSd else none

theorem seed_origin : seed Position.origin = some tSd := by simp [seed]

theorem seed_of_ne {p : Position 2} (h : p ≠ Position.origin) : seed p = none := by
  simp [seed, h]

theorem seed_support : seed.support = {Position.origin} := by
  ext p
  simp only [Configuration.support, Set.mem_ofPred_eq, Set.mem_singleton_iff, seed]
  split_ifs with h <;> simp [h]

/-- The nine-tile temperature-one example system. -/
def system : System 2 Unit where
  glue := physics
  tileSet := tiles
  seed := seed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by rw [seed_support]; exact Set.finite_singleton _
  seed_isAssembly := by
    rw [IsAssembly, seed_support]
    refine ⟨Set.singleton_nonempty _, fun p hp q hq => ?_⟩
    simp only [Set.mem_singleton_iff] at hp hq
    subst p q
    exact Relation.ReflTransGen.refl
  seed_usesOnly := by
    intro p t hp
    by_cases h : p = Position.origin
    · subst p
      rw [seed_origin] at hp
      cases hp
      simp [tiles]
    · rw [seed_of_ne h] at hp
      cases hp
  seed_stable := by
    apply stable_one_of_bindingConnected
    rw [BindingConnected, seed_support]
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p q
    exact Relation.ReflTransGen.refl

/-- Raw node data: integer coordinates and a tile type. -/
abbrev Raw := (ℤ × ℤ) × TileType 2 (GluePort Unit)

/-- The typed node of raw data. -/
def toNode (p : Raw) : Node 2 (GluePort Unit) := (pos2 p.1.1 p.1.2, p.2)

/-- A unit step whose two facing ports carry the glue. -/
def StepOK (p q : Raw) : Prop :=
  (q.1 = (p.1.1 + 1, p.1.2) ∧ p.2 east = g ∧ q.2 west = g) ∨
    (q.1 = (p.1.1 - 1, p.1.2) ∧ p.2 west = g ∧ q.2 east = g) ∨
    (q.1 = (p.1.1, p.1.2 + 1) ∧ p.2 north = g ∧ q.2 south = g) ∨
    (q.1 = (p.1.1, p.1.2 - 1) ∧ p.2 south = g ∧ q.2 north = g)

instance : DecidableRel StepOK := fun p q => by unfold StepOK; infer_instance

theorem g_bond : 0 < GluePhysics.bond physics g g := by decide

theorem pos2_inj {a b c d : ℤ} (h : pos2 a b = pos2 c d) : a = c ∧ b = d := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem translate_pos2 (a b c d : ℤ) :
    Position.translate (pos2 a b) (pos2 c d) = pos2 (a + c) (b + d) := by
  funext i; fin_cases i <;> simp [Position.translate]

theorem step_east_pos2 : east.step = pos2 1 0 := by
  funext i; fin_cases i <;> simp [east, Direction.step, AxisSign.coefficient]
theorem step_west_pos2 : west.step = pos2 (-1) 0 := by
  funext i; fin_cases i <;> simp [west, Direction.step, AxisSign.coefficient]
theorem step_north_pos2 : north.step = pos2 0 1 := by
  funext i; fin_cases i <;> simp [north, Direction.step, AxisSign.coefficient]
theorem step_south_pos2 : south.step = pos2 0 (-1) := by
  funext i; fin_cases i <;> simp [south, Direction.step, AxisSign.coefficient]

theorem step_of_ok {p q : Raw} (h : StepOK p q) :
    PositiveRouteStep system.glue.interactionLaw (toNode p) (toNode q) := by
  obtain ⟨⟨a, b⟩, s⟩ := p
  obtain ⟨⟨a', b'⟩, t⟩ := q
  simp only [StepOK, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, hs, ht⟩ | ⟨⟨rfl, rfl⟩, hs, ht⟩ | ⟨⟨rfl, rfl⟩, hs, ht⟩ |
    ⟨⟨rfl, rfl⟩, hs, ht⟩
  · refine ⟨west, ?_, ?_⟩
    · simp only [toNode]; rw [step_west_pos2, translate_pos2]; congr 1 <;> ring
    · show 0 < GluePhysics.bond physics (t west) (s west.opposite)
      rw [show west.opposite = east from rfl, hs, ht]; exact g_bond
  · refine ⟨east, ?_, ?_⟩
    · simp only [toNode]; rw [step_east_pos2, translate_pos2]; congr 1 <;> ring
    · show 0 < GluePhysics.bond physics (t east) (s east.opposite)
      rw [show east.opposite = west from rfl, hs, ht]; exact g_bond
  · refine ⟨south, ?_, ?_⟩
    · simp only [toNode]; rw [step_south_pos2, translate_pos2]; congr 1 <;> ring
    · show 0 < GluePhysics.bond physics (t south) (s south.opposite)
      rw [show south.opposite = north from rfl, hs, ht]; exact g_bond
  · refine ⟨north, ?_, ?_⟩
    · simp only [toNode]; rw [step_north_pos2, translate_pos2]; congr 1 <;> ring
    · show 0 < GluePhysics.bond physics (t north) (s north.opposite)
      rw [show north.opposite = south from rfl, hs, ht]; exact g_bond

/-- A positive step from `x` leaves through a glued face of `x`. -/
theorem step_dir {x v : Node 2 (GluePort Unit)}
    (h : PositiveRouteStep system.glue.interactionLaw x v) :
    ∃ dd : Direction 2, x.2 dd = g ∧ v.1 = Position.translate dd.step x.1 := by
  obtain ⟨e, he, hpos⟩ := h
  refine ⟨e.opposite, ?_, ?_⟩
  · have hb : 0 < GluePhysics.bond physics (v.2 e) (x.2 e.opposite) := hpos
    rcases hx : x.2 e.opposite with _ | ⟨⟨⟩⟩
    · rw [hx, GluePhysics.bond_none_right] at hb
      exact absurd hb (lt_irrefl 0)
    · rfl
  · rw [← he, Direction.step_opposite]
    unfold Position.translate
    exact (neg_add_cancel_left _ _).symm

/-- The typed path of a raw list. -/
def mkPath (L : List Raw) (hne : L ≠ []) (hnd : (L.map Prod.fst).Nodup)
    (hch : L.IsChain StepOK) : TypedPath 2 system.glue.interactionLaw where
  nodes := L.map toNode
  ne_nil := by simpa using hne
  simple := by
    refine ⟨?_, ?_⟩
    · have : TypedWord.positions (L.map toNode) = (L.map Prod.fst).map (fun p => pos2 p.1 p.2) := by
        simp [TypedWord.positions, toNode, Function.comp_def]
      rw [this]
      refine hnd.map ?_
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      obtain ⟨rfl, rfl⟩ := pos2_inj h
      rfl
    · rw [List.isChain_map]
      exact hch.imp fun _ _ h => step_of_ok h

/-- The seed node. -/
def seedNode : Node 2 (GluePort Unit) := toNode ((0, 0), tSd)

theorem pos2_zero : pos2 0 0 = Position.origin := by
  funext i; fin_cases i <;> rfl

theorem seed_pos2 {a b : ℤ} (h : (a, b) ≠ (0, 0)) : system.seedState.1 (pos2 a b) = none := by
  change seed (pos2 a b) = none
  apply seed_of_ne
  intro h'
  rw [← pos2_zero] at h'
  obtain ⟨rfl, rfl⟩ := pos2_inj h'
  exact h rfl

theorem mkPath_anchored (L : List Raw) (hne : L ≠ []) (hnd : (L.map Prod.fst).Nodup)
    (hch : L.IsChain StepOK) (hhead : StepOK ((0, 0), tSd) (L.head hne))
    (hinv : ∀ p ∈ L, p.2 ∈ tiles) (hvac : ∀ p ∈ L, p.1 ≠ (0, 0)) :
    SeedAnchored system seedNode (mkPath L hne hnd hch) where
  parent_occupied := by
    change seed (pos2 0 0) = some tSd
    rw [pos2_zero]; exact seed_origin
  parent_step := by
    have : (mkPath L hne hnd hch).head = toNode (L.head hne) := by
      simp [TypedPath.head, mkPath, List.head_map]
    rw [this]
    exact step_of_ok hhead
  inventory := by
    intro n hn
    simp only [mkPath, List.mem_map] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact hinv p hp
  vacant := by
    intro n hn
    simp only [mkPath, List.mem_map] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact seed_pos2 (hvac p hp)

theorem dropLast_map' {α β : Type*} (f : α → β) : ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := dropLast_map' f (b :: l)
    change f a :: ((b :: l).map f).dropLast = f a :: (b :: l).dropLast.map f
    rw [ih]

theorem mkPath_heightLast (L : List Raw) (hne : L ≠ []) (hnd : (L.map Prod.fst).Nodup)
    (hch : L.IsChain StepOK) {h : ℤ} (hlast : (L.getLast hne).1.2 = h)
    (hbelow : ∀ p ∈ L.dropLast, p.1.2 < h) : (mkPath L hne hnd hch).HeightLast 1 h := by
  refine ⟨?_, ?_⟩
  · simp [TypedPath.last, mkPath, List.getLast_map, toNode, hlast]
  · intro n hn
    simp only [mkPath, dropLast_map', List.mem_map] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    simpa [toNode] using hbelow p hp

theorem mkPath_rows (L : List Raw) (hne : L ≠ []) (hnd : (L.map Prod.fst).Nodup)
    (hch : L.IsChain StepOK) {y₀ : ℤ} (hrow : ∀ p ∈ L, y₀ ≤ p.1.2) :
    ∀ n ∈ (mkPath L hne hnd hch).nodes, y₀ ≤ n.1 1 := by
  intro n hn
  simp only [mkPath, List.mem_map] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  simpa [toNode] using hrow p hp

theorem mkPath_vertexAt (L : List Raw) (hne : L ≠ []) (hnd : (L.map Prod.fst).Nodup)
    (hch : L.IsChain StepOK) {k : ℕ} (hk : k < L.length) :
    (mkPath L hne hnd hch).toLatticePath.vertexAt k = pos2 (L[k]).1.1 (L[k]).1.2 := by
  rw [TypedPath.toLatticePath_vertexAt _ (by simpa [mkPath] using hk)]
  simp [mkPath, toNode]

/-! #### B.P4, B0, B.P3: a pump stopped by the original prefix, with an empty candidate set -/

/-- The h-successful path (`h = 3`): `(1,0)…(3,0)`, up, back west at row 1, up, east at
row 2, down to `(5,0)`, east to `(6,0)`, up to `(6,3)`.  Each tile has exactly its incoming
and outgoing glue. -/
def LP : List Raw :=
  [((1, 0), tH), ((2, 0), tH), ((3, 0), tA), ((3, 1), tB), ((2, 1), tC), ((2, 2), tD),
    ((3, 2), tH), ((4, 2), tH), ((5, 2), tB), ((5, 1), tV), ((5, 0), tC), ((6, 0), tA),
    ((6, 1), tV), ((6, 2), tV), ((6, 3), tT)]

theorem LP_ne : LP ≠ [] := by simp [LP]
theorem LP_nodup : (LP.map Prod.fst).Nodup := by decide
theorem LP_chain : LP.IsChain StepOK := by decide

/-- The path `P`. -/
def P : TypedPath 2 system.glue.interactionLaw := mkPath LP LP_ne LP_nodup LP_chain

theorem P_hsucc : HSucc system 3 P := by
  refine ⟨⟨seedNode, mkPath_anchored LP LP_ne LP_nodup LP_chain (by decide) ?_ ?_⟩,
    mkPath_heightLast LP LP_ne LP_nodup LP_chain (by decide) (by decide)⟩
  · simp [LP, tiles]
  · decide

theorem P_vertexAt {k : ℕ} (hk : k < LP.length) :
    P.toLatticePath.vertexAt k = pos2 (LP[k]).1.1 (LP[k]).1.2 :=
  mkPath_vertexAt LP LP_ne LP_nodup LP_chain hk

theorem P_rows : ∀ n ∈ P.nodes, (0 : ℤ) ≤ n.1 1 :=
  mkPath_rows LP LP_ne LP_nodup LP_chain (by decide)

theorem P_signed (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 10) :
    SignedAt P.toLatticePath .positive s := by
  rcases hs with rfl | rfl | rfl <;>
    · rw [SignedAt, P_vertexAt (by simp [LP]), P_vertexAt (by simp [LP])]
      simp [LP, AxisSign.coefficient]

theorem P_visible (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 10) : VisibleAt P.toLatticePath s := by
  have hh := (P_signed s hs).horizontalAt
  have hrow : (P.toLatticePath.vertexAt s) 1 = 0 := by
    rcases hs with rfl | rfl | rfl <;> rw [P_vertexAt (by simp [LP])] <;> simp [LP]
  rw [hrow] at hh
  exact visible_of_rows_ge P_rows hh

/-- The supplied REP data `p = 0`, `i = 1`, `j = 10`, `ε = east`, `c = 1`, `m = 1`
(`Δ = (3, 0)`). -/
def R : RepData P .positive 1 1 where
  p := 0
  i := 1
  j := 10
  p_lt_i := by norm_num
  i_lt_j := by norm_num
  j_succ_lt := by simp [P, mkPath, LP]
  sign_p := P_signed 0 (by simp)
  sign_i := P_signed 1 (by simp)
  sign_j := P_signed 10 (by simp)
  col_p := by simp [bondColumn, P_vertexAt (show 0 < LP.length by simp [LP]), LP]
  vis_p := P_visible 0 (by simp)
  vis_i := P_visible 1 (by simp)
  vis_j := P_visible 10 (by simp)
  label := rfl
  side := by
    simp [P_vertexAt (show 1 < LP.length by simp [LP]), LP, AxisSign.coefficient]
  disp := by
    simp [P_vertexAt (show 1 < LP.length by simp [LP]),
      P_vertexAt (show 10 < LP.length by simp [LP]), LP, AxisSign.coefficient]
  dy := by
    simp [P_vertexAt (show 1 < LP.length by simp [LP]),
      P_vertexAt (show 10 < LP.length by simp [LP]), LP]

theorem R_q_le {t : ℕ} (ht : t ≤ 10) : R.q t = toNode (LP[t]'(by simp [LP]; omega)) := by
  change P.pumpWord 1 10 _ _ t = _
  rw [P.pumpWord_prefix 1 10 (by norm_num) (by simp [P, mkPath, LP]) ht]
  simp [P, mkPath]

theorem R_vec : P.pumpVector 1 10 (by simp [P, mkPath, LP]) (by simp [P, mkPath, LP]) =
    pos2 3 0 := by
  unfold TypedPath.pumpVector
  simp only [P, mkPath, List.getElem_map, toNode]
  funext a; fin_cases a <;> simp [LP]

theorem R_q_shift {t : ℕ} (ht : 2 ≤ t) (ht' : t ≤ 4) :
    R.q (t + 9) = (R.q t).translate (pos2 3 0) := by
  have h := (P.pumpWord_period 1 10 (by norm_num) (by simp [P, mkPath, LP])).2 t (by omega)
  rw [R_vec] at h
  exact h

theorem R_q11 : R.q 11 = toNode ((6, 0), tA) := by
  rw [show (11 : ℕ) = 2 + 9 from rfl, R_q_shift (by norm_num) (by norm_num), R_q_le (by norm_num)]
  simp only [toNode, Node.translate, LP, translate_pos2]
  norm_num

theorem R_q12 : R.q 12 = toNode ((6, 1), tB) := by
  rw [show (12 : ℕ) = 3 + 9 from rfl, R_q_shift (by norm_num) (by norm_num), R_q_le (by norm_num)]
  simp only [toNode, Node.translate, LP, translate_pos2]
  norm_num

theorem R_q13 : R.q 13 = toNode ((5, 1), tC) := by
  rw [show (13 : ℕ) = 4 + 9 from rfl, R_q_shift (by norm_num) (by norm_num), R_q_le (by norm_num)]
  simp only [toNode, Node.translate, LP, translate_pos2]
  norm_num

/-- The stopped pump prefix `Q = q[0..13)`. -/
def LQ : List Raw :=
  [((1, 0), tH), ((2, 0), tH), ((3, 0), tA), ((3, 1), tB), ((2, 1), tC), ((2, 2), tD),
    ((3, 2), tH), ((4, 2), tH), ((5, 2), tB), ((5, 1), tV), ((5, 0), tC), ((6, 0), tA),
    ((6, 1), tB)]

theorem LQ_ne : LQ ≠ [] := by simp [LQ]
theorem LQ_nodup : (LQ.map Prod.fst).Nodup := by decide
theorem LQ_chain : LQ.IsChain StepOK := by decide

/-- The path `Q`. -/
def Q : TypedPath 2 system.glue.interactionLaw := mkPath LQ LQ_ne LQ_nodup LQ_chain

theorem hQa : SeedAnchored system seedNode Q :=
  mkPath_anchored LQ LQ_ne LQ_nodup LQ_chain (by decide) (by simp [LQ, tiles]) (by decide)

theorem hQ : Q.nodes = (List.range 13).map R.q := by
  apply List.ext_getElem (by simp [Q, mkPath, LQ])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_map, List.getElem_range, Q, mkPath]
  rcases Nat.lt_or_ge t 11 with ht | ht
  · rw [R_q_le (by omega)]
    congr 1
    interval_cases t <;> rfl
  · interval_cases t
    · rw [R_q11]; rfl
    · rw [R_q12]; rfl

theorem hbad : (R.q 13).1 ∈ system.seed.support ∨ ∃ s < 13, (R.q s).1 = (R.q 13).1 :=
  Or.inr ⟨9, by norm_num, by rw [R_q_le (by norm_num), R_q13]; rfl⟩

/-- The reference with its excluded successor, as raw data. -/
def LE : List Raw := LQ ++ [((5, 1), tC)]

theorem hE : Q.nodes ++ [R.q 13] = LE.map toNode := by
  rw [R_q13]; simp [Q, mkPath, LE]

/-- **The candidate set is empty**: every allowed departure from `Q` (at the two branch
vertices `11`, `12`) would need a glue on a face of `tA = q_11` or `tB = q_12` other than the
two used by `Q` and its excluded successor; those two faces lead back to the predecessor or to
the reference successor, which a strict turn excludes. -/
theorem example_empty : ∀ V, ¬EnlargedCandidate system 3 .positive 1
    ((P.toLatticePath.vertexAt R.p) 1) Q.nodes (R.q 13) R.j V := by
  rintro V ⟨-, ⟨b, hb1, hb2, hdep⟩, -, -⟩
  have hb1' : 11 ≤ b := hb1
  have hb2' : b ≤ 12 := by
    have : Q.nodes.length = 13 := by simp [Q, mkPath, LQ]
    omega
  unfold DepartsAt at hdep
  rw [hE] at hdep
  obtain ⟨htake, a, v, u, x, ha, hv, he, hturn⟩ := hdep
  have hVb : V.nodes[b]? = (LE.map toNode)[b]? :=
    (getElem?_eq_of_take_eq htake (Nat.lt_succ_self b)).symm
  obtain ⟨hblen, hvb⟩ := List.getElem?_eq_some_iff.mp hv
  have hstep := V.chain.getElem b hblen
  rw [hvb] at hstep
  interval_cases b
  · have h1 : (LE.map toNode)[11]? = some (toNode ((6, 0), tA)) := rfl
    have h2 : (LE.map toNode)[12]? = some (toNode ((6, 1), tB)) := rfl
    have h3 : incomingEdge (LE.map toNode) 12 = some (pos2 5 0, pos2 6 0) := rfl
    rw [h1] at hVb
    rw [h2] at ha
    rw [h3] at he
    obtain rfl := Option.some.inj ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨hb, hVb'⟩ := List.getElem?_eq_some_iff.mp hVb
    rw [hVb'] at hstep
    obtain ⟨dd, hg, hpos⟩ := step_dir hstep
    rcases direction_cases dd with rfl | rfl | rfl | rfl
    · exact absurd hg (by decide)
    · apply TurnBeats_ne_back hturn
      rw [hpos]; simp only [toNode]; rw [step_west_pos2, translate_pos2]; norm_num
    · apply hturn.ne
      rw [hpos]; simp only [toNode]; rw [step_north_pos2, translate_pos2]; norm_num
    · exact absurd hg (by decide)
  · have h1 : (LE.map toNode)[12]? = some (toNode ((6, 1), tB)) := rfl
    have h2 : (LE.map toNode)[13]? = some (toNode ((5, 1), tC)) := rfl
    have h3 : incomingEdge (LE.map toNode) 13 = some (pos2 6 0, pos2 6 1) := rfl
    rw [h1] at hVb
    rw [h2] at ha
    rw [h3] at he
    obtain rfl := Option.some.inj ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨hb, hVb'⟩ := List.getElem?_eq_some_iff.mp hVb
    rw [hVb'] at hstep
    obtain ⟨dd, hg, hpos⟩ := step_dir hstep
    rcases direction_cases dd with rfl | rfl | rfl | rfl
    · exact absurd hg (by decide)
    · apply hturn.ne
      rw [hpos]; simp only [toNode]; rw [step_west_pos2, translate_pos2]; norm_num
    · exact absurd hg (by decide)
    · apply TurnBeats_ne_back hturn
      rw [hpos]; simp only [toNode]; rw [step_south_pos2, translate_pos2]; norm_num

/-- **Non-vacuity of B.P3**: the pump of `R` stops at `q_13 = (5,1)`, which is the original
`P_9`. -/
theorem example_firstExcluded :
    (R.q 13).1 ∈ system.seed.support ∨ (R.q 13).1 ∈ TypedWord.positions (P.nodes.take (10 + 1)) :=
  pump_firstExcluded_hits P R.i_lt_j R.hj system.seed hbad
    (fun u hu w hw h => pumpPrefix_simple hQ u (by omega) w (by omega) h)

/-- **Non-vacuity of B.P4 and B0**: the example satisfies every hypothesis of
`branch_of_enlargedCandidates_empty` (the candidate set is empty by `example_empty`), so
`D = q[11..13]` is an enclosing branch of `P` at `j = 10` with EC. -/
theorem example_branch :
    ∃ D : TypedPath 2 system.glue.interactionLaw,
      D.nodes = (List.range (13 - R.j)).map (fun t => R.q (R.j + 1 + t)) ∧
      EnclBranch system 3 1 P D Q R.p R.j ∧
      EC system 3 .positive 1 ((P.toLatticePath.vertexAt R.p) 1) Q.nodes (R.q 13) R.j := by
  obtain ⟨D, hD, hB, -, -, hEC⟩ := branch_of_enlargedCandidates_empty P_hsucc R (by norm_num)
    (r := 13) (by show 10 < 13; norm_num) hbad hQ hQa example_empty
  exact ⟨D, hD, hB, hEC⟩

/-! #### B.P1: an infinite pump -/

/-- The row path `(1,0)…(6,0)` of `tH` tiles. -/
def LP1 : List Raw :=
  [((1, 0), tH), ((2, 0), tH), ((3, 0), tH), ((4, 0), tH), ((5, 0), tH), ((6, 0), tH)]

theorem LP1_ne : LP1 ≠ [] := by simp [LP1]
theorem LP1_nodup : (LP1.map Prod.fst).Nodup := by decide
theorem LP1_chain : LP1.IsChain StepOK := by decide

/-- The row path `P₁`. -/
def P1 : TypedPath 2 system.glue.interactionLaw := mkPath LP1 LP1_ne LP1_nodup LP1_chain

theorem P1_vertexAt {k : ℕ} (hk : k < LP1.length) :
    P1.toLatticePath.vertexAt k = pos2 (LP1[k]).1.1 (LP1[k]).1.2 :=
  mkPath_vertexAt LP1 LP1_ne LP1_nodup LP1_chain hk

theorem P1_signed (s : ℕ) (hs : s < 5) : SignedAt P1.toLatticePath .positive s := by
  rw [SignedAt, P1_vertexAt (by simp [LP1]; omega), P1_vertexAt (by simp [LP1]; omega)]
  interval_cases s <;> simp [LP1, AxisSign.coefficient]

theorem P1_visible (s : ℕ) (hs : s < 5) : VisibleAt P1.toLatticePath s := by
  have hh := (P1_signed s hs).horizontalAt
  have hrow : (P1.toLatticePath.vertexAt s) 1 = 0 := by
    rw [P1_vertexAt (by simp [LP1]; omega)]; interval_cases s <;> simp [LP1]
  rw [hrow] at hh
  exact visible_of_rows_ge (mkPath_rows LP1 LP1_ne LP1_nodup LP1_chain (by decide)) hh

/-- REP data on the row: `p = 0`, `i = 1`, `j = 4`, `c = 1`, `m = 1` (`Δ = (3, 0)`). -/
def R1 : RepData P1 .positive 1 1 where
  p := 0
  i := 1
  j := 4
  p_lt_i := by norm_num
  i_lt_j := by norm_num
  j_succ_lt := by simp [P1, mkPath, LP1]
  sign_p := P1_signed 0 (by norm_num)
  sign_i := P1_signed 1 (by norm_num)
  sign_j := P1_signed 4 (by norm_num)
  col_p := by simp [bondColumn, P1_vertexAt (show 0 < LP1.length by simp [LP1]), LP1]
  vis_p := P1_visible 0 (by norm_num)
  vis_i := P1_visible 1 (by norm_num)
  vis_j := P1_visible 4 (by norm_num)
  label := rfl
  side := by
    simp [P1_vertexAt (show 1 < LP1.length by simp [LP1]), LP1, AxisSign.coefficient]
  disp := by
    simp [P1_vertexAt (show 1 < LP1.length by simp [LP1]),
      P1_vertexAt (show 4 < LP1.length by simp [LP1]), LP1, AxisSign.coefficient]
  dy := by
    simp [P1_vertexAt (show 1 < LP1.length by simp [LP1]),
      P1_vertexAt (show 4 < LP1.length by simp [LP1]), LP1]

/-- The row node `((n+1, 0), tH)`. -/
def rowRaw (n : ℕ) : Raw := (((n : ℤ) + 1, 0), tH)

theorem R1_q_le {t : ℕ} (ht : t ≤ 4) : R1.q t = toNode (LP1[t]'(by simp [LP1]; omega)) := by
  change P1.pumpWord 1 4 _ _ t = _
  rw [P1.pumpWord_prefix 1 4 (by norm_num) (by simp [P1, mkPath, LP1]) ht]
  simp [P1, mkPath]

theorem R1_vec : P1.pumpVector 1 4 (by simp [P1, mkPath, LP1]) (by simp [P1, mkPath, LP1]) =
    pos2 3 0 := by
  unfold TypedPath.pumpVector
  simp only [P1, mkPath, List.getElem_map, toNode]
  funext a; fin_cases a <;> simp [LP1]

theorem R1_q (n : ℕ) : R1.q n = toNode (rowRaw n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 4
    · rw [R1_q_le hn]
      congr 1
      interval_cases n <;> simp [LP1, rowRaw]
    · have h := (P1.pumpWord_period 1 4 (by norm_num) (by simp [P1, mkPath, LP1])).2 (n - 3)
        (by omega)
      have ih' : P1.pumpWord 1 4 (by norm_num) (by simp [P1, mkPath, LP1]) (n - 3) =
          toNode (rowRaw (n - 3)) := ih (n - 3) (by omega)
      rw [show n - 3 + (4 - 1) = n by omega, ih', R1_vec] at h
      change P1.pumpWord 1 4 _ _ n = _
      rw [h]
      simp only [toNode, rowRaw, Node.translate, translate_pos2]
      congr 2
      push_cast [show (n - 3 : ℕ) = n - 3 from rfl, Nat.cast_sub (show 3 ≤ n by omega)]
      ring

theorem rowRaw_step (n : ℕ) : StepOK (rowRaw n) (rowRaw (n + 1)) := by
  unfold StepOK
  left
  refine ⟨?_, rfl, rfl⟩
  simp only [rowRaw, Prod.mk.injEq, and_true]
  push_cast; ring

/-- The pump ray of `R1`. -/
def ray1 : TypedRay 2 system.glue.interactionLaw where
  node n := toNode (rowRaw n)
  injective := by
    intro a b h
    have h' : pos2 ((a : ℤ) + 1) 0 = pos2 ((b : ℤ) + 1) 0 := h
    have := (pos2_inj h').1
    omega
  step n := step_of_ok (rowRaw_step n)

theorem ray1_anchored : RayAnchored system system.seedState seedNode ray1 where
  parent_occupied := by
    change seed (pos2 0 0) = some tSd
    rw [pos2_zero]; exact seed_origin
  parent_step := step_of_ok (by decide)
  inventory n := by simp [ray1, toNode, rowRaw, system, tiles]
  vacant n := by
    change system.seedState.1 (pos2 ((n : ℤ) + 1) 0) = none
    apply seed_pos2
    simp only [ne_eq, Prod.mk.injEq, not_and]
    intro h
    omega

/-- **Non-vacuity of B.P1**: the row pump is PUMP4's infinite alternative; its escape
witness exists (zone with `N = 0`, `m = 1`). -/
theorem example_infinite_escape :
    ∃ n, SeedAnchored system seedNode (ray1.prefixPath n) ∧
      ∃ x ∈ (ray1.prefixPath n).nodes, x.1 ∉ zone 0 1 :=
  pump_infinite_escape R1 (by norm_num) 0 (funext fun n => (R1_q n).symm) ray1_anchored

/-! #### B.P2: a pump reaching height `h = 10` -/

/-- The staircase path `(1,0),(2,0),(3,0)…(3,3),(4,3),(5,3),(6,3)…(6,10)` of `tU` tiles. -/
def LP2 : List Raw :=
  [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((3, 1), tU), ((3, 2), tU), ((3, 3), tU),
    ((4, 3), tU), ((5, 3), tU), ((6, 3), tU), ((6, 4), tU), ((6, 5), tU), ((6, 6), tU),
    ((6, 7), tU), ((6, 8), tU), ((6, 9), tU), ((6, 10), tU)]

theorem LP2_ne : LP2 ≠ [] := by simp [LP2]
theorem LP2_nodup : (LP2.map Prod.fst).Nodup := by decide
theorem LP2_chain : LP2.IsChain StepOK := by decide

/-- The staircase `P₂`. -/
def P2 : TypedPath 2 system.glue.interactionLaw := mkPath LP2 LP2_ne LP2_nodup LP2_chain

theorem P2_vertexAt {k : ℕ} (hk : k < LP2.length) :
    P2.toLatticePath.vertexAt k = pos2 (LP2[k]).1.1 (LP2[k]).1.2 :=
  mkPath_vertexAt LP2 LP2_ne LP2_nodup LP2_chain hk

theorem P2_signed (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 7) :
    SignedAt P2.toLatticePath .positive s := by
  rcases hs with rfl | rfl | rfl <;>
    · rw [SignedAt, P2_vertexAt (by simp [LP2]), P2_vertexAt (by simp [LP2])]
      simp [LP2, AxisSign.coefficient]

theorem P2_visible (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 7) : VisibleAt P2.toLatticePath s := by
  have hh := (P2_signed s hs).horizontalAt
  have hc : HorizontalAt (P2.toLatticePath.vertexAt s, P2.toLatticePath.vertexAt (s + 1))
      (bondColumn P2.toLatticePath .positive s) ((P2.toLatticePath.vertexAt s) 1) := hh
  rcases hs with rfl | rfl | rfl
  · have hrow : (P2.toLatticePath.vertexAt 0) 1 = 0 := by rw [P2_vertexAt (by simp [LP2])]; simp [LP2]
    rw [hrow] at hc
    exact visible_of_rows_ge (mkPath_rows LP2 LP2_ne LP2_nodup LP2_chain (by decide)) hc
  · have hrow : (P2.toLatticePath.vertexAt 1) 1 = 0 := by rw [P2_vertexAt (by simp [LP2])]; simp [LP2]
    rw [hrow] at hc
    exact visible_of_rows_ge (mkPath_rows LP2 LP2_ne LP2_nodup LP2_chain (by decide)) hc
  · -- `g_7 = (5,3)–(6,3)`: every node below row 3 has `x ≤ 3`
    have hcol : bondColumn P2.toLatticePath .positive 7 = 5 := by
      simp [bondColumn, P2_vertexAt (show 7 < LP2.length by simp [LP2]), LP2]
    rw [hcol] at hc
    unfold VisibleAt
    rw [visible_south_iff (pathObstacles P2.toLatticePath)
      (fun s hs => P2.toLatticePath.adjacent_of_mem_bonds hs) hc]
    rintro t ht ⟨r, hr, htr⟩
    have h1 := (P2.toLatticePath.mem_vertices_of_mem_bonds ht).1
    simp only [TypedPath.toLatticePath_vertices, P2, mkPath, List.map_map, List.mem_map] at h1
    obtain ⟨p, hp, hpt⟩ := h1
    have hrow7 : (P2.toLatticePath.vertexAt 7) 1 = 3 := by
      rw [P2_vertexAt (by simp [LP2])]; simp [LP2]
    rw [hrow7] at hr
    have ht1 : t.1 1 = r := htr.1
    have ht0 : t.1 0 = 5 ∨ t.1 0 = 6 := by rcases htr.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    rw [← hpt] at ht1 ht0
    have hy : p.1.2 = r := by simpa [toNode] using ht1
    have hx : p.1.1 = 5 ∨ p.1.1 = 6 := by simpa [toNode] using ht0
    have key : ∀ q ∈ LP2, q.1.2 < 3 → q.1.1 ≠ 5 ∧ q.1.1 ≠ 6 := by decide
    have := key p hp (by omega)
    omega

/-- REP data on the staircase: `p = 0`, `i = 1`, `j = 7`, `c = 1`, `m = 1`
(`Δ = (3, 3)`). -/
def R2 : RepData P2 .positive 1 1 where
  p := 0
  i := 1
  j := 7
  p_lt_i := by norm_num
  i_lt_j := by norm_num
  j_succ_lt := by simp [P2, mkPath, LP2]
  sign_p := P2_signed 0 (by simp)
  sign_i := P2_signed 1 (by simp)
  sign_j := P2_signed 7 (by simp)
  col_p := by simp [bondColumn, P2_vertexAt (show 0 < LP2.length by simp [LP2]), LP2]
  vis_p := P2_visible 0 (by simp)
  vis_i := P2_visible 1 (by simp)
  vis_j := P2_visible 7 (by simp)
  label := rfl
  side := by
    simp [P2_vertexAt (show 1 < LP2.length by simp [LP2]), LP2, AxisSign.coefficient]
  disp := by
    simp [P2_vertexAt (show 1 < LP2.length by simp [LP2]),
      P2_vertexAt (show 7 < LP2.length by simp [LP2]), LP2, AxisSign.coefficient]
  dy := by
    simp [P2_vertexAt (show 1 < LP2.length by simp [LP2]),
      P2_vertexAt (show 7 < LP2.length by simp [LP2]), LP2]

theorem P2_heightLast : P2.HeightLast 1 (height 1) :=
  mkPath_heightLast LP2 LP2_ne LP2_nodup LP2_chain (by decide) (by decide)

/-- The pump node `q_21 = P_3 + 3Δ = (12, 10)` reaches height `10`. -/
theorem R2_q21 : (R2.q 21).1 1 = 10 := by
  have h := P2.pumpWord_eq 1 7 (by norm_num) (by simp [P2, mkPath, LP2]) 3 1 (by norm_num)
  change (P2.pumpWord 1 7 _ _ 21).1 1 = 10
  rw [show (21 : ℕ) = 1 + 1 + ((7 - 1) * 3 + 1) from rfl, h]
  simp only [Node.translate_fst, Position.translate_apply, Pi.smul_apply, TypedPath.pumpVector,
    Pi.sub_apply, P2, mkPath, List.getElem_map, toNode]
  simp [LP2]

/-- **Non-vacuity of B.P2**: the staircase pump reaches height `10` at `s = 21`. -/
theorem example_reachesHeight :
    R2.j < 21 ∧ R2.i + 1 ≤ 21 - (R2.j - R2.i) ∧ 7 * 1 ≤ (R2.q (21 - (R2.j - R2.i))).1 1 ∧
      3 * 1 ≤ |(R2.q 21).1 0 - (R2.q (21 - (R2.j - R2.i))).1 0| ∧
      ((R2.q 21).1 ∉ zone 0 1 ∨ (R2.q (21 - (R2.j - R2.i))).1 ∉ zone 0 1) :=
  pump_reachesHeight_escape R2 (by norm_num) 0 P2_heightLast (by rw [R2_q21]; simp [height])

/-! #### P9.mem: three departures composing (`ε = west`, left turns) -/

/-- The fixed rank on `{tU}`. -/
def rankU : TileRank (GluePort Unit) where
  inventory := {tU}
  rank := fun _ => 0
  injOn := by
    intro a ha b hb _
    simp only [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]

/-- `V = (1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(−1,1),(−1,2)`, height `2`. -/
def LV : List Raw :=
  [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((3, 1), tU), ((2, 1), tU), ((1, 1), tU),
    ((0, 1), tU), ((-1, 1), tU), ((-1, 2), tU)]

theorem LV_ne : LV ≠ [] := by simp [LV]
theorem LV_nodup : (LV.map Prod.fst).Nodup := by decide
theorem LV_chain : LV.IsChain StepOK := by decide

/-- The alleged violator `V`. -/
def V9 : TypedPath 2 system.glue.interactionLaw := mkPath LV LV_ne LV_nodup LV_chain

/-- `A = (1,0),(2,0),(3,0),(4,0),(4,1)`. -/
def LA : List Raw := [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((4, 0), tU), ((4, 1), tU)]

theorem LA_ne : LA ≠ [] := by simp [LA]
theorem LA_nodup : (LA.map Prod.fst).Nodup := by decide
theorem LA_chain : LA.IsChain StepOK := by decide

/-- The P5 candidate `A`. -/
def A9 : TypedPath 2 system.glue.interactionLaw := mkPath LA LA_ne LA_nodup LA_chain

/-- The reference `Q = (1,0)…(4,0)` with excluded successor `z = (5,0)`. -/
def Q9 : TypedWord 2 (GluePort Unit) :=
  [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((4, 0), tU)].map toNode
/-- The excluded successor of `Q9`. -/
def z9 : Node 2 (GluePort Unit) := toNode ((5, 0), tU)
/-- The forward word `B = (1,0),(2,0),(3,0),(3,1),(3,2)`. -/
def B9 : TypedWord 2 (GluePort Unit) :=
  [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((3, 1), tU), ((3, 2), tU)].map toNode
/-- The accepted prefix `W = B[0..3]`. -/
def W9 : TypedWord 2 (GluePort Unit) :=
  [((1, 0), tU), ((2, 0), tU), ((3, 0), tU), ((3, 1), tU)].map toNode
/-- The proposed successor `w = (3,2)` of `W9`. -/
def w9 : Node 2 (GluePort Unit) := toNode ((3, 2), tU)

theorem turn_EN (a b : ℤ) :
    TurnBeats .negative (pos2 (a - 1) b) (pos2 a b) (pos2 (a + 1) b) (pos2 a (b + 1)) := by
  have h1 : UnitStep (a - 1, b) (a, b) := by simp [UnitStep]
  have h2 : UnitStep (a, b) (a + 1, b) := by simp [UnitStep]
  have h3 : UnitStep (a, b) (a, b + 1) := by simp [UnitStep]
  refine ⟨adj_pos2 h1, adj_pos2 h2, adj_pos2 h3, ?_⟩
  unfold outgoingTurnOrder
  rw [heading_pos2 h1 east (by rw [stepVector_east]; simp),
    heading_pos2 h2 east (by rw [stepVector_east]; simp),
    heading_pos2 h3 north (by rw [stepVector_north]; simp)]
  decide

theorem turn_NW (a b : ℤ) :
    TurnBeats .negative (pos2 a (b - 1)) (pos2 a b) (pos2 a (b + 1)) (pos2 (a - 1) b) := by
  have h1 : UnitStep (a, b - 1) (a, b) := by simp [UnitStep]
  have h2 : UnitStep (a, b) (a, b + 1) := by simp [UnitStep]
  have h3 : UnitStep (a, b) (a - 1, b) := by simp [UnitStep]
  refine ⟨adj_pos2 h1, adj_pos2 h2, adj_pos2 h3, ?_⟩
  unfold outgoingTurnOrder
  rw [heading_pos2 h1 north (by rw [stepVector_north]; simp),
    heading_pos2 h2 north (by rw [stepVector_north]; simp),
    heading_pos2 h3 west (by rw [stepVector_west]; simp)]
  decide

/-- **Non-vacuity of P9.mem**: `A` departs from `(Q, z)` at `ρ = 3`, `B` from `A` at
`β = 2`, `V` from `(W, w)` at `α = 3` (all strict left turns, `ε = west`), `V` is
h-successful at `h = 2` with the cutoff `(2,0)–(3,0)` visible and no crossing of column `1`
below row `0`; hence `V` departs from `(Q, z)` at `η = 2`, lies in `C(Q, z, 1, g)`, and beats
`A`. -/
theorem example_forward :
    DepartsAt .negative Q9 z9 (min 3 (min 2 3)) V9.nodes ∧
      EnlargedCandidate system 2 .negative 1 0 Q9 z9 1 V9 ∧
      TypedPriority .negative rankU A9.nodes V9.nodes := by
  have hA : DepartsAt .negative Q9 z9 3 A9.nodes := by
    refine ⟨rfl, toNode ((5, 0), tU), toNode ((4, 1), tU), pos2 3 0, pos2 4 0, rfl, rfl, rfl, ?_⟩
    simpa [toNode] using turn_EN 4 0
  have hB : GeoBeatsAt .negative (2 + 1) A9.nodes B9 := by
    refine ⟨rfl, toNode ((4, 0), tU), toNode ((3, 1), tU), pos2 2 0, pos2 3 0, rfl, rfl, rfl, ?_⟩
    simpa [toNode] using turn_EN 3 0
  have hV : DepartsAt .negative W9 w9 3 V9.nodes := by
    refine ⟨rfl, toNode ((3, 2), tU), toNode ((2, 1), tU), pos2 3 0, pos2 3 1, rfl, rfl, rfl, ?_⟩
    simpa [toNode] using turn_NW 3 1
  have hrows := mkPath_rows LV LV_ne LV_nodup LV_chain (y₀ := 0) (by decide)
  refine forwardCandidate_mem_and_beats rankU (by norm_num) (by simp [Q9]) hA (by norm_num) hB
    (List.prefix_refl _) (by norm_num) (by simp [W9]) hV ?_ ?_
    (not_lowerCrossing_of_rows_ge hrows)
  · exact ⟨⟨seedNode, mkPath_anchored LV LV_ne LV_nodup LV_chain (by decide)
      (by simp [LV, tiles]) (by decide)⟩,
      mkPath_heightLast LV LV_ne LV_nodup LV_chain (by decide) (by decide)⟩
  · intro a a' ha ha'
    have e1 : W9[1]? = some (toNode ((2, 0), tU)) := rfl
    have e2 : W9[1 + 1]? = some (toNode ((3, 0), tU)) := rfl
    rw [e1] at ha
    rw [e2] at ha'
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj ha'
    exact visible_of_rows_ge hrows (c := 2) (by simp [HorizontalAt, toNode])

end BranchExample

end MW17
end Tile
