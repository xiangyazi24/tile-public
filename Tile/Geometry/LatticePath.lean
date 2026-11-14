/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.CycleParity
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range

/-!
# Position paths, rays and the simple connector (GEO9)

Plan §7.2 row `Geometry/LatticePath` (*position path / ray*: positions only, consecutive
`Adjacent`, `Nodup`; an `ℕ →` analogue) and §7.10 row `Geometry/LatticePath`
(declaration `simpleConnector_avoidsOpenArc` [GEO9]; contract: *allowed vertices and edges;
cycle adapter needs disjoint interiors and no common edge; `a ≥ p+2` sufficient, not
necessary*).  Paper source: C2.conn / GEO9 in F r02 §C.3, P r02 C11, P r03 C6; the
connector-versus-cycle correction P r07 A6 (a one-edge arc can be retraced); the frozen
binders D r08 C4 (`simpleConnector_avoidsOpenArc`); the round-9/10 qualification that
`a ≥ p+2` is sufficient but not necessary (F withdrew its "iff", P's square).

Mathematics.

* A **lattice path** is a nonempty list of positions, consecutive entries grid-adjacent, with
  no repeated position.  Its *interior* is the list without its two ends, its *bonds* the
  consecutive pairs.  A **lattice ray** is an injective `ℕ`-indexed sequence with adjacent
  consecutive terms; its prefixes are lattice paths.
* An **allowed graph** is a set of allowed vertices together with a set of allowed edges,
  every allowed edge a grid edge between allowed vertices.  It is *connected* when any two
  allowed vertices are joined by a walk along allowed edges.
* **GEO9.** If the allowed graph is connected, `u`, `v` are allowed and the open arc `A`
  (its interior vertices) avoids the allowed vertices, then there is a simple connector from
  `u` to `v` all of whose bonds are allowed edges, hence all of whose vertices are allowed
  and miss the open arc.  Proof: take a walk and erase its loops (Mathlib's `Walk.toPath`).
* **Cycle adapter.** A connector `C` from `u` to `v ≠ u` and a closing simple arc `A` from
  `v` to `u` whose interiors are disjoint and which share no edge form a nondegenerate
  simple cycle `C ++ interior A`.  Without the edge condition no cycle is claimed: the
  one-edge arc `v → u` and the one-edge connector `u → v` retrace each other.
* **`a ≥ p+2` is sufficient.** If the connector avoids the arc's interior and the arc has at
  least three vertices, every arc edge has an interior endpoint, so no edge is common.
  It is not necessary: P's square (arc `(1,0) → (0,0)`, connector
  `(0,0) → (0,1) → (1,1) → (1,0)`) closes to a simple 4-cycle with a one-edge arc.

A simple cycle on `Position 2` becomes a `Planar.ClosedWalk` with `IsSimple`
(`IsSimpleCycle.toClosedWalk`), so GEO1/GEO2 parity applies to it.

## Exported declarations (plan §7.10 row `Geometry/LatticePath`; node GEO9)

* `Tile.Geometry.LatticePath` (with `head`, `last`, `interior`, `bonds`, `map`,
  `mem_bonds_iff`, `adjacent_of_mem_bonds`, `mem_vertices_of_mem_bonds`,
  `head_not_mem_interior`, `last_not_mem_interior`, `interior_subset`,
  `mem_vertices_cases`, `vertices_eq_cons`, `bonds_map`) — position paths (§7.2, PATH1
  positional, GEO).
* `Tile.Geometry.LatticeRay`, `Tile.Geometry.LatticeRay.prefixPath` — position rays and
  their finite prefixes (§7.2).
* `Tile.Geometry.AllowedGraph`, `Tile.Geometry.AllowedGraph.Connected` — allowed vertices
  and edges (GEO9 binders).
* `Tile.Geometry.simpleConnector_avoidsOpenArc` — **GEO9** connector.
* `Tile.Geometry.noCommonEdge_of_allowed` — no common edge when no arc edge is allowed.
* `Tile.Geometry.LatticePath.bond_endpoint_mem_interior`,
  `Tile.Geometry.noCommonEdge_of_avoids_interior` — the sufficient condition `a ≥ p+2`.
* `Tile.Geometry.IsSimpleCycle`, `Tile.Geometry.connector_arc_isSimpleCycle` — the cycle
  adapter (disjoint interiors, no common edge).
* `Tile.Geometry.IsSimpleCycle.toClosedWalk`, `Tile.Geometry.IsSimpleCycle.toClosedWalk_isSimple`
  — the planar adapter to `Planar.ClosedWalk`.
* List helpers: `Tile.Geometry.mem_zip_tail_iff`, `Tile.Geometry.eq_cons_dropLast_tail`,
  `Tile.Geometry.mem_cases_head_interior_last`, `Tile.Geometry.LatticePath.map_vertices`.
* Example data: `Tile.Geometry.pos2`, `Tile.Geometry.exampleAllowedGraph`,
  `Tile.Geometry.exampleAllowedGraph_connected`, `Tile.Geometry.exampleArc`,
  `Tile.Geometry.squareConnector`, `Tile.Geometry.squareArc`.
* Non-vacuity: `Tile.Geometry.example_geo9_connector` (an explicit allowed graph and
  three-vertex-interior arc satisfying all GEO9 hypotheses, with the connector and the
  6-cycle), `Tile.Geometry.example_square_cycle` (P's square: one-edge arc, nondegenerate
  4-cycle), `Tile.Geometry.example_retrace_not_cycle` (the retraced one-edge arc is no
  simple cycle).
-/

namespace Tile
namespace Geometry

/-! ### Consecutive pairs of a list -/

theorem mem_zip_tail_iff {α : Type*} {l : List α} {s : α × α} :
    s ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, s = (l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩

/-- A nonempty list whose first and last entries differ is
`head :: (tail.dropLast ++ [getLast])`. -/
theorem eq_cons_dropLast_tail {α : Type*} {l : List α} (h : l ≠ [])
    (hne : l.head h ≠ l.getLast h) : l = l.head h :: (l.tail.dropLast ++ [l.getLast h]) := by
  match l, h, hne with
  | [], h, _ => exact absurd rfl h
  | [a], _, hne => exact absurd rfl hne
  | a :: b :: t, _, _ =>
      simp only [List.head_cons, List.tail_cons]
      rw [List.getLast_cons (List.cons_ne_nil b t), List.dropLast_append_getLast]

/-- Every entry of a nonempty list is its head, an entry of `tail.dropLast`, or its last
entry. -/
theorem mem_cases_head_interior_last {α : Type*} {l : List α} (h : l ≠ []) {x : α}
    (hx : x ∈ l) : x = l.head h ∨ x ∈ l.tail.dropLast ∨ x = l.getLast h := by
  match l, h, hx with
  | [], h, _ => exact absurd rfl h
  | [a], _, hx => left; simpa using hx
  | a :: b :: t, _, hx =>
      rcases List.mem_cons.mp hx with rfl | hx
      · left; rfl
      · right
        have hbt : b :: t ≠ [] := List.cons_ne_nil b t
        rw [← List.dropLast_append_getLast hbt] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · left; simpa using h1
        · right; rw [List.mem_singleton.mp h2, List.getLast_cons hbt]

/-! ### Lattice paths -/

/-- **A position path** (plan §7.2/§7.3 "position path"): a nonempty list of lattice
positions, consecutive entries grid-adjacent, no position repeated.  It records geometry
only — no tile types, and no chronological growth order. -/
structure LatticePath (d : ℕ) where
  vertices : List (Position d)
  ne_nil : vertices ≠ []
  chain : vertices.IsChain Adjacent
  nodup : vertices.Nodup

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- First vertex. -/
def head : Position d := P.vertices.head P.ne_nil

/-- Last vertex. -/
def last : Position d := P.vertices.getLast P.ne_nil

/-- The open interior: all vertices except the two ends. -/
def interior : List (Position d) := P.vertices.tail.dropLast

/-- The bonds (consecutive pairs) in path order. -/
def bonds : List (Position d × Position d) := P.vertices.zip P.vertices.tail

theorem mem_bonds_iff {s : Position d × Position d} :
    s ∈ P.bonds ↔ ∃ i, ∃ h : i + 1 < P.vertices.length,
      s = (P.vertices[i], P.vertices[i + 1]) :=
  mem_zip_tail_iff

theorem adjacent_of_mem_bonds {s : Position d × Position d} (hs : s ∈ P.bonds) :
    Adjacent s.1 s.2 := by
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  exact P.chain.getElem i hi

theorem mem_vertices_of_mem_bonds {s : Position d × Position d} (hs : s ∈ P.bonds) :
    s.1 ∈ P.vertices ∧ s.2 ∈ P.vertices := by
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem interior_subset : ∀ x ∈ P.interior, x ∈ P.vertices := fun _ hx =>
  ((List.dropLast_sublist _).trans (List.tail_sublist _)).subset hx

theorem head_not_mem_interior : P.head ∉ P.interior := by
  intro hx
  have hnd := P.nodup
  rw [← List.cons_head_tail P.ne_nil] at hnd
  exact (List.nodup_cons.mp hnd).1 ((List.dropLast_sublist _).subset hx)

theorem last_not_mem_interior : P.last ∉ P.interior := by
  intro hx
  have hnd := P.nodup
  rw [← List.dropLast_append_getLast P.ne_nil] at hnd
  have hx' : P.last ∈ P.vertices.dropLast := by
    have : P.interior = P.vertices.dropLast.tail := List.tail_dropLast.symm
    rw [this] at hx
    exact (List.tail_sublist _).subset hx
  exact (List.nodup_append.mp hnd).2.2 _ hx' _ (List.mem_singleton_self _) rfl

/-- Every vertex is the head, an interior vertex or the last vertex. -/
theorem mem_vertices_cases {x : Position d} (hx : x ∈ P.vertices) :
    x = P.head ∨ x ∈ P.interior ∨ x = P.last :=
  mem_cases_head_interior_last P.ne_nil hx

/-- A path with distinct ends is `head :: (interior ++ [last])`. -/
theorem vertices_eq_cons (hne : P.head ≠ P.last) :
    P.vertices = P.head :: (P.interior ++ [P.last]) :=
  eq_cons_dropLast_tail P.ne_nil hne

/-- Image of a path under an injective map preserving grid adjacency. -/
def map {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) : LatticePath d' where
  vertices := P.vertices.map f
  ne_nil := by simpa using P.ne_nil
  chain := (List.isChain_map f).mpr (P.chain.imp fun _ _ h => hadj _ _ h)
  nodup := P.nodup.map hf

theorem bonds_map {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) :
    (P.map f hf hadj).bonds = P.bonds.map (Prod.map f f) := by
  simp only [bonds, map]
  rw [← List.map_tail, List.zip_map]

theorem map_vertices {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) :
    (P.map f hf hadj).vertices = P.vertices.map f := rfl

/-- **The sufficient condition `a ≥ p+2`.**  In a path with at least three vertices every
bond has an endpoint in the open interior. -/
theorem bond_endpoint_mem_interior (h3 : 3 ≤ P.vertices.length)
    {s : Position d × Position d} (hs : s ∈ P.bonds) :
    s.1 ∈ P.interior ∨ s.2 ∈ P.interior := by
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  have hlen : P.interior.length = P.vertices.length - 2 := by
    simp only [interior, List.length_dropLast, List.length_tail]; omega
  rcases i with _ | k
  · right
    have h0 : 0 < P.interior.length := by omega
    have : P.interior[0] = P.vertices[0 + 1] := by simp [interior]
    rw [← this]
    exact List.getElem_mem _
  · left
    have hk : k < P.interior.length := by omega
    have : P.interior[k] = P.vertices[k + 1] := by simp [interior]
    rw [← this]
    exact List.getElem_mem _

end LatticePath

/-! ### Lattice rays -/

/-- **A position ray** (plan §7.2/§7.3): an injective `ℕ`-indexed sequence of lattice
positions with grid-adjacent consecutive terms. -/
structure LatticeRay (d : ℕ) where
  vertex : ℕ → Position d
  adjacent : ∀ n, Adjacent (vertex n) (vertex (n + 1))
  injective : Function.Injective vertex

/-- The finite prefix `vertex 0, …, vertex n` of a ray, as a position path. -/
def LatticeRay.prefixPath {d : ℕ} (r : LatticeRay d) (n : ℕ) : LatticePath d where
  vertices := (List.range (n + 1)).map r.vertex
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro m _
    exact r.adjacent m
  nodup := List.nodup_range.map r.injective

/-! ### Allowed graphs and the connector (GEO9) -/

/-- **An allowed vertex-and-edge graph** in the unit lattice: allowed vertices and allowed
edges, every allowed edge a grid edge between allowed vertices. -/
structure AllowedGraph (d : ℕ) where
  vertexSet : Set (Position d)
  graph : SimpleGraph (Position d)
  adj_adjacent : ∀ {p q}, graph.Adj p q → Adjacent p q
  adj_mem : ∀ {p q}, graph.Adj p q → p ∈ vertexSet

/-- Any two allowed vertices are joined by a walk along allowed edges. -/
def AllowedGraph.Connected {d : ℕ} (G : AllowedGraph d) : Prop :=
  ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet, G.graph.Reachable x y

/-- **GEO9 — simple connector avoiding the open arc** (plan §7.10
`simpleConnector_avoidsOpenArc`).  In a connected allowed graph, two allowed vertices `u`,
`v` are joined by a simple lattice path from `u` to `v` whose bonds are all allowed edges;
hence all its vertices are allowed and none lies on the open arc `A`, whose interior
vertices avoid the allowed vertices.  No cycle is claimed (see
`connector_arc_isSimpleCycle` for the separate cycle adapter). -/
theorem simpleConnector_avoidsOpenArc {d : ℕ} (G : AllowedGraph d) (hG : G.Connected)
    {u v : Position d} (hu : u ∈ G.vertexSet) (hv : v ∈ G.vertexSet) (A : LatticePath d)
    (hA : ∀ x ∈ A.interior, x ∉ G.vertexSet) :
    ∃ C : LatticePath d, C.head = u ∧ C.last = v ∧
      (∀ s ∈ C.bonds, G.graph.Adj s.1 s.2) ∧
      (∀ x ∈ C.vertices, x ∈ G.vertexSet) ∧
      (∀ x ∈ C.vertices, x ∉ A.interior) := by
  classical
  obtain ⟨w⟩ := hG u hu v hv
  let p : G.graph.Walk u v := (w.toPath : G.graph.Walk u v)
  have hpath : p.IsPath := (w.toPath).2
  have hchain : p.support.IsChain G.graph.Adj := p.isChain_adj_support
  let C : LatticePath d :=
    { vertices := p.support
      ne_nil := p.support_ne_nil
      chain := hchain.imp fun _ _ h => G.adj_adjacent h
      nodup := hpath.support_nodup }
  have hbonds : ∀ s ∈ C.bonds, G.graph.Adj s.1 s.2 := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := C.mem_bonds_iff.mp hs
    exact hchain.getElem i hi
  have hverts : ∀ x ∈ C.vertices, x ∈ G.vertexSet := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases i with _ | k
    · have h0 : C.vertices[0] = u := by
        rw [← List.head_eq_getElem C.ne_nil]
        exact p.head_support
      rw [h0]; exact hu
    · exact G.adj_mem (hchain.getElem k hi).symm
  refine ⟨C, p.head_support, p.getLast_support, hbonds, hverts, ?_⟩
  intro x hx hxA
  exact hA x hxA (hverts x hx)

/-- If no edge of the arc is an allowed edge, an allowed-edge connector shares no edge
with the arc (in either orientation). -/
theorem noCommonEdge_of_allowed {d : ℕ} (G : AllowedGraph d) (C A : LatticePath d)
    (hC : ∀ s ∈ C.bonds, G.graph.Adj s.1 s.2) (hA : ∀ s ∈ A.bonds, ¬G.graph.Adj s.1 s.2) :
    ∀ s ∈ C.bonds, s ∉ A.bonds ∧ s.swap ∉ A.bonds := by
  intro s hs
  refine ⟨fun h => hA s h (hC s hs), fun h => hA _ h ?_⟩
  exact (hC s hs).symm

/-- **The sufficient condition `a ≥ p+2`.**  A connector whose vertices avoid the open
interior of an arc with at least three vertices shares no edge with that arc. -/
theorem noCommonEdge_of_avoids_interior {d : ℕ} (C A : LatticePath d)
    (h3 : 3 ≤ A.vertices.length) (hC : ∀ x ∈ C.vertices, x ∉ A.interior) :
    ∀ s ∈ C.bonds, s ∉ A.bonds ∧ s.swap ∉ A.bonds := by
  intro s hs
  have h1 := (C.mem_vertices_of_mem_bonds hs).1
  have h2 := (C.mem_vertices_of_mem_bonds hs).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases A.bond_endpoint_mem_interior h3 h with h' | h'
    · exact hC _ h1 h'
    · exact hC _ h2 h'
  · rcases A.bond_endpoint_mem_interior h3 h with h' | h'
    · exact hC _ h2 h'
    · exact hC _ h1 h'

/-! ### The cycle adapter -/

/-- **A nondegenerate simple lattice cycle**, listed once around: at least three
vertices, none repeated, consecutive entries and the closing pair (last, first)
grid-adjacent. -/
structure IsSimpleCycle {d : ℕ} (L : List (Position d)) : Prop where
  three_le : 3 ≤ L.length
  nodup : L.Nodup
  closed_chain : (L ++ L.take 1).IsChain Adjacent

/-- **Cycle adapter** (GEO9 / C2.conn contract).  Let `C` be a lattice path from `u` to
`v ≠ u` and `A` a lattice path from `v` back to `u`.  If the open interiors are disjoint
and no edge of `C` is an edge of `A` (in either orientation), then `C` followed by the
interior of `A` is a nondegenerate simple cycle. -/
theorem connector_arc_isSimpleCycle {d : ℕ} (C A : LatticePath d) (hCA : C.last = A.head)
    (hAC : A.last = C.head) (hne : C.head ≠ C.last)
    (hint : ∀ x ∈ C.interior, x ∉ A.interior)
    (hedge : ∀ s ∈ C.bonds, s ∉ A.bonds ∧ s.swap ∉ A.bonds) :
    IsSimpleCycle (C.vertices ++ A.interior) := by
  have hneA : A.head ≠ A.last := by rw [← hCA, hAC]; exact fun h => hne h.symm
  have hCv := C.vertices_eq_cons hne
  have hAv := A.vertices_eq_cons hneA
  set c0 := C.head
  set cm := C.last
  set CI := C.interior
  set AI := A.interior
  rw [← hCA, hAC] at hAv
  have hAnd : (cm :: (AI ++ [c0])).Nodup := hAv ▸ A.nodup
  have hCnd : (c0 :: (CI ++ [cm])).Nodup := hCv ▸ C.nodup
  have hAch : (cm :: (AI ++ [c0])).IsChain Adjacent := hAv ▸ A.chain
  have hCch : (c0 :: (CI ++ [cm])).IsChain Adjacent := hCv ▸ C.chain
  have hc0AI : c0 ∉ AI := by
    intro h; exact (List.nodup_append.mp (List.nodup_cons.mp hAnd).2).2.2 _ h _
      (List.mem_singleton_self _) rfl
  have hcmAI : cm ∉ AI := by
    intro h; exact (List.nodup_cons.mp hAnd).1 (List.mem_append_left _ h)
  have hAInd : AI.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hAnd).2).1
  rw [hCv]
  refine ⟨?_, ?_, ?_⟩
  · -- length: only the doubly degenerate case `C = [c0, cm]`, `A = [cm, c0]` has length 2,
    -- and there the two single edges coincide.
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_contra hlt
    have hCI : CI = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hAI : AI = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : (c0, cm) ∈ C.bonds := by
      unfold LatticePath.bonds; rw [hCv, hCI]; simp
    have hb' : (cm, c0) ∈ A.bonds := by
      unfold LatticePath.bonds; rw [hAv, hAI]; simp
    exact (hedge _ hb).2 hb'
  · rw [List.nodup_append]
    refine ⟨hCnd, hAInd, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc0AI hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hint a ha hb
    · rw [List.mem_singleton.mp ha] at hb; exact hcmAI hb
  · have htake : (c0 :: (CI ++ [cm]) ++ AI).take 1 = [c0] := by simp
    rw [htake]
    have e1 : c0 :: (CI ++ [cm]) ++ AI ++ [c0] = (c0 :: CI) ++ [cm] ++ (AI ++ [c0]) := by simp
    rw [e1]
    refine List.IsChain.append_overlap ?_ ?_ (List.cons_ne_nil _ _)
    · simpa using hCch
    · simpa using hAch

/-- The planar cycle `L` as a closed microgrid walk at scale one (vertex `i` is the
`i`-th entry, and vertex `length` returns to the first). -/
def IsSimpleCycle.toClosedWalk {L : List (Position 2)} (hL : IsSimpleCycle L) :
    Planar.ClosedWalk where
  length := L.length
  vertex i := Planar.Point.ofPosition (((L ++ L.take 1)[i]?).getD 0)
  step i hi := by
    have hlen : (L ++ L.take 1).length = L.length + 1 := by
      have := hL.three_le; simp; omega
    have hi1 : i < (L ++ L.take 1).length := by omega
    have hi2 : i + 1 < (L ++ L.take 1).length := by omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
    simp only [Option.getD_some]
    exact Planar.unitStep_ofPosition_iff.mpr (hL.closed_chain.getElem i hi2)
  closed := by
    have h0 : 0 < L.length := by have := hL.three_le; omega
    have hA : L.length < (L ++ L.take 1).length := by simp; omega
    have hB : 0 < (L ++ L.take 1).length := by simp; omega
    rw [List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hB]
    simp only [Option.getD_some]
    rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left h0]
    simp

/-- The closed walk of a simple cycle is simple (GEO1/GEO2 `IsSimple`). -/
theorem IsSimpleCycle.toClosedWalk_isSimple {L : List (Position 2)} (hL : IsSimpleCycle L) :
    hL.toClosedWalk.IsSimple := by
  refine ⟨hL.three_le, ?_⟩
  intro i hi j hj hij
  have key : ∀ k (hk : k < L.length), hL.toClosedWalk.vertex k =
      Planar.Point.ofPosition L[k] := by
    intro k hk
    change Planar.Point.ofPosition (((L ++ L.take 1)[k]?).getD 0) = _
    have hk' : k < (L ++ L.take 1).length := by simp; omega
    rw [List.getElem?_eq_getElem hk']
    simp only [Option.getD_some]
    rw [List.getElem_append_left hk]
  have hi' : hL.toClosedWalk.length = L.length := rfl
  rw [hi'] at hi hj
  rw [key i hi, key j hj] at hij
  exact (hL.nodup.getElem_inj_iff).mp (Planar.Point.ofPosition_injective hij)

/-! ### Non-vacuity -/

section Examples

/-- Planar position with literal coordinates (examples only). -/
abbrev pos2 (a b : ℤ) : Position 2 := ![a, b]

private theorem adj_of (a b a' b' : ℤ) (e : Direction 2) (h0 : a' = a + e.step 0)
    (h1 : b' = b + e.step 1) : Adjacent (pos2 a b) (pos2 a' b') := by
  refine ⟨e, ?_⟩
  funext j
  fin_cases j
  · simp [Position.translate, h0, add_comm]
  · simp [Position.translate, h1, add_comm]

private theorem adj_e (a b : ℤ) : Adjacent (pos2 a b) (pos2 (a + 1) b) :=
  adj_of a b (a + 1) b ⟨0, .positive⟩ (by simp [Direction.step, AxisSign.coefficient])
    (by simp [Direction.step])

private theorem adj_n (a b : ℤ) : Adjacent (pos2 a b) (pos2 a (b + 1)) :=
  adj_of a b a (b + 1) ⟨1, .positive⟩ (by simp [Direction.step])
    (by simp [Direction.step, AxisSign.coefficient])

private theorem adj_w (a b : ℤ) : Adjacent (pos2 (a + 1) b) (pos2 a b) := (adj_e a b).symm

private theorem adj_s (a b : ℤ) : Adjacent (pos2 a (b + 1)) (pos2 a b) := (adj_n a b).symm

/-- The allowed edges of the example: the three-edge path
`(0,0) – (0,1) – (1,1) – (1,0)` (the bottom edge `(0,0) – (1,0)` is not allowed). -/
private def exEdges : List (Position 2 × Position 2) :=
  [(pos2 0 0, pos2 0 1), (pos2 0 1, pos2 1 1), (pos2 1 1, pos2 1 0)]

private def exGraph : SimpleGraph (Position 2) where
  Adj p q := (p, q) ∈ exEdges ∨ (q, p) ∈ exEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    rcases h with h | h <;>
      simp only [exEdges, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩

/-- The example allowed graph: vertices `(0,0), (0,1), (1,1), (1,0)` with the three edges
of `exEdges`. -/
def exampleAllowedGraph : AllowedGraph 2 where
  vertexSet := {pos2 0 0, pos2 0 1, pos2 1 1, pos2 1 0}
  graph := exGraph
  adj_adjacent := by
    intro p q h
    rcases h with h | h <;>
      simp only [exEdges, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_n 0 0
    · exact adj_e 0 1
    · exact adj_s 1 0
    · exact adj_s 0 0
    · exact adj_w 0 1
    · exact adj_n 1 0
  adj_mem := by
    intro p q h
    rcases h with h | h <;>
      simp only [exEdges, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem exampleAllowedGraph_connected : exampleAllowedGraph.Connected := by
  have e1 : exGraph.Adj (pos2 0 0) (pos2 0 1) := Or.inl (by simp [exEdges])
  have e2 : exGraph.Adj (pos2 0 1) (pos2 1 1) := Or.inl (by simp [exEdges])
  have e3 : exGraph.Adj (pos2 1 1) (pos2 1 0) := Or.inl (by simp [exEdges])
  have r : ∀ x ∈ exampleAllowedGraph.vertexSet, exGraph.Reachable (pos2 0 0) x := by
    intro x hx
    simp only [exampleAllowedGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact e1.reachable
    · exact e1.reachable.trans e2.reachable
    · exact (e1.reachable.trans e2.reachable).trans e3.reachable
  intro x hx y hy
  exact (r x hx).symm.trans (r y hy)

/-- The example arc `(0,0) → (0,-1) → (1,-1) → (1,0)`: its interior `(0,-1), (1,-1)`
avoids the allowed vertices (a first-contact arc with `a ≥ p+2`). -/
def exampleArc : LatticePath 2 where
  vertices := [pos2 0 0, pos2 0 (-1), pos2 1 (-1), pos2 1 0]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.IsChain.singleton _)))
    · simpa using adj_s 0 (-1)
    · simpa using adj_e 0 (-1)
    · simpa using adj_n 1 (-1)
  nodup := by decide

/-- **Non-vacuity of GEO9.**  The example allowed graph is connected, the example arc's
interior avoids it, and GEO9 yields a connector from `(1,0)` to `(0,0)`; with the arc
`(0,0) → … → (1,0)` it closes to a nondegenerate simple cycle (here `a ≥ p+2` supplies the
no-common-edge condition). -/
theorem example_geo9_connector :
    ∃ C : LatticePath 2, C.head = pos2 1 0 ∧ C.last = pos2 0 0 ∧
      (∀ s ∈ C.bonds, exampleAllowedGraph.graph.Adj s.1 s.2) ∧
      (∀ x ∈ C.vertices, x ∉ exampleArc.interior) ∧
      IsSimpleCycle (C.vertices ++ exampleArc.interior) := by
  have hA : ∀ x ∈ exampleArc.interior, x ∉ exampleAllowedGraph.vertexSet := by
    intro x hx
    have hI : exampleArc.interior = [pos2 0 (-1), pos2 1 (-1)] := rfl
    rw [hI] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    simp only [exampleAllowedGraph, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx with rfl | rfl <;> decide
  obtain ⟨C, hh, hl, hb, hv, hav⟩ := simpleConnector_avoidsOpenArc exampleAllowedGraph
    exampleAllowedGraph_connected (u := pos2 1 0) (v := pos2 0 0) (by simp [exampleAllowedGraph])
    (by simp [exampleAllowedGraph]) exampleArc hA
  refine ⟨C, hh, hl, hb, hav, ?_⟩
  have hAh : exampleArc.head = pos2 0 0 := rfl
  have hAl : exampleArc.last = pos2 1 0 := rfl
  refine connector_arc_isSimpleCycle C exampleArc (by rw [hl, hAh]) (by rw [hh, hAl])
    (by rw [hh, hl]; decide) (fun x hx => hav x (C.interior_subset x hx)) ?_
  exact noCommonEdge_of_avoids_interior C exampleArc (by decide) hav

/-- P's square, connector part: `(0,0) → (0,1) → (1,1) → (1,0)`. -/
def squareConnector : LatticePath 2 where
  vertices := [pos2 0 0, pos2 0 1, pos2 1 1, pos2 1 0]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.IsChain.singleton _)))
    · simpa using adj_n 0 0
    · simpa using adj_e 0 1
    · simpa using adj_s 1 0
  nodup := by decide

/-- P's square, arc part: the one-edge arc `(1,0) → (0,0)` (`a = p+1`). -/
def squareArc : LatticePath 2 where
  vertices := [pos2 1 0, pos2 0 0]
  ne_nil := by simp
  chain := List.IsChain.cons_cons (by simpa using adj_w 0 0) (List.IsChain.singleton _)
  nodup := by decide

/-- **`a ≥ p+2` is not necessary** (P's square, round 9/10).  The one-edge arc and the
three-edge connector have disjoint interiors and no common edge, and close to a
nondegenerate simple 4-cycle. -/
theorem example_square_cycle : IsSimpleCycle (squareConnector.vertices ++ squareArc.interior) :=
  connector_arc_isSimpleCycle squareConnector squareArc rfl rfl (by decide)
    (by
      intro x _ hx
      have hI : squareArc.interior = [] := rfl
      rw [hI] at hx
      exact List.not_mem_nil hx)
    (by
      intro s hs
      simp only [squareConnector, squareArc, LatticePath.bonds, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
      rcases hs with rfl | rfl | rfl <;> decide)

/-- **Without the edge condition no cycle is claimed.**  The one-edge connector
`(0,0) → (1,0)` and the one-edge arc `(1,0) → (0,0)` retrace one edge; their union has
two vertices and is no simple cycle. -/
theorem example_retrace_not_cycle :
    ¬IsSimpleCycle ([pos2 0 0, pos2 1 0] ++ squareArc.interior) := by
  intro h
  have := h.three_le
  have hI : squareArc.interior = [] := rfl
  rw [hI] at this
  simp at this

end Examples

end Geometry
end Tile
