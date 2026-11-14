/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Typed words, typed paths and typed rays

Plan §7.3 ("Typed finite path", "One-way infinite typed ray") and §7.10 row
`ATAM/Paths/Typed`.  A *node* is a lattice position together with an actual tile type.

* A `TypedWord` is a finite node list.  It may be empty: empty `take`/`drop` results are
  words, never paths.
* A `TypedPath` is a **nonempty** word whose positions are pairwise distinct and whose
  consecutive nodes are joined by the core oriented positive bond `PositiveRouteStep`
  (`Tile/ATAM/Replay.lean`), read from the earlier node (parent) to the later node (child).
* A `TypedRay` is an `ℕ`-indexed node sequence with injective positions and positive
  consecutive steps.  A ray is not a producible object by itself; a separate omega
  production (`Tile.ATAM.Paths.anchored_omegaRun`) is needed for that.

Inventory membership, avoidance of a configuration and anchoring are *not* part of these
objects; they are separate predicates (`Tile/ATAM/Paths/Anchored.lean`).

The positive step relation is the core one, so `PositiveLabeledPath` (the core replay
input) is exactly the chain condition on `parent :: tail`
(`Tile.ATAM.Paths.positiveLabeledPath_iff_isChain`).

## Exported declarations (plan §7.10 row `ATAM/Paths/Typed`)

* `Tile.ATAM.Paths.Node`, `Tile.ATAM.Paths.Node.translate` — typed node [PATH1].
* `Tile.ATAM.Paths.TypedWord`, `Tile.ATAM.Paths.TypedWord.positions`,
  `Tile.ATAM.Paths.TypedWord.translate`, `Tile.ATAM.Paths.TypedWord.SimplePositive`
  — possibly empty words and their (possibly empty) simple positive-bond condition [PATH1].
* `Tile.ATAM.Paths.TypedPath` (+ `.head`, `.last`, `.single`, `.translate`, `.take`,
  `.segment`, `.append` and their `_nodes`/`_head`/`_last` lemmas) — nonempty simple
  positive typed path and its operations [PATH1].
* `Tile.ATAM.Paths.TypedRay`, `Tile.ATAM.Paths.TypedRay.positionsInjective`,
  `Tile.ATAM.Paths.TypedRay.prefixPath`, `Tile.ATAM.Paths.TypedRay.prefixPath_nodes`
  — one-way infinite typed ray and its finite prefix restriction [PATH1].
* `Tile.ATAM.Paths.typedPath_operations` — translation, `take`/`drop`, exact append
  criterion and contiguous segments [PATH1].
* `Tile.ATAM.Paths.positiveLabeledPath_iff_isChain` — adapter to the core
  `PositiveLabeledPath` [PATH1].
* `Tile.ATAM.Paths.PositiveRouteStep.coord_le`, `Tile.ATAM.Paths.PositiveRouteStep.le_coord`
  — a positive step changes each coordinate by at most one [PATH6 input].
* `Tile.ATAM.Paths.TypedWord.exists_firstIndex` — generic first index satisfying a
  decidable position predicate [PATH6].
* `Tile.ATAM.Paths.firstHeight_prefix` — unique first index at height `h` along any axis,
  with all earlier nodes strictly below `h` [PATH6].
* `Tile.ATAM.Paths.TypedPath.take_subset`, `Tile.ATAM.Paths.TypedPath.take_head`,
  `Tile.ATAM.Paths.TypedPath.take_last` — the first-height prefix keeps the head and the
  node set, so inventory, typing and anchoring pass to it [PATH6].
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

/-- A typed node: a lattice position and an actual tile type. -/
abbrev Node (d : ℕ) (PortState : Type*) := Position d × TileType d PortState

/-- Translate the position of a node, keeping its tile type. -/
def Node.translate (v : Position d) (n : Node d PortState) : Node d PortState :=
  (Position.translate v n.1, n.2)

@[simp]
theorem Node.translate_fst (v : Position d) (n : Node d PortState) :
    (n.translate v).1 = Position.translate v n.1 := rfl

@[simp]
theorem Node.translate_snd (v : Position d) (n : Node d PortState) :
    (n.translate v).2 = n.2 := rfl

/-- A finite typed word.  It may be empty. -/
abbrev TypedWord (d : ℕ) (PortState : Type*) := List (Node d PortState)

namespace TypedWord

/-- The list of positions of a word. -/
def positions (w : TypedWord d PortState) : List (Position d) := w.map Prod.fst

/-- Translate every position of a word by one common vector. -/
def translate (v : Position d) (w : TypedWord d PortState) : TypedWord d PortState :=
  w.map (Node.translate v)

/-- A (possibly empty) word with pairwise distinct positions and an oriented positive
core bond from every node to its successor. -/
def SimplePositive (law : Model.InteractionLaw PortState) (w : TypedWord d PortState) :
    Prop :=
  (positions w).Nodup ∧ w.IsChain (PositiveRouteStep law)

end TypedWord

/-- A typed path: a nonempty word with distinct positions and positive consecutive core
route steps (plan §7.3; P r07 C2.0).  Inventory, avoidance and anchoring are separate. -/
structure TypedPath (d : ℕ) (law : Model.InteractionLaw PortState) where
  /-- The nodes, in path order. -/
  nodes : TypedWord d PortState
  /-- A path has at least one node. -/
  ne_nil : nodes ≠ []
  /-- Distinct positions and positive consecutive steps. -/
  simple : TypedWord.SimplePositive law nodes

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- First node. -/
def head (P : TypedPath d law) : Node d PortState := P.nodes.head P.ne_nil

/-- Last node. -/
def last (P : TypedPath d law) : Node d PortState := P.nodes.getLast P.ne_nil

theorem nodup (P : TypedPath d law) : (P.nodes.map Prod.fst).Nodup := P.simple.1

theorem chain (P : TypedPath d law) : P.nodes.IsChain (PositiveRouteStep law) :=
  P.simple.2

/-- The one-node path. -/
def single (n : Node d PortState) : TypedPath d law where
  nodes := [n]
  ne_nil := List.cons_ne_nil n []
  simple := ⟨by simp [TypedWord.positions], List.isChain_singleton n⟩

@[simp] theorem single_nodes (n : Node d PortState) :
    (single (law := law) n).nodes = [n] := rfl

@[simp] theorem single_head (n : Node d PortState) : (single (law := law) n).head = n := rfl

@[simp] theorem single_last (n : Node d PortState) : (single (law := law) n).last = n := rfl

end TypedPath

/-- A one-way infinite typed ray: injective positions and positive consecutive steps. -/
structure TypedRay (d : ℕ) (law : Model.InteractionLaw PortState) where
  /-- The `n`-th node. -/
  node : ℕ → Node d PortState
  /-- Positions are pairwise distinct. -/
  injective : Function.Injective fun n => (node n).1
  /-- Every node has an oriented positive bond to its successor. -/
  step : ∀ n, PositiveRouteStep law (node n) (node (n + 1))

/-! ## Basic word facts -/

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

@[simp] theorem positions_nil : positions ([] : TypedWord d PortState) = [] := rfl

@[simp] theorem positions_cons (n : Node d PortState) (w : TypedWord d PortState) :
    positions (n :: w) = n.1 :: positions w := rfl

@[simp] theorem positions_append (w₁ w₂ : TypedWord d PortState) :
    positions (w₁ ++ w₂) = positions w₁ ++ positions w₂ := by
  simp [positions]

theorem mem_positions {w : TypedWord d PortState} {p : Position d} :
    p ∈ positions w ↔ ∃ n ∈ w, n.1 = p := by
  simp [positions]

/-- Translation preserves simplicity and positive steps. -/
theorem SimplePositive.translate {w : TypedWord d PortState}
    (h : SimplePositive law w) (v : Position d) :
    SimplePositive law (w.translate v) := by
  refine ⟨?_, ?_⟩
  · have hmap : positions (w.translate v) = (positions w).map (Position.translate v) := by
      simp [positions, TypedWord.translate, Function.comp_def]
    rw [hmap]
    exact h.1.map (Position.translate_injective v)
  · unfold TypedWord.translate
    rw [List.isChain_map]
    exact h.2.imp fun a b hab => hab.translate v

theorem SimplePositive.take {w : TypedWord d PortState}
    (h : SimplePositive law w) (n : ℕ) : SimplePositive law (w.take n) := by
  refine ⟨?_, h.2.take n⟩
  have : positions (w.take n) = (positions w).take n := by simp [positions, List.map_take]
  rw [this]
  exact h.1.sublist (List.take_sublist n _)

theorem SimplePositive.drop {w : TypedWord d PortState}
    (h : SimplePositive law w) (n : ℕ) : SimplePositive law (w.drop n) := by
  refine ⟨?_, h.2.drop n⟩
  have : positions (w.drop n) = (positions w).drop n := by simp [positions, List.map_drop]
  rw [this]
  exact h.1.sublist (List.drop_sublist n _)

/-- Exact append criterion: two simple positive words concatenate to a simple positive
word iff their position sets are disjoint and the seam carries a positive step. -/
theorem simplePositive_append (w₁ w₂ : TypedWord d PortState) :
    SimplePositive law (w₁ ++ w₂) ↔
      SimplePositive law w₁ ∧ SimplePositive law w₂ ∧
        (∀ x ∈ positions w₁, ∀ y ∈ positions w₂, x ≠ y) ∧
          ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, PositiveRouteStep law x y := by
  unfold SimplePositive
  rw [positions_append, List.nodup_append, List.isChain_append]
  constructor
  · rintro ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩
    exact ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
  · rintro ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
    exact ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩

end TypedWord

/-! ## Operations on typed paths -/

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

theorem head_eq_getElem (P : TypedPath d law) :
    P.head = P.nodes[0]'(List.length_pos_iff.mpr P.ne_nil) := by
  unfold head
  rw [List.head_eq_getElem]

theorem head_mem (P : TypedPath d law) : P.head ∈ P.nodes := List.head_mem _

theorem last_mem (P : TypedPath d law) : P.last ∈ P.nodes := List.getLast_mem _

theorem nodes_length_pos (P : TypedPath d law) : 0 < P.nodes.length :=
  List.length_pos_iff.mpr P.ne_nil

/-- Translation of a typed path. -/
def translate (v : Position d) (P : TypedPath d law) : TypedPath d law where
  nodes := P.nodes.translate v
  ne_nil := by simpa [TypedWord.translate] using P.ne_nil
  simple := P.simple.translate v

@[simp] theorem translate_nodes (v : Position d) (P : TypedPath d law) :
    (P.translate v).nodes = P.nodes.map (Node.translate v) := rfl

/-- The prefix of the first `n` nodes, `0 < n`. -/
def take (P : TypedPath d law) (n : ℕ) (hn : 0 < n) : TypedPath d law where
  nodes := P.nodes.take n
  ne_nil := by
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact P.ne_nil h
  simple := P.simple.take n

@[simp] theorem take_nodes (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    (P.take n hn).nodes = P.nodes.take n := rfl

theorem take_subset (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ (P.take n hn).nodes, x ∈ P.nodes :=
  fun _ hx => List.mem_of_mem_take hx

theorem take_head (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    (P.take n hn).head = P.head := by
  rw [head_eq_getElem, head_eq_getElem]
  simp

theorem take_last (P : TypedPath d law) (n : ℕ) (hn : 0 < n) (hle : n ≤ P.nodes.length) :
    (P.take n hn).last = P.nodes[n - 1]'(by omega) := by
  unfold last
  rw [List.getLast_eq_getElem]
  simp [List.getElem_take, List.length_take, Nat.min_eq_left hle]

/-- The inclusive contiguous segment `P[a..b]`. -/
def segment (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b) (hb : b < P.nodes.length) :
    TypedPath d law where
  nodes := (P.nodes.drop a).take (b + 1 - a)
  ne_nil := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  simple := (P.simple.drop a).take _

@[simp] theorem segment_nodes (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b)
    (hb : b < P.nodes.length) :
    (P.segment a b hab hb).nodes = (P.nodes.drop a).take (b + 1 - a) := rfl

theorem segment_length (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b)
    (hb : b < P.nodes.length) :
    (P.segment a b hab hb).nodes.length = b + 1 - a := by
  simp only [segment_nodes, List.length_take, List.length_drop]
  omega

theorem segment_getElem? (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b)
    (hb : b < P.nodes.length) (i : ℕ) (hi : i < b + 1 - a) :
    (P.segment a b hab hb).nodes[i]? = P.nodes[a + i]? := by
  simp [segment_nodes, List.getElem?_take, hi, List.getElem?_drop]

/-- Append two paths with disjoint positions whose seam carries a positive step. -/
def append (P Q : TypedPath d law)
    (hdisj : ∀ x ∈ P.nodes.positions, ∀ y ∈ Q.nodes.positions, x ≠ y)
    (hseam : PositiveRouteStep law P.last Q.head) : TypedPath d law where
  nodes := P.nodes ++ Q.nodes
  ne_nil := by simp [P.ne_nil]
  simple := by
    rw [TypedWord.simplePositive_append]
    refine ⟨P.simple, Q.simple, hdisj, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_getLast P.ne_nil, Option.mem_some_iff] at hx
    rw [List.head?_eq_head Q.ne_nil, Option.mem_some_iff] at hy
    subst x y
    exact hseam

@[simp] theorem append_nodes (P Q : TypedPath d law) hdisj hseam :
    (P.append Q hdisj hseam).nodes = P.nodes ++ Q.nodes := rfl

theorem append_head (P Q : TypedPath d law) hdisj hseam :
    (P.append Q hdisj hseam).head = P.head := by
  unfold head
  simp only [append_nodes]
  exact List.head_append_of_ne_nil P.ne_nil

theorem append_last (P Q : TypedPath d law) hdisj hseam :
    (P.append Q hdisj hseam).last = Q.last := by
  unfold last
  have h1 := List.getLast?_eq_getLast (l := P.nodes ++ Q.nodes) (by simp [P.ne_nil])
  rw [List.getLast?_append, List.getLast?_eq_getLast Q.ne_nil] at h1
  simp only [Option.some_or, Option.some.injEq] at h1
  exact h1.symm

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

theorem positionsInjective (r : TypedRay d law) {m n : ℕ}
    (h : (r.node m).1 = (r.node n).1) : m = n := r.injective h

/-- Restriction of a ray to its first `n + 1` nodes. -/
def prefixPath (r : TypedRay d law) (n : ℕ) : TypedPath d law where
  nodes := (List.range (n + 1)).map r.node
  ne_nil := by simp
  simple := by
    refine ⟨?_, ?_⟩
    · have : TypedWord.positions ((List.range (n + 1)).map r.node) =
          (List.range (n + 1)).map (fun k => (r.node k).1) := by
        simp [TypedWord.positions, Function.comp_def]
      rw [this]
      exact (List.nodup_range).map r.injective
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.getElem_map, List.getElem_range]
      exact r.step i

@[simp] theorem prefixPath_nodes (r : TypedRay d law) (n : ℕ) :
    (r.prefixPath n).nodes = (List.range (n + 1)).map r.node := rfl

end TypedRay

/-! ## PATH1: the operations theorem -/

/-- **PATH1.** Typed-path operations.  (1) Translation preserves positive steps and
simplicity.  (2) `take` and `drop` of a simple positive word are simple positive words,
possibly empty.  (3) Exact append criterion: disjoint positions and a positive seam step.
(4) A nonempty contiguous inclusive subword `P[a..b]` of a typed path is a typed path,
with nodes `P[a], …, P[b]`. -/
theorem typedPath_operations (law : Model.InteractionLaw PortState) :
    (∀ (v : Position d) (w : TypedWord d PortState),
        TypedWord.SimplePositive law w →
          TypedWord.SimplePositive law (w.translate v)) ∧
      (∀ (w : TypedWord d PortState) (n : ℕ), TypedWord.SimplePositive law w →
          TypedWord.SimplePositive law (w.take n) ∧
            TypedWord.SimplePositive law (w.drop n)) ∧
        (∀ w₁ w₂ : TypedWord d PortState,
          TypedWord.SimplePositive law (w₁ ++ w₂) ↔
            TypedWord.SimplePositive law w₁ ∧ TypedWord.SimplePositive law w₂ ∧
              (∀ x ∈ w₁.positions, ∀ y ∈ w₂.positions, x ≠ y) ∧
                ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, PositiveRouteStep law x y) ∧
          (∀ (P : TypedPath d law) (a b : ℕ), a ≤ b → b < P.nodes.length →
            ∃ Q : TypedPath d law, Q.nodes = (P.nodes.drop a).take (b + 1 - a) ∧
              Q.nodes.length = b + 1 - a ∧
                ∀ i, i < b + 1 - a → Q.nodes[i]? = P.nodes[a + i]?) := by
  refine ⟨fun v w h => h.translate v, fun w n h => ⟨h.take n, h.drop n⟩,
    TypedWord.simplePositive_append, ?_⟩
  intro P a b hab hb
  exact ⟨P.segment a b hab hb, rfl, P.segment_length a b hab hb,
    fun i hi => P.segment_getElem? a b hab hb i hi⟩

/-- The core replay input `PositiveLabeledPath law parent tail` is exactly the chain
condition on `parent :: tail`. -/
theorem positiveLabeledPath_iff_isChain (law : Model.InteractionLaw PortState)
    (parent : Node d PortState) (tail : TypedWord d PortState) :
    PositiveLabeledPath law parent tail ↔
      (parent :: tail).IsChain (PositiveRouteStep law) := by
  induction tail generalizing parent with
  | nil =>
      exact ⟨fun _ => List.isChain_singleton parent, fun _ => .nil parent⟩
  | cons child rest ih =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        cases h with
        | cons hstep hrest => exact ⟨hstep, hrest⟩
      · rintro ⟨hstep, hrest⟩
        exact .cons hstep hrest

/-! ## PATH6: first index and first height -/

/-- A positive route step changes every coordinate by at most one (child side). -/
theorem PositiveRouteStep.coord_le {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : child.1 i ≤ parent.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : -1 ≤ e.step i := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- A positive route step changes every coordinate by at most one (parent side). -/
theorem PositiveRouteStep.le_coord {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : parent.1 i ≤ child.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- **PATH6 (generic part).** The first index of a word satisfying a decidable position
predicate: if some node satisfies it, there is an index `s` whose node satisfies it while
no earlier node does. -/
theorem TypedWord.exists_firstIndex (w : TypedWord d PortState)
    (q : Position d → Prop) [DecidablePred q] (h : ∃ n ∈ w, q n.1) :
    ∃ s, ∃ hs : s < w.length, q (w[s]).1 ∧
      ∀ k (hk : k < s), ¬ q (w[k]'(hk.trans hs)).1 := by
  have hlt : w.findIdx (fun n => decide (q n.1)) < w.length :=
    List.findIdx_lt_length_of_exists (by simpa using h)
  refine ⟨_, hlt, ?_, ?_⟩
  · simpa using List.findIdx_getElem (w := hlt)
  · intro k hk
    simpa using List.not_of_lt_findIdx hk

/-- **PATH6 (first height).** Let `P` be a typed path, `i` an axis (the height axis `1`
in the plane) and `h` an integer.  If the first node is strictly below `h` and some node
is at height `≥ h`, then there is a unique index `s > 0` such that `P[s]` has height
exactly `h` and every earlier node is strictly below `h`.  The prefix through `s` is
`P.take (s + 1)`, whose head and node set are those of `P`
(`TypedPath.take_head`, `TypedPath.take_subset`, `TypedPath.take_last`). -/
theorem firstHeight_prefix {law : Model.InteractionLaw PortState}
    (P : TypedPath d law) (i : Fin d) (h : ℤ) (hstart : P.head.1 i < h)
    (hreach : ∃ n ∈ P.nodes, h ≤ n.1 i) :
    ∃ s, ∃ hs : s < P.nodes.length, 0 < s ∧ (P.nodes[s]).1 i = h ∧
      (∀ k (hk : k < s), (P.nodes[k]'(hk.trans hs)).1 i < h) ∧
        ∀ s' (hs' : s' < P.nodes.length), (P.nodes[s']).1 i = h →
          (∀ k (hk : k < s'), (P.nodes[k]'(hk.trans hs')).1 i < h) → s' = s := by
  rcases TypedWord.exists_firstIndex P.nodes (fun p => h ≤ p i) hreach with
    ⟨s, hs, hsq, hbefore⟩
  have hbelow : ∀ k (hk : k < s), (P.nodes[k]'(hk.trans hs)).1 i < h := by
    intro k hk
    have := hbefore k hk
    omega
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      rw [TypedPath.head_eq_getElem] at hstart
      exact absurd hsq (by omega)
    · exact h0
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hstep := P.chain.getElem t hs
  have hprev := hbelow t (Nat.lt_succ_self t)
  have hle := PositiveRouteStep.coord_le hstep i
  have heq : (P.nodes[t + 1]).1 i = h := by omega
  refine ⟨t + 1, hs, hspos, heq, hbelow, ?_⟩
  intro s' hs' hs'eq hs'below
  rcases Nat.lt_trichotomy s' (t + 1) with hlt | heq' | hgt
  · have := hbelow s' hlt
    omega
  · exact heq'
  · have := hs'below (t + 1) hgt
    omega

/-! ## Non-vacuity: a planar vertical path crossing height one -/

namespace Example

/-- A one-port interaction law of strength one. -/
def unitLaw : Model.InteractionLaw Unit := ⟨fun _ _ => 1, fun _ _ => rfl⟩

/-- The unique tile type over `Unit` ports. -/
def unitTile : TileType 2 Unit := fun _ => ()

/-- The point `(0, k)`. -/
def col (k : ℤ) : Position 2 := ![0, k]

theorem col_step (k : ℤ) :
    PositiveRouteStep unitLaw (col k, unitTile) (col (k + 1), unitTile) := by
  refine ⟨⟨1, AxisSign.negative⟩, ?_, by simp [bondStrength, unitLaw]⟩
  funext j
  fin_cases j <;> simp [col, Position.translate, Direction.step, AxisSign.coefficient] <;> omega

/-- The vertical path `(0,0), (0,1), (0,2)`. -/
def vertical : TypedPath 2 unitLaw where
  nodes := [(col 0, unitTile), (col 1, unitTile), (col 2, unitTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, ?_⟩
    · simp [TypedWord.positions, col]
    · refine List.IsChain.cons_cons (col_step 0) (List.IsChain.cons_cons ?_
        (List.isChain_singleton _))
      simpa using col_step 1

/-- `firstHeight_prefix` applies to `vertical` at height `1` along axis `1`. -/
example : ∃ s, ∃ hs : s < vertical.nodes.length, 0 < s ∧ (vertical.nodes[s]).1 1 = 1 ∧
    (∀ k (hk : k < s), (vertical.nodes[k]'(hk.trans hs)).1 1 < 1) ∧
      ∀ s' (hs' : s' < vertical.nodes.length), (vertical.nodes[s']).1 1 = 1 →
        (∀ k (hk : k < s'), (vertical.nodes[k]'(hk.trans hs')).1 1 < 1) → s' = s :=
  firstHeight_prefix vertical 1 1 (by simp [TypedPath.head, vertical, col])
    ⟨(col 1, unitTile), by simp [vertical], by simp [col]⟩

end Example

end Paths
end ATAM
end Tile
