/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Typed
import Tile.Geometry.Planar.Turn
import Tile.Geometry.Planar.Visibility

/-!
# Typed priority of planar typed words (ORD1, P9.cmp)

Plan §7.2 row `ATAM/Paths/Priority`, §7.3 row "Turns and priority (ORD1)" and §7.10 row
`ATAM/Paths/Priority` (declarations `typedPriority_strictTotal` [ORD1],
`typedPriority_compose` [P9.cmp]; contract: *one fixed rank and child order; endpoint
proposals explicit; no membership*).  Paper source: MW17 Def. 2.6/2.7 (right priority, type
tie-break by a canonical tile order), F r01 §3.9 ORD1, D r07 D3 (fixed trie code, ACCEPT on
the non-prefix domain), P r07 C1.4 (rank fixed once on the inventory; type-only first
differences at indices 0 and 1 by rank), P r02 E4 / F r07 D.6 (P9.cmp three cases), D r08 C2
(one trie-child order, iterated three-word comparison, membership not an output).

Mathematics.  Fix a sign `ε` and **one** `TileRank`: an inventory `T` of tile types and a
rank `T → ℕ` injective on `T` (fixed once per system; MW17 Def. 2.7(b) gives priority to the
**smaller** rank, as in F r01 and D r05x).  For typed words `A`, `B` and an index `k`,
`PriorityAt ε R k A B` says that `A` and `B` agree before `k`, both have a node at `k`, and
the node of `B` beats the node of `A` there (`NodeBeats`):

* **geometric turn**: `k ≥ 2`, and from the common incoming edge `A_{k-2} → A_{k-1}` the
  continuation to `pos B_k` is strictly more `ε`-priority than the one to `pos A_k` in the
  fixed signed outgoing order of `Geometry/Planar/Turn` (`TurnBeats`); or
* **type-only**: `pos A_k = pos B_k` and `rank B_k < rank A_k` (any index, including 0, 1).

`TypedPriority ε R A B` (`B` has strictly more `ε`-priority than `A`) is `∃ k, PriorityAt`.
The child order at every trie node is the same fixed one (turn rank, then tile rank).

* **ORD1** (`typedPriority_strictTotal`): `TypedPriority` is irreflexive and transitive on
  all words, and trichotomous on every `PriorityDomain`: words of length `≥ 2` with
  distinct positions, grid-adjacent consecutive positions, tiles in the inventory, the same
  first two positions, and no member a proper prefix of another.  (Successful paths supply
  this domain; the prefix rule is not part of ORD1.)
* **P9.cmp** (`typedPriority_compose`): if `B` beats `T` at its first difference `β` and
  `V` beats `B` at `α`, then `V` beats `T` at `min α β`; at `α = β` the three nodes are
  compared in the one fixed child order.  `typedPriority_compose_cases` records which
  comparison decides each case (`α < β`: `V`'s against `B = T`; `β < α`: `B`'s, inherited
  by `V`; `α = β`: transitivity at the common vertex).  A rank difference stays a rank
  difference; it is never called a turn.  No candidate-set membership is concluded.
* **Endpoint proposals** (`EndpointPriority`): a comparison against a reference word `A`
  at its end uses an explicitly supplied proposed successor `z`, as the ordinary priority of
  `A ++ [z]`; for `B` extending `A` it is the node comparison of `B_{|A|}` against `z`
  (`endpointPriority_iff_of_prefix`).
* **Locality** (`priorityAt_take_locality`, `typedPriority_take_locality`, controller
  addition for the MRW20 height-first selector): the comparison of two words first differing
  at `k` depends only on their `take (k + 1)`.

## Exported declarations (plan §7.10 row `ATAM/Paths/Priority`)

* `Tile.ATAM.Paths.TileRank` — the one fixed injective inventory rank [ORD1].
* `Tile.ATAM.Paths.TurnBeats`, `Tile.ATAM.Paths.TurnBeats.irrefl`,
  `Tile.ATAM.Paths.TurnBeats.ne`, `Tile.ATAM.Paths.TurnBeats.trans`,
  `Tile.ATAM.Paths.TurnBeats.trichotomous` — positional turn comparison at an explicit
  incoming edge, via `Geometry.Planar.outgoingTurnOrder` [ORD1 positional].
* `Tile.ATAM.Paths.incomingEdge`, `Tile.ATAM.Paths.incomingEdge_congr`,
  `Tile.ATAM.Paths.incomingEdge_eq` — the common incoming edge at index `k` [ORD1].
* `Tile.ATAM.Paths.NodeBeats`, `Tile.ATAM.Paths.NodeBeats.irrefl`,
  `Tile.ATAM.Paths.NodeBeats.trans` — the fixed trie-child order [ORD1].
* `Tile.ATAM.Paths.PriorityAt`, `Tile.ATAM.Paths.TypedPriority`,
  `Tile.ATAM.Paths.PriorityAt.irrefl`, `Tile.ATAM.Paths.PriorityAt.ne` — priority at a
  first difference [ORD1].
* `Tile.ATAM.Paths.PriorityDomain`, `Tile.ATAM.Paths.exists_firstDiff` — the non-prefix
  comparison domain [ORD1].
* `Tile.ATAM.Paths.typedPriority_strictTotal` — **ORD1**.
* `Tile.ATAM.Paths.typedPriority_compose`, `Tile.ATAM.Paths.typedPriority_compose_cases`,
  `Tile.ATAM.Paths.typedPriority_trans` — **P9.cmp**.
* `Tile.ATAM.Paths.EndpointPriority`, `Tile.ATAM.Paths.endpointPriority_iff_of_prefix` —
  explicit endpoint proposals.
* `Tile.ATAM.Paths.priorityAt_take_locality`, `Tile.ATAM.Paths.typedPriority_iff_priorityAt`,
  `Tile.ATAM.Paths.typedPriority_take_locality` — first-difference locality (controller
  addition, MRW20 selector input).
* `Tile.ATAM.Paths.TypedPath.adjacent_chain`, `Tile.ATAM.Paths.PriorityDomain.of_typedPaths`
  — adapter from families of typed paths [ORD1].
* Supporting: `Tile.ATAM.Paths.getElem?_eq_of_take_eq`, `Tile.ATAM.Paths.take_eq_of_take_eq`.
* Non-vacuity (`Tile.ATAM.Paths.PriorityExample`): `tT`, `tF`, `adj_pos2`, `heading_pos2`,
  `exampleRank`, `wLeft`, `wStraight`,
  `wRight`, `wType`, `exampleFamily`, `exampleFamily_domain`, `example_priority` — left <
  straight < right turns after an east edge (`ε = positive`), their composition at index 2,
  and a type-only difference at index 1 decided by rank, on an explicit domain.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry Geometry.Planar

variable {PortState : Type*}

/-! ### The fixed rank and the positional turn comparison -/

/-- **The one fixed tile rank** (plan Q8, P r07 C1.4): an inventory and a rank of tile
types into `ℕ`, injective on the inventory.  Smaller rank = more priority (MW17 Def. 2.7(b)). -/
structure TileRank (PortState : Type*) where
  /-- The inventory on which the rank is injective. -/
  inventory : Set (TileType 2 PortState)
  /-- The rank. -/
  rank : TileType 2 PortState → ℕ
  /-- Injectivity on the inventory. -/
  injOn : Set.InjOn rank inventory

/-- After the explicit edge `u → x`, the continuation `x → z` is strictly more `ε`-priority
than `x → y` (both nonbacktracking), in the fixed order of `Geometry/Planar/Turn`. -/
def TurnBeats (ε : AxisSign) (u x y z : Position 2) : Prop :=
  ∃ (hux : Adjacent u x) (hxy : Adjacent x y) (hxz : Adjacent x z),
    outgoingTurnOrder ε hux hxy hxz

namespace TurnBeats

theorem irrefl (ε : AxisSign) (u x y : Position 2) : ¬TurnBeats ε u x y y := by
  rintro ⟨hux, hxy, hxy', h⟩
  unfold outgoingTurnOrder at h
  exact signedOutgoingOrder_irrefl ε _ _ h

theorem ne {ε : AxisSign} {u x y z : Position 2} (h : TurnBeats ε u x y z) : y ≠ z := by
  rintro rfl
  exact irrefl ε u x y h

theorem trans {ε : AxisSign} {u x y z w : Position 2} (h1 : TurnBeats ε u x y z)
    (h2 : TurnBeats ε u x z w) : TurnBeats ε u x y w := by
  obtain ⟨hux, hxy, hxz, h1⟩ := h1
  obtain ⟨hux', hxz', hxw, h2⟩ := h2
  unfold outgoingTurnOrder at h1 h2
  exact ⟨hux, hxy, hxw, signedOutgoingOrder_trans h1 h2⟩

/-- Two distinct nonbacktracking continuations are comparable. -/
theorem trichotomous (ε : AxisSign) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z) (hyu : y ≠ u) (hzu : z ≠ u) (hyz : y ≠ z) :
    TurnBeats ε u x y z ∨ TurnBeats ε u x z y := by
  have hy : incomingHeading hxy ≠ (incomingHeading hux).opposite :=
    (translate_ne_predecessor_iff hux _).mp (by rw [← incomingHeading_spec hxy]; exact hyu)
  have hz : incomingHeading hxz ≠ (incomingHeading hux).opposite :=
    (translate_ne_predecessor_iff hux _).mp (by rw [← incomingHeading_spec hxz]; exact hzu)
  have hne : incomingHeading hxy ≠ incomingHeading hxz := by
    intro h
    apply hyz
    calc y = Position.translate (incomingHeading hxy).step x := incomingHeading_spec hxy
      _ = Position.translate (incomingHeading hxz).step x := by rw [h]
      _ = z := (incomingHeading_spec hxz).symm
  rcases signedOutgoingOrder_trichotomous ε hy hz hne with h | h
  · exact Or.inl ⟨hux, hxy, hxz, h⟩
  · exact Or.inr ⟨hux, hxz, hxy, h⟩

end TurnBeats

/-! ### List helpers -/

theorem getElem?_eq_of_take_eq {α : Type*} {A B : List α} {k m : ℕ}
    (h : A.take k = B.take k) (hm : m < k) : A[m]? = B[m]? := by
  have := congrArg (fun l => l[m]?) h
  simpa [List.getElem?_take, hm] using this

theorem take_eq_of_take_eq {α : Type*} {A B : List α} {k m : ℕ}
    (h : A.take k = B.take k) (hm : m ≤ k) : A.take m = B.take m := by
  have := congrArg (List.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using this

/-! ### The trie-child order -/

/-- The incoming edge `pos A_{k-2} → pos A_{k-1}` at index `k` (none for `k < 2`). -/
def incomingEdge (A : TypedWord 2 PortState) (k : ℕ) : Option (Position 2 × Position 2) :=
  if 2 ≤ k then (A[k - 2]?).bind fun u => (A[k - 1]?).map fun x => (u.1, x.1) else none

theorem incomingEdge_congr {A B : TypedWord 2 PortState} {k : ℕ} (h : A.take k = B.take k) :
    incomingEdge A k = incomingEdge B k := by
  unfold incomingEdge
  split_ifs with hk
  · rw [getElem?_eq_of_take_eq h (by omega), getElem?_eq_of_take_eq h (by omega)]
  · rfl

theorem incomingEdge_eq {A : TypedWord 2 PortState} {m : ℕ} (hlen : m + 2 ≤ A.length) :
    incomingEdge A (m + 2) = some ((A[m]'(by omega)).1, (A[m + 1]'(by omega)).1) := by
  unfold incomingEdge
  rw [if_pos (by omega), show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    List.getElem?_eq_getElem (show m < A.length by omega),
    List.getElem?_eq_getElem (show m + 1 < A.length by omega)]
  rfl

variable (ε : AxisSign) (R : TileRank PortState)

/-- **The fixed trie-child order** at one node: with incoming edge `e`, the node `b` beats
the node `a` by a geometric turn, or at the same position by the smaller tile rank. -/
def NodeBeats (e : Option (Position 2 × Position 2)) (a b : Node 2 PortState) : Prop :=
  (∃ u x, e = some (u, x) ∧ TurnBeats ε u x a.1 b.1) ∨ (a.1 = b.1 ∧ R.rank b.2 < R.rank a.2)

variable {ε R}

theorem NodeBeats.irrefl (e : Option (Position 2 × Position 2)) (a : Node 2 PortState) :
    ¬NodeBeats ε R e a a := by
  rintro (⟨u, x, -, h⟩ | ⟨-, h⟩)
  · exact TurnBeats.irrefl ε u x a.1 h
  · exact lt_irrefl _ h

theorem NodeBeats.trans {e : Option (Position 2 × Position 2)} {a b c : Node 2 PortState}
    (h1 : NodeBeats ε R e a b) (h2 : NodeBeats ε R e b c) : NodeBeats ε R e a c := by
  rcases h1 with ⟨u, x, he, h1⟩ | ⟨hab, h1⟩ <;> rcases h2 with ⟨u', x', he', h2⟩ | ⟨hbc, h2⟩
  · obtain ⟨rfl, rfl⟩ : u = u' ∧ x = x' := by simpa using he.symm.trans he'
    exact Or.inl ⟨u, x, he, h1.trans h2⟩
  · exact Or.inl ⟨u, x, he, by rw [← hbc]; exact h1⟩
  · exact Or.inl ⟨u', x', he', by rw [hab]; exact h2⟩
  · exact Or.inr ⟨hab.trans hbc, h2.trans h1⟩

variable (ε R)

/-- **Priority decided at index `k`**: `A` and `B` agree before `k`, and the node of `B` at
`k` beats the node of `A` in the fixed trie-child order. -/
def PriorityAt (k : ℕ) (A B : TypedWord 2 PortState) : Prop :=
  A.take k = B.take k ∧
    ∃ a b, A[k]? = some a ∧ B[k]? = some b ∧ NodeBeats ε R (incomingEdge A k) a b

/-- **Typed priority** (ORD1): `B` has strictly more `ε`-priority than `A`. -/
def TypedPriority (A B : TypedWord 2 PortState) : Prop := ∃ k, PriorityAt ε R k A B

variable {ε R}

theorem PriorityAt.irrefl (k : ℕ) (A : TypedWord 2 PortState) : ¬PriorityAt ε R k A A := by
  rintro ⟨-, a, b, ha, hb, h⟩
  rw [ha] at hb
  cases hb
  exact NodeBeats.irrefl _ _ h

/-- At the deciding index the two nodes differ. -/
theorem PriorityAt.ne {k : ℕ} {A B : TypedWord 2 PortState} (h : PriorityAt ε R k A B) :
    A[k]? ≠ B[k]? := by
  obtain ⟨-, a, b, ha, hb, h⟩ := h
  rw [ha, hb]
  intro hab
  cases hab
  exact NodeBeats.irrefl _ _ h

/-! ### P9.cmp: composition of first differences -/

/-- **P9.cmp** (P r02 E4, F r07 D.6, D r08 C2).  If `B` beats `T` at `β` and `V` beats `B`
at `α`, then `V` beats `T` at `min α β`.  Every word is an actual word; successors at the
compared indices are its own nodes (an endpoint proposal enters as `A ++ [z]`). -/
theorem typedPriority_compose {T B V : TypedWord 2 PortState} {α β : ℕ}
    (hTB : PriorityAt ε R β T B) (hBV : PriorityAt ε R α B V) :
    PriorityAt ε R (min α β) T V := by
  obtain ⟨hTBt, t, b, ht, hb, hTB⟩ := hTB
  obtain ⟨hBVt, b', v, hb', hv, hBV⟩ := hBV
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have htake : T.take α = B.take α := take_eq_of_take_eq hTBt hlt.le
    refine ⟨htake.trans hBVt, b', v, ?_, hv, ?_⟩
    · rw [getElem?_eq_of_take_eq hTBt hlt]; exact hb'
    · rw [incomingEdge_congr htake]; exact hBV
  · rw [min_self]
    rw [hb] at hb'
    cases hb'
    refine ⟨hTBt.trans hBVt, t, v, ht, hv, ?_⟩
    rw [incomingEdge_congr hTBt] at hTB ⊢
    exact hTB.trans hBV
  · rw [min_eq_right hgt.le]
    have htake : B.take β = V.take β := take_eq_of_take_eq hBVt hgt.le
    refine ⟨hTBt.trans htake, t, b, ht, ?_, hTB⟩
    rw [← getElem?_eq_of_take_eq hBVt hgt]; exact hb

/-- **P9.cmp, case description.**  The deciding comparison at `min α β`: for `α < β` it is
`V`'s node against `B`'s (`= T`'s) node at `α`; for `β < α` it is `B`'s node (`= V`'s)
against `T`'s at `β`; for `α = β` the three nodes at the common vertex in the fixed order. -/
theorem typedPriority_compose_cases {T B V : TypedWord 2 PortState} {α β : ℕ}
    (hTB : PriorityAt ε R β T B) (hBV : PriorityAt ε R α B V) :
    (α < β → T[α]? = B[α]?) ∧ (β < α → V[β]? = B[β]?) ∧
      PriorityAt ε R (min α β) T V :=
  ⟨fun h => getElem?_eq_of_take_eq hTB.1 h, fun h => (getElem?_eq_of_take_eq hBV.1 h).symm,
    typedPriority_compose hTB hBV⟩

theorem typedPriority_trans {A B C : TypedWord 2 PortState} (h1 : TypedPriority ε R A B)
    (h2 : TypedPriority ε R B C) : TypedPriority ε R A C := by
  obtain ⟨β, h1⟩ := h1
  obtain ⟨α, h2⟩ := h2
  exact ⟨_, typedPriority_compose h1 h2⟩

/-! ### Locality (controller addition: MRW20 height-first selector input) -/

/-- The comparison at `k` only reads `take (k + 1)` of both words. -/
theorem priorityAt_take_locality {k : ℕ} {A A' B B' : TypedWord 2 PortState}
    (hA : A.take (k + 1) = A'.take (k + 1)) (hB : B.take (k + 1) = B'.take (k + 1)) :
    PriorityAt ε R k A B ↔ PriorityAt ε R k A' B' := by
  have hA1 : A.take k = A'.take k := take_eq_of_take_eq hA (by omega)
  have hB1 : B.take k = B'.take k := take_eq_of_take_eq hB (by omega)
  have hA2 : A[k]? = A'[k]? := getElem?_eq_of_take_eq hA (by omega)
  have hB2 : B[k]? = B'[k]? := getElem?_eq_of_take_eq hB (by omega)
  unfold PriorityAt
  rw [hA1, hB1, hA2, hB2, incomingEdge_congr hA1]

/-- For two words that first differ at `k`, typed priority is the comparison at `k`. -/
theorem typedPriority_iff_priorityAt {k : ℕ} {A B : TypedWord 2 PortState}
    (htake : A.take k = B.take k) (hdiff : A[k]? ≠ B[k]?) :
    TypedPriority ε R A B ↔ PriorityAt ε R k A B := by
  refine ⟨fun ⟨k', h⟩ => ?_, fun h => ⟨k, h⟩⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exact absurd (getElem?_eq_of_take_eq htake hlt) h.ne
  · exact h
  · exact absurd (getElem?_eq_of_take_eq h.1 hgt) hdiff

/-- **Locality of typed priority.**  If `A, B` first differ at `k`, and `A', B'` agree with
them through index `k`, the comparisons agree. -/
theorem typedPriority_take_locality {k : ℕ} {A A' B B' : TypedWord 2 PortState}
    (htake : A.take k = B.take k) (hdiff : A[k]? ≠ B[k]?)
    (hA : A.take (k + 1) = A'.take (k + 1)) (hB : B.take (k + 1) = B'.take (k + 1)) :
    TypedPriority ε R A B ↔ TypedPriority ε R A' B' := by
  have h1 : A'.take k = B'.take k := by
    rw [← take_eq_of_take_eq hA (Nat.le_succ k), ← take_eq_of_take_eq hB (Nat.le_succ k)]
    exact htake
  have h2 : A'[k]? ≠ B'[k]? := by
    rw [← getElem?_eq_of_take_eq hA (Nat.lt_succ_self k),
      ← getElem?_eq_of_take_eq hB (Nat.lt_succ_self k)]
    exact hdiff
  rw [typedPriority_iff_priorityAt htake hdiff, typedPriority_iff_priorityAt h1 h2]
  exact priorityAt_take_locality hA hB

/-! ### Endpoint proposals -/

variable (ε R) in
/-- **Endpoint comparison with an explicit proposed successor** `z` of the reference `A`:
`B` beats the reference extended by `z`. -/
def EndpointPriority (A : TypedWord 2 PortState) (z : Node 2 PortState)
    (B : TypedWord 2 PortState) : Prop :=
  TypedPriority ε R (A ++ [z]) B

/-- For `B` extending `A`, the endpoint comparison is the node comparison of `B_{|A|}`
against the proposed successor `z`. -/
theorem endpointPriority_iff_of_prefix {A B : TypedWord 2 PortState} {z : Node 2 PortState}
    (hAB : A <+: B) :
    EndpointPriority ε R A z B ↔
      ∃ b, B[A.length]? = some b ∧ NodeBeats ε R (incomingEdge (A ++ [z]) A.length) z b := by
  obtain ⟨C, rfl⟩ := hAB
  have htake : (A ++ [z]).take A.length = (A ++ C).take A.length := by simp
  constructor
  · rintro ⟨k, hk⟩
    rcases lt_trichotomy k A.length with hlt | rfl | hgt
    · exfalso
      apply hk.ne
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · obtain ⟨-, a, b, ha, hb, h⟩ := hk
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at ha
      have ha' : z = a := by simpa using ha
      subst ha'
      exact ⟨b, hb, h⟩
    · exfalso
      obtain ⟨-, a, b, ha, -, -⟩ := hk
      rw [List.getElem?_eq_none (show (A ++ [z]).length ≤ k by simp; omega)] at ha
      cases ha
  · rintro ⟨b, hb, h⟩
    refine ⟨A.length, htake, z, b, ?_, hb, h⟩
    simp

/-! ### ORD1: the comparison domain and strict totality -/

/-- **The ORD1 comparison domain** (P r07 C1.4, D r07 D3): words of length at least two with
distinct, grid-adjacent consecutive positions, inventory tiles, common first two
positions, and no member a proper prefix of another. -/
structure PriorityDomain (R : TileRank PortState) (F : Set (TypedWord 2 PortState)) :
    Prop where
  two_le : ∀ A ∈ F, 2 ≤ A.length
  nodup : ∀ A ∈ F, (A.map Prod.fst).Nodup
  adjacent : ∀ A ∈ F, A.IsChain (fun m n => Adjacent m.1 n.1)
  inventory : ∀ A ∈ F, ∀ n ∈ A, n.2 ∈ R.inventory
  firstTwo : ∀ A ∈ F, ∀ B ∈ F, (A.map Prod.fst).take 2 = (B.map Prod.fst).take 2
  nonPrefix : ∀ A ∈ F, ∀ B ∈ F, A <+: B → A = B

/-- Two words neither of which is a prefix of the other first differ at some index. -/
theorem exists_firstDiff {α : Type*} :
    ∀ (A B : List α), ¬A <+: B → ¬B <+: A →
      ∃ k, A.take k = B.take k ∧ ∃ a b, A[k]? = some a ∧ B[k]? = some b ∧ a ≠ b
  | [], _, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | a :: A, b :: B, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨k, hk, a', b', ha, hb, hne⟩ :=
        exists_firstDiff A B (fun h => h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      exact ⟨k + 1, by simp [hk], a', b', by simpa using ha, by simpa using hb, hne⟩
    · exact ⟨0, rfl, a, b, rfl, rfl, hab⟩

/-- **ORD1** (plan §7.10 `typedPriority_strictTotal`).  With one fixed rank and the fixed
signed child order, typed priority is irreflexive and transitive, and on every
`PriorityDomain` any two distinct members are comparable. -/
theorem typedPriority_strictTotal (ε : AxisSign) (R : TileRank PortState)
    {F : Set (TypedWord 2 PortState)} (hF : PriorityDomain R F) :
    (∀ A, ¬TypedPriority ε R A A) ∧
      (∀ A B C, TypedPriority ε R A B → TypedPriority ε R B C → TypedPriority ε R A C) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → TypedPriority ε R A B ∨ TypedPriority ε R B A) := by
  refine ⟨fun A ⟨k, h⟩ => PriorityAt.irrefl k A h, fun _ _ _ => typedPriority_trans, ?_⟩
  intro A hA B hB hAB
  obtain ⟨k, htake, a, b, ha, hb, hne⟩ := exists_firstDiff A B
    (fun h => hAB (hF.nonPrefix A hA B hB h))
    (fun h => hAB (hF.nonPrefix B hB A hA h).symm)
  obtain ⟨hkA, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hkB, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  by_cases hpos : A[k].1 = B[k].1
  · -- type-only difference: decided by the fixed rank
    have htype : A[k].2 ≠ B[k].2 := fun h => hne (Prod.ext hpos h)
    have hrank : R.rank A[k].2 ≠ R.rank B[k].2 := fun h =>
      htype (R.injOn (hF.inventory A hA _ (List.getElem_mem _))
        (hF.inventory B hB _ (List.getElem_mem _)) h)
    rcases lt_or_gt_of_ne hrank with h | h
    · exact Or.inr ⟨k, htake.symm, B[k], A[k], hb, ha, Or.inr ⟨hpos.symm, h⟩⟩
    · exact Or.inl ⟨k, htake, A[k], B[k], ha, hb, Or.inr ⟨hpos, h⟩⟩
  · -- positional difference: `k ≥ 2`, decided by the turn order
    have hk2 : 2 ≤ k := by
      by_contra hk
      apply hpos
      have h := getElem?_eq_of_take_eq (hF.firstTwo A hA B hB) (show k < 2 by omega)
      simp [List.getElem?_map, ha, hb] at h
      exact h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have eu : A[m]'(by omega) = B[m]'(by omega) := by
      have h := getElem?_eq_of_take_eq htake (show m < m + 2 by omega)
      rw [List.getElem?_eq_getElem (show m < A.length by omega),
        List.getElem?_eq_getElem (show m < B.length by omega)] at h
      exact Option.some.inj h
    have ex : A[m + 1]'(by omega) = B[m + 1]'(by omega) := by
      have h := getElem?_eq_of_take_eq htake (show m + 1 < m + 2 by omega)
      rw [List.getElem?_eq_getElem (show m + 1 < A.length by omega),
        List.getElem?_eq_getElem (show m + 1 < B.length by omega)] at h
      exact Option.some.inj h
    have hux : Adjacent (A[m]'(by omega)).1 (A[m + 1]'(by omega)).1 :=
      (hF.adjacent A hA).getElem m (by omega)
    have hxa : Adjacent (A[m + 1]'(by omega)).1 A[m + 2].1 :=
      (hF.adjacent A hA).getElem (m + 1) (by omega)
    have hxb : Adjacent (A[m + 1]'(by omega)).1 B[m + 2].1 := by
      have h : Adjacent (B[m + 1]'(by omega)).1 B[m + 2].1 :=
        (hF.adjacent B hB).getElem (m + 1) (by omega)
      rw [congrArg Prod.fst ex]
      exact h
    have hau : A[m + 2].1 ≠ (A[m]'(by omega)).1 := by
      intro h
      have := (hF.nodup A hA).getElem_inj_iff.mp
        (show (A.map Prod.fst)[m + 2]'(by simp; omega) =
          (A.map Prod.fst)[m]'(by simp; omega) by simpa using h)
      omega
    have hbu : B[m + 2].1 ≠ (A[m]'(by omega)).1 := by
      intro h
      have h' : B[m + 2].1 = (B[m]'(by omega)).1 := h.trans (congrArg Prod.fst eu)
      have := (hF.nodup B hB).getElem_inj_iff.mp
        (show (B.map Prod.fst)[m + 2]'(by simp; omega) =
          (B.map Prod.fst)[m]'(by simp; omega) by simpa using h')
      omega
    have hedge := incomingEdge_eq (A := A) (m := m) hkA.le
    rcases TurnBeats.trichotomous ε hux hxa hxb hau hbu hpos with h | h
    · exact Or.inl ⟨m + 2, htake, A[m + 2], B[m + 2], ha, hb, Or.inl ⟨_, _, hedge, h⟩⟩
    · exact Or.inr ⟨m + 2, htake.symm, B[m + 2], A[m + 2], hb, ha,
        Or.inl ⟨_, _, (incomingEdge_congr htake).symm.trans hedge, h⟩⟩

/-! ### Adapter from typed paths -/

/-- Consecutive positions of a typed path are grid-adjacent. -/
theorem TypedPath.adjacent_chain {law : Model.InteractionLaw PortState}
    (P : TypedPath 2 law) : P.nodes.IsChain (fun m n => Adjacent m.1 n.1) :=
  P.chain.imp fun _ _ ⟨e, he, _⟩ => Adjacent.symm ⟨e, he.symm⟩

/-- A family of typed paths with inventory tiles, common first two positions, length at
least two and no proper prefixes is an ORD1 comparison domain. -/
theorem PriorityDomain.of_typedPaths {law : Model.InteractionLaw PortState}
    (R : TileRank PortState) (F : Set (TypedPath 2 law))
    (two_le : ∀ P ∈ F, 2 ≤ P.nodes.length)
    (inventory : ∀ P ∈ F, ∀ n ∈ P.nodes, n.2 ∈ R.inventory)
    (firstTwo : ∀ P ∈ F, ∀ Q ∈ F,
      (P.nodes.map Prod.fst).take 2 = (Q.nodes.map Prod.fst).take 2)
    (nonPrefix : ∀ P ∈ F, ∀ Q ∈ F, P.nodes <+: Q.nodes → P.nodes = Q.nodes) :
    PriorityDomain R (TypedPath.nodes '' F) where
  two_le := by rintro _ ⟨P, hP, rfl⟩; exact two_le P hP
  nodup := by rintro _ ⟨P, hP, rfl⟩; exact P.nodup
  adjacent := by rintro _ ⟨P, hP, rfl⟩; exact P.adjacent_chain
  inventory := by rintro _ ⟨P, hP, rfl⟩; exact inventory P hP
  firstTwo := by rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact firstTwo P hP Q hQ
  nonPrefix := by rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact nonPrefix P hP Q hQ

/-! ### Non-vacuity -/

namespace PriorityExample

/-- Tile type with all ports `true`. -/
def tT : TileType 2 Bool := fun _ => true
/-- Tile type with all ports `false`. -/
def tF : TileType 2 Bool := fun _ => false

/-- The fixed rank: `tT ↦ 0`, every other type `↦ 1`; inventory `{tT, tF}`. -/
def exampleRank : TileRank Bool where
  inventory := {tT, tF}
  rank t := if t east = true then 0 else 1
  injOn := by
    intro s hs t ht hst
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all [tT, tF]

theorem adj_pos2 {a b c d : ℤ} (h : UnitStep (a, b) (c, d)) : Adjacent (pos2 a b) (pos2 c d) :=
  unitStep_ofPosition_iff.mp (by simpa [Point.ofPosition, pos2] using h)

theorem heading_pos2 {a b c d : ℤ} (h : UnitStep (a, b) (c, d)) (e : Direction 2)
    (he : stepVector e = (c - a, d - b)) : incomingHeading (adj_pos2 h) = e := by
  rw [incomingHeading_eq_iff]
  have h0 := congrArg Prod.fst he
  have h1 := congrArg Prod.snd he
  simp only [stepVector, Point.ofPosition] at h0 h1
  funext j
  fin_cases j
  · simp [Position.translate, pos2]; omega
  · simp [Position.translate, pos2]; omega

/-- `(0,0), (1,0), (1,1)`: left turn after the east edge. -/
def wLeft : TypedWord 2 Bool := [(pos2 0 0, tT), (pos2 1 0, tT), (pos2 1 1, tT)]
/-- `(0,0), (1,0), (2,0)`: straight on. -/
def wStraight : TypedWord 2 Bool := [(pos2 0 0, tT), (pos2 1 0, tT), (pos2 2 0, tT)]
/-- `(0,0), (1,0), (1,-1)`: right turn. -/
def wRight : TypedWord 2 Bool := [(pos2 0 0, tT), (pos2 1 0, tT), (pos2 1 (-1), tT)]
/-- `(0,0), (1,0), (2,0)` with the type `tF` at index 1: a type-only difference. -/
def wType : TypedWord 2 Bool := [(pos2 0 0, tT), (pos2 1 0, tF), (pos2 2 0, tT)]

/-- The explicit four-word family. -/
def exampleFamily : Set (TypedWord 2 Bool) := {wLeft, wStraight, wRight, wType}

theorem exampleFamily_domain : PriorityDomain exampleRank exampleFamily where
  two_le := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> simp [wLeft, wStraight, wRight, wType]
  nodup := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> simp [wLeft, wStraight, wRight, wType]
  adjacent := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl <;>
      refine List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _))
  inventory := by
    intro A hA n hn
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl <;>
      simp only [wLeft, wStraight, wRight, wType, List.mem_cons, List.not_mem_nil,
        or_false] at hn <;>
      rcases hn with rfl | rfl | rfl <;> simp [exampleRank]
  firstTwo := by
    intro A hA B hB
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      simp [wLeft, wStraight, wRight, wType]
  nonPrefix := by
    intro A hA B hB hAB
    have hlen : ∀ W ∈ exampleFamily, W.length = 3 := by
      intro W hW
      simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
      rcases hW with rfl | rfl | rfl | rfl <;> simp [wLeft, wStraight, wRight, wType]
    exact hAB.eq_of_length (by rw [hlen A hA, hlen B hB])

/-- **Non-vacuity of ORD1 and P9.cmp.**  For `ε = positive` after the east edge
`(0,0) → (1,0)`: straight beats left and right beats straight at index 2 (geometric turns),
their composition decides right over left at index `min 2 2 = 2`, and the type-only
difference at index 1 is decided by rank (`tT` before `tF`); the family is an ORD1 domain,
so these are instances of a strict total order. -/
theorem example_priority :
    PriorityAt .positive exampleRank 2 wLeft wStraight ∧
      PriorityAt .positive exampleRank 2 wStraight wRight ∧
      PriorityAt .positive exampleRank 2 wLeft wRight ∧
      PriorityAt .positive exampleRank 1 wType wStraight ∧
      PriorityDomain exampleRank exampleFamily := by
  have h01 : UnitStep ((0 : ℤ), (0 : ℤ)) (1, 0) := by simp [UnitStep]
  have h11 : UnitStep ((1 : ℤ), (0 : ℤ)) (1, 1) := by simp [UnitStep]
  have h20 : UnitStep ((1 : ℤ), (0 : ℤ)) (2, 0) := by simp [UnitStep]
  have h1m : UnitStep ((1 : ℤ), (0 : ℤ)) (1, -1) := by simp [UnitStep]
  have eE := heading_pos2 h01 east (by rw [stepVector_east]; norm_num)
  have eN := heading_pos2 h11 north (by rw [stepVector_north]; norm_num)
  have eS := heading_pos2 h20 east (by rw [stepVector_east]; norm_num)
  have eR := heading_pos2 h1m south (by rw [stepVector_south]; norm_num)
  have edge : ∀ W : TypedWord 2 Bool, W[0]? = some (pos2 0 0, tT) →
      W[1]? = some (pos2 1 0, tT) → incomingEdge W 2 = some (pos2 0 0, pos2 1 0) := by
    intro W h0 h1
    simp [incomingEdge, h0, h1]
  have hLS : TurnBeats .positive (pos2 0 0) (pos2 1 0) (pos2 1 1) (pos2 2 0) :=
    ⟨adj_pos2 h01, adj_pos2 h11, adj_pos2 h20, by
      unfold outgoingTurnOrder; rw [eE, eN, eS]; decide⟩
  have hSR : TurnBeats .positive (pos2 0 0) (pos2 1 0) (pos2 2 0) (pos2 1 (-1)) :=
    ⟨adj_pos2 h01, adj_pos2 h20, adj_pos2 h1m, by
      unfold outgoingTurnOrder; rw [eE, eS, eR]; decide⟩
  have p1 : PriorityAt .positive exampleRank 2 wLeft wStraight :=
    ⟨rfl, _, _, rfl, rfl, Or.inl ⟨_, _, edge wLeft rfl rfl, hLS⟩⟩
  have p2 : PriorityAt .positive exampleRank 2 wStraight wRight :=
    ⟨rfl, _, _, rfl, rfl, Or.inl ⟨_, _, edge wStraight rfl rfl, hSR⟩⟩
  have p3 := typedPriority_compose p1 p2
  rw [min_self] at p3
  refine ⟨p1, p2, p3, ?_, exampleFamily_domain⟩
  refine ⟨rfl, _, _, rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
  simp [exampleRank, tT, tF]

end PriorityExample

end Paths
end ATAM
end Tile
