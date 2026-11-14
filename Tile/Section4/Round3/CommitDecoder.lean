/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.ProgramData

@[expose] public section


/-!
# The Round 3 commit predicate and block decoder at an abstract coordinate interface

ROUND3 §7 (BOARD P15, R2 range clause) decodes one block's content as follows.

1. If the centre cell holds a `SEEDC` tile, return the seed tile it names.
2. Else, if the centre holds a `CENTER_d` tile, look at strip `d`'s SELECT row.  The
   *commit predicate* `P_k` of entry `k` of the LIVE segment says: the take-variant
   `R1_SA` tile sits at entry `k`'s `p4` station, and every earlier entry's station holds
   its "passed" tile (the skip-variant `R1_SA` tile at a takeable entry, the copy tile at a
   non-takeable one).  If some `P_k` holds, return the `k`-th entry of the LIVE segment.
3. Otherwise return nothing.

The physical cell-location map (which offset is the centre, which offset is the `p4`
station of entry `k` of strip `d`, which cells carry the entry's word bits) is not fixed
until the layout (Z-3) is.  This file therefore fixes only the *shape* of the decoder:
`CommitLayout` bundles the cell map and the tile classifiers as parameters, and every
theorem below is proved for every such layout and for **arbitrary** content, finite or
not, reachable or not.

## Results

* `commit_exclusive` — `P_k` and `P_{k'}` never hold together for `k ≠ k'`
  (same station cell, disjoint tile classes);
* `commit_mono` — each `P_k` is a conjunction of positive cell atoms, hence survives
  every raw extension;
* `decode_eq_some_iff` — the decode is exactly one of the two branches;
* `decode_seed` — the seed branch; `decode_side_stable` — the gating side cannot change
  under extension;
* `decode_mono`, `toRepresentation` — a `Blocks.Representation` (its `valid` field);
* `decode_empty` — empty content decodes to nothing (`EmptyUndefined`);
* `toRepresentation_rangeIn` — range in an inventory for arbitrary content.

`CommitDecoderPayload.lean` instantiates the entry reader by committed bit cells and
`R2PayloadDecoder.payloadDecode`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CommitDecoder

/-! ## The abstract coordinate interface -/

/-- The data a §7 decoder reads, with the physical cell map left as a parameter.

* `center` is the centre cell of the block;
* `seedOf τ` is the seed tile named by a `SEEDC` tile `τ` (and `none` for other tiles);
* `sideOf τ` is the strip `d` gated by a `CENTER_d` tile `τ`;
* `entryCount d` is the number of entries of strip `d`'s LIVE segment;
* `station d k` is the `p4` station cell of entry `k` of strip `d`;
* `IsTake d k τ` holds for the take-variant `R1_SA` tile at that station;
* `IsPass d k τ` holds for the tile SELECT leaves at a station it passes over: the
  skip-variant `R1_SA` tile at a takeable entry, the copy tile at a non-takeable one;
* `entry d k c` reads the `k`-th LIVE entry of strip `d` off the fixed entry cells.

The two structural facts the decoder needs are that the take and pass classes of a
station are disjoint (they are different tile types at one cell), and that the entry
reader is monotone (it inspects positive cell atoms only). -/
structure CommitLayout (Cell Tile Side Target : Type*) where
  center : Cell
  seedOf : Tile → Option Target
  sideOf : Tile → Option Side
  entryCount : Side → ℕ
  station : Side → ℕ → Cell
  IsTake : Side → ℕ → Tile → Prop
  IsPass : Side → ℕ → Tile → Prop
  take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ
  entry : Side → ℕ → Configuration Cell Tile → Option Target
  entry_mono : ∀ d k {small large : Configuration Cell Tile} {t : Target},
    Configuration.IsSubconfiguration small large →
      entry d k small = some t → entry d k large = some t

namespace CommitLayout

variable {Cell Tile Side Target : Type*} (L : CommitLayout Cell Tile Side Target)

/-- **The commit predicate `P_k`** of entry `k` of strip `d`: entry `k` lies in the LIVE
segment, its station holds a take tile, and every earlier station holds its pass tile. -/
def Commit (d : Side) (k : ℕ) (c : Configuration Cell Tile) : Prop :=
  k < L.entryCount d ∧
    (∃ τ, c (L.station d k) = some τ ∧ L.IsTake d k τ) ∧
      ∀ j < k, ∃ τ, c (L.station d j) = some τ ∧ L.IsPass d j τ

/-- **Mutual exclusion of the commit predicates.**  If `P_k` and `P_{k'}` held with
`k < k'`, entry `k`'s station would hold a take tile (by `P_k`) and a pass tile (by
`P_{k'}`); the station holds one tile and the two classes are disjoint. -/
theorem commit_exclusive {d : Side} {k k' : ℕ} {c : Configuration Cell Tile}
    (hk : L.Commit d k c) (hk' : L.Commit d k' c) : k = k' := by
  have key : ∀ {a b : ℕ}, L.Commit d a c → L.Commit d b c → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨τ, hτ, htake⟩ := ha.2.1
    obtain ⟨σ, hσ, hpass⟩ := hb.2.2 a hab
    rw [hτ] at hσ
    cases Option.some.inj hσ
    exact L.take_not_pass d a τ htake hpass
  rcases lt_trichotomy k k' with h | h | h
  · exact (key hk hk' h).elim
  · exact h
  · exact (key hk' hk h).elim

/-- **Extension monotonicity of `P_k`.**  Every atom of `P_k` is "this cell holds a tile
of this class", and a raw extension keeps every placed tile. -/
theorem commit_mono {d : Side} {k : ℕ} {small large : Configuration Cell Tile}
    (hsub : Configuration.IsSubconfiguration small large) (h : L.Commit d k small) :
    L.Commit d k large := by
  obtain ⟨hlt, ⟨τ, hτ, htake⟩, hpass⟩ := h
  refine ⟨hlt, ⟨τ, hsub _ _ hτ, htake⟩, fun j hj => ?_⟩
  obtain ⟨σ, hσ, hp⟩ := hpass j hj
  exact ⟨σ, hsub _ _ hσ, hp⟩

open Classical in
/-- **The §7 decoder.**  Seed branch first; otherwise the centre's side gate, then the
unique committed entry (found by `Nat.find`; unique by `commit_exclusive`). -/
noncomputable def decode (c : Configuration Cell Tile) : Option Target :=
  match c L.center with
  | none => none
  | some τ =>
      match L.seedOf τ with
      | some t => some t
      | none =>
          match L.sideOf τ with
          | none => none
          | some d => if h : ∃ k, L.Commit d k c then L.entry d (Nat.find h) c else none

/-- **Exact description of a defined decode.**  Either the centre holds a seed tile naming
`t`, or it holds a non-seed tile gating a side `d`, some `P_k` holds on `d`, and entry `k`
reads `t`. -/
theorem decode_eq_some_iff (c : Configuration Cell Tile) (t : Target) :
    L.decode c = some t ↔
      ∃ τ, c L.center = some τ ∧
        (L.seedOf τ = some t ∨
          (L.seedOf τ = none ∧ ∃ d k, L.sideOf τ = some d ∧ L.Commit d k c ∧
            L.entry d k c = some t)) := by
  classical
  unfold decode
  cases hc : c L.center with
  | none => simp
  | some τ =>
      simp only [Option.some.injEq, exists_eq_left']
      cases hs : L.seedOf τ with
      | some t' => simp
      | none =>
          simp only [reduceCtorEq, false_or, true_and]
          cases hd : L.sideOf τ with
          | none => simp
          | some d =>
              dsimp only
              constructor
              · intro h
                split_ifs at h with hex
                exact ⟨d, Nat.find hex, rfl, Nat.find_spec hex, h⟩
              · rintro ⟨d', k, hd', hk, he⟩
                cases hd'
                have hex : ∃ k, L.Commit d k c := ⟨k, hk⟩
                rw [dif_pos hex, L.commit_exclusive (Nat.find_spec hex) hk]
                exact he

/-- **The seed branch.**  A `SEEDC` centre decides the decode, whatever else the block
contains. -/
theorem decode_seed {c : Configuration Cell Tile} {τ : Tile} {t : Target}
    (hc : c L.center = some τ) (hs : L.seedOf τ = some t) : L.decode c = some t :=
  (L.decode_eq_some_iff c t).mpr ⟨τ, hc, Or.inl hs⟩

/-- **The committed branch.**  A non-seed centre gating side `d` together with `P_k`
decodes to entry `k`. -/
theorem decode_commit {c : Configuration Cell Tile} {τ : Tile} {d : Side} {k : ℕ}
    {t : Target} (hc : c L.center = some τ) (hs : L.seedOf τ = none)
    (hd : L.sideOf τ = some d) (hk : L.Commit d k c) (he : L.entry d k c = some t) :
    L.decode c = some t :=
  (L.decode_eq_some_iff c t).mpr ⟨τ, hc, Or.inr ⟨hs, d, k, hd, hk, he⟩⟩

/-- **The gating side is stable under extension.**  The centre holds at most one tile, and
an extension keeps it; so the seed/side reading of the centre never changes. -/
theorem decode_side_stable {small large : Configuration Cell Tile}
    (hsub : Configuration.IsSubconfiguration small large) {τ : Tile}
    (hc : small L.center = some τ) : large L.center = some τ :=
  hsub _ _ hc

/-- **Extension invariance** (the `valid` field of `Blocks.Representation`): a defined
decode survives every raw extension.  The centre tile persists, so the branch is the same;
`P_k` persists by `commit_mono` and the entry by `entry_mono`. -/
theorem decode_mono {small large : Configuration Cell Tile}
    (hsub : Configuration.IsSubconfiguration small large) {t : Target}
    (h : L.decode small = some t) : L.decode large = some t := by
  obtain ⟨τ, hc, hbranch⟩ := (L.decode_eq_some_iff small t).mp h
  refine (L.decode_eq_some_iff large t).mpr ⟨τ, hsub _ _ hc, ?_⟩
  rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hs, d, k, hd, L.commit_mono hsub hk, L.entry_mono d k hsub he⟩

/-- The empty block decodes to nothing: there is no centre tile. -/
theorem decode_empty : L.decode (Configuration.empty : Configuration Cell Tile) = none := by
  unfold decode
  rfl

/-- **Range over arbitrary content.**  If every seed name and every entry reading lies in
`inventory`, every defined decode does; no reachability of the content is used. -/
theorem decode_mem {inventory : Set Target}
    (hseed : ∀ τ t, L.seedOf τ = some t → t ∈ inventory)
    (hentry : ∀ d k c t, L.entry d k c = some t → t ∈ inventory)
    {c : Configuration Cell Tile} {t : Target} (h : L.decode c = some t) : t ∈ inventory := by
  obtain ⟨τ, _, hbranch⟩ := (L.decode_eq_some_iff c t).mp h
  rcases hbranch with hs | ⟨_, d, k, _, _, he⟩
  · exact hseed τ t hs
  · exact hentry d k c t he

/-! ## The decoder as a `Blocks.Representation` -/

variable {simDim targetDim : ℕ} {scale : ℕ+}

/-- **The §7 decoder is a `Blocks.Representation`** for every layout of the block, with
the layout's cells taken as block offsets.  Validity is `decode_mono`, over all contents. -/
noncomputable def toRepresentation
    (L : CommitLayout (Blocks.Offset simDim scale) Tile Side Target) :
    Blocks.Representation simDim targetDim scale Tile Target where
  decode := L.decode
  valid hsub h := L.decode_mono hsub h

theorem toRepresentation_emptyUndefined
    (L : CommitLayout (Blocks.Offset simDim scale) Tile Side Target) :
    (L.toRepresentation (targetDim := targetDim)).EmptyUndefined :=
  L.decode_empty

/-- **`RangeIn` for arbitrary block content**, from the range of the seed table and of
the entry reader. -/
theorem toRepresentation_rangeIn
    (L : CommitLayout (Blocks.Offset simDim scale) Tile Side Target)
    (inventory : Finset Target)
    (hseed : ∀ τ t, L.seedOf τ = some t → t ∈ inventory)
    (hentry : ∀ d k c t, L.entry d k c = some t → t ∈ inventory) :
    (L.toRepresentation (targetDim := targetDim)).RangeIn inventory :=
  fun _ _ h => L.decode_mem (inventory := (inventory : Set Target)) hseed hentry h

end CommitLayout

#print axioms CommitLayout.commit_exclusive
#print axioms CommitLayout.commit_mono
#print axioms CommitLayout.decode_eq_some_iff
#print axioms CommitLayout.decode_seed
#print axioms CommitLayout.decode_mono
#print axioms CommitLayout.decode_empty
#print axioms CommitLayout.toRepresentation
#print axioms CommitLayout.toRepresentation_rangeIn

end Tile.Section4.Round3.CommitDecoder
