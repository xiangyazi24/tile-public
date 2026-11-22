/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FinitePortIndexRows

@[expose] public section


/-! # Receiver buckets computed from the face codes

A receiver index stores, for every face code `c`, the stock rows whose face (in one
direction) has code `c`.  Generated modules used to write these buckets out as literals and
certify each direction with a `decide +kernel` (`rowBucketSortCheckB`).  Here the buckets are a
function of the per-row codes:

* `codeBucketFrom c k l`: the positions `k, k + 1, …` of the entries of `l` equal to `c`, in
  increasing order (one pass over `l`);
* `bucketsOf codes n`: bucket `c` is `codeBucketFrom c 0 codes.toList` for every `c < n`;
* `mem_bucketsOf`: `i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c`;
* `bucketsOf_sound`: the two facts `rowBucketSortCheckB_sound` gives for checked literal buckets,
  for every `codes` whose entries are below `n`;
* `mem_rowBucketFiber_bucketsOf`: the receiver fibre of `bucketsOf` is exactly the port graph
  of the stock (the analogue of `mem_rowBucketFiber_iff_of_sort` with no certificate).

No data and no kernel decision; the only obligations of a client are its stock enumeration,
its per-row codes and a bound on its port codes.
-/

set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry

/-- The positions (counted from `k`) of the entries of `l` equal to `c`, increasing. -/
def codeBucketFrom (c : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | k, a :: as => if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

/-- **The receiver buckets of `codes`**: bucket `c < n` lists the rows `i` with
`codes[i] = c`, increasing. -/
def bucketsOf (codes : Array Nat) (n : Nat) : Array (Array Nat) :=
  ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).toArray

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

/-- **The computed buckets partition the rows by code** (the conclusion of
`rowBucketSortCheckB_sound`, with no certificate). -/
theorem bucketsOf_sound (count n : Nat) (codes : Array Nat) (hsize : codes.size = count)
    (hbound : ∀ i, i < count → (codes[i]?).getD 0 < n) :
    (∀ code i, i ∈ indexBucket (bucketsOf codes n) code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket (bucketsOf codes n) ((codes[i]?).getD 0)) := by
  constructor
  · intro code i hi
    obtain ⟨_, h⟩ := (mem_bucketsOf codes n code i).1 hi
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← hsize]
      exact hlt
    · simp only [h, Option.getD_some]
  · intro i hi
    refine (mem_bucketsOf codes n _ i).2 ⟨hbound i hi, ?_⟩
    have hlt : i < codes.size := by
      rw [hsize]
      exact hi
    simp only [Array.getElem?_eq_getElem hlt, Option.getD_some]

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The receiver fibre of the computed buckets is the port graph of the stock**
(`mem_rowBucketFiber_iff_of_sort` without the sort certificate). -/
theorem mem_rowBucketFiber_bucketsOf
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count n : Nat) (codes : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hsize : codes.size = count)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hbound : ∀ port, encode port < n)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode (bucketsOf codes n) port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := bucketsOf_sound count n codes hsize (fun i hi => by
    rw [hcodes i hi]
    exact hbound _)
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb := hparts.1 (encode port) i hi
    refine ⟨(hstock _).2 ⟨i, hb.1, rfl⟩, ?_⟩
    exact hencode ((hcodes i hb.1).symm.trans hb.2)
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (hstock tile).1 htile
    refine ⟨i, ?_, rfl⟩
    have hc : (codes[i]?).getD 0 = encode port := by rw [hcodes i hi, hport]
    simpa only [hc] using hparts.2 i hi

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

end Tile.Checker.FiniteSingletonTrace
