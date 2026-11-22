/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FinitePortIndexRows

@[expose] public section


/-! Kernel-friendly port partitions.  Both sides are traversed as lists;
mergeSort orders the flattened incidences without random array access. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry

def bucketIncidences (buckets : Array (Array Nat)) : List (Nat × Nat) :=
  buckets.toList.zipIdx.flatMap fun (bucket, code) =>
    bucket.toList.map fun i => (i, code)

def codeIncidences (codes : Array Nat) : List (Nat × Nat) :=
  codes.toList.zipIdx.map fun (code, i) => (i, code)

/-- Structural recursion keeps the checker reducible by the kernel, including
its recursion proofs.  The zero-fuel branch still preserves all members. -/
def mergePairsFuel : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, a :: xs, b :: ys =>
      if a.1 ≤ b.1 then a :: mergePairsFuel n xs (b :: ys)
      else b :: mergePairsFuel n (a :: xs) ys

def mergePairs (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  mergePairsFuel (xs.length + ys.length) xs ys

def mergePairsPass : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergePairs xs ys :: mergePairsPass rest

def sortPairsFuel : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | n + 1, xs :: ys :: rest => sortPairsFuel n (mergePairsPass (xs :: ys :: rest))

def sortPairs (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  sortPairsFuel 20 (xs.map fun x => [x])

theorem mem_mergePairsFuel (n : Nat) (xs ys : List (Nat × Nat)) (a : Nat × Nat) :
    a ∈ mergePairsFuel n xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [mergePairsFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [mergePairsFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergePairsFuel]
      | cons y ys =>
        simp only [mergePairsFuel]
        split <;> simp only [List.mem_cons, ih] <;> tauto

theorem mem_mergePairsPass (runs : List (List (Nat × Nat))) (a : Nat × Nat) :
    a ∈ (mergePairsPass runs).flatten ↔ a ∈ runs.flatten := by
  induction runs using mergePairsPass.induct with
  | case1 => simp [mergePairsPass]
  | case2 xs => simp [mergePairsPass]
  | case3 xs ys rest ih =>
    simp only [mergePairsPass, List.flatten_cons, List.mem_append,
      mergePairs, mem_mergePairsFuel, ih, or_assoc]

theorem mem_sortPairsFuel (n : Nat) (runs : List (List (Nat × Nat))) (a : Nat × Nat) :
    a ∈ sortPairsFuel n runs ↔ a ∈ runs.flatten := by
  induction n generalizing runs with
  | zero => rfl
  | succ n ih =>
    cases runs with
    | nil => simp [sortPairsFuel]
    | cons xs rest =>
      cases rest with
      | nil => simp [sortPairsFuel]
      | cons ys rest =>
        rw [sortPairsFuel, ih, mem_mergePairsPass]

theorem mem_sortPairs (xs : List (Nat × Nat)) (a : Nat × Nat) :
    a ∈ sortPairs xs ↔ a ∈ xs := by
  simp only [sortPairs, mem_sortPairsFuel, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨ys, ⟨x, hx, rfl⟩, ha⟩
    exact (List.mem_singleton.mp ha).symm ▸ hx
  · intro ha
    exact ⟨[a], ⟨a, ha, rfl⟩, by simp⟩

def rowBucketSortCheckB (count : Nat) (buckets : Array (Array Nat))
    (codes : Array Nat) : Bool :=
  decide (codes.size = count) &&
    decide (sortPairs (bucketIncidences buckets) = codeIncidences codes)

/-- Boolean list equality written on the recursor, with the recursive call in tail position of `&&`:
the kernel's evaluation depth does not grow with the list, unlike `List.hasDecEq` (one nested
`match` per element, which exceeds the default `maxRecDepth` on a 7886-row stock). -/
noncomputable def listEqBy {α : Type} (eq : α → α → Bool) (xs : List α) : List α → Bool :=
  List.rec (motive := fun _ => List α → Bool)
    (fun ys => List.casesOn ys true (fun _ _ => false))
    (fun a _ ih ys => List.casesOn ys false (fun b bs => eq a b && ih bs)) xs

theorem listEqBy_sound {α : Type} (eq : α → α → Bool) (heq : ∀ a b, eq a b = true → a = b) :
    ∀ xs ys : List α, listEqBy eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listEqBy] at h
  | _ :: _, [], h => by simp [listEqBy] at h
  | a :: as, b :: bs, h => by
    simp only [listEqBy, Bool.and_eq_true] at h
    rw [heq a b h.1, listEqBy_sound eq heq as bs h.2]

/-- Equality of two `Nat` lists through the kernel-depth-safe check. -/
theorem natList_eq_of_listEqBy (xs ys : List Nat) (h : listEqBy Nat.beq xs ys = true) : xs = ys :=
  listEqBy_sound Nat.beq (fun _ _ hab => Nat.eq_of_beq_eq_true hab) xs ys h

/-- Pair comparison for `rowBucketSortFastB`. -/
def pairEqB (a b : Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

theorem pairEqB_sound (a b : Nat × Nat) (h : pairEqB a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [pairEqB, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

/-- `rowBucketSortCheckB` with its list equality in the kernel-depth-safe form. -/
noncomputable def rowBucketSortFastB (count : Nat) (buckets : Array (Array Nat))
    (codes : Array Nat) : Bool :=
  Nat.beq codes.size count &&
    listEqBy pairEqB (sortPairs (bucketIncidences buckets)) (codeIncidences codes)

theorem rowBucketSortCheckB_of_fast (count : Nat) (buckets : Array (Array Nat)) (codes : Array Nat)
    (h : rowBucketSortFastB count buckets codes = true) :
    rowBucketSortCheckB count buckets codes = true := by
  simp only [rowBucketSortFastB, Bool.and_eq_true] at h
  simp only [rowBucketSortCheckB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true h.1, listEqBy_sound pairEqB pairEqB_sound _ _ h.2⟩

theorem mem_bucketIncidences (buckets : Array (Array Nat)) (i code : Nat) :
    (i, code) ∈ bucketIncidences buckets ↔ i ∈ indexBucket buckets code := by
  simp only [bucketIncidences, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨bucket, c⟩, hb, j, hj, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hh := List.mk_mem_zipIdx_iff_getElem?.mp hb
    simpa [indexBucket, ← Array.getElem?_toList, hh] using hj
  · intro hi
    cases hb : buckets[code]? with
    | none => simp [indexBucket, hb] at hi
    | some bucket =>
      refine ⟨(bucket, code), ?_, i, ?_, rfl⟩
      · apply List.mk_mem_zipIdx_iff_getElem?.mpr
        simpa using hb
      · simpa [indexBucket, hb] using hi

theorem mem_codeIncidences (codes : Array Nat) (i code : Nat) :
    (i, code) ∈ codeIncidences codes ↔ codes[i]? = some code := by
  simp only [codeIncidences, List.mem_map]
  constructor
  · rintro ⟨⟨c, j⟩, hc, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simpa using List.mk_mem_zipIdx_iff_getElem?.mp hc
  · intro hi
    exact ⟨(code, i), List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hi), rfl⟩

theorem rowBucketSortCheckB_sound (count : Nat) (buckets : Array (Array Nat))
    (codes : Array Nat) (h : rowBucketSortCheckB count buckets codes = true) :
    (∀ code i, i ∈ indexBucket buckets code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket buckets ((codes[i]?).getD 0)) := by
  simp only [rowBucketSortCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm : ∀ i code, i ∈ indexBucket buckets code ↔ codes[i]? = some code := by
    intro i code
    rw [← mem_bucketIncidences, ← mem_sortPairs,
      h.2, mem_codeIncidences]
  constructor
  · intro code i hi
    have hh := (hm i code).1 hi
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hh
    exact ⟨by simpa only [h.1] using hlt, by rw [hh]; rfl⟩
  · intro i hi
    apply (hm i _).2
    have hlt : i < codes.size := by simpa only [h.1] using hi
    rw [Array.getElem?_eq_getElem hlt]
    rfl

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
theorem mem_rowBucketFiber_iff_of_sort
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count : Nat)
    (buckets : Array (Array Nat)) (codes : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hcheck : rowBucketSortCheckB count buckets codes = true)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode buckets port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := rowBucketSortCheckB_sound count buckets codes hcheck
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

#print axioms rowBucketSortCheckB_sound
#print axioms mem_rowBucketFiber_iff_of_sort
end Tile.Checker.FiniteSingletonTrace
