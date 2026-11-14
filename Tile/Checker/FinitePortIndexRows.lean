/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonTraceCertificate

@[expose] public section


/-! Linear numeric certificates for receiver buckets.  Every bucket member
has the advertised code; an explicit offset locates every inventory index in
its bucket.  Mapping to physical tiles happens only in the soundness proof. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry

def indexBucket (buckets : Array (Array Nat)) (code : Nat) : Array Nat :=
  (buckets[code]?).getD #[]

def rowBucketCheckB (count : Nat) (buckets : Array (Array Nat))
    (codes offsets : Array Nat) : Bool :=
  ((List.range buckets.size).all fun code =>
    (indexBucket buckets code).toList.all fun i =>
      decide (i < count) && decide ((codes[i]?).getD 0 = code)) &&
  ((List.range count).all fun i =>
    decide ((indexBucket buckets ((codes[i]?).getD 0))[(offsets[i]?).getD 0]? = some i))

/-- Soundness and completeness of the numeric partition.  Duplicate physical
tiles are harmless: no injectivity assumption on decoding is required. -/
theorem rowBucketCheckB_sound
    (count : Nat) (buckets : Array (Array Nat)) (codes offsets : Array Nat)
    (h : rowBucketCheckB count buckets codes offsets = true) :
    (∀ code i, i ∈ indexBucket buckets code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket buckets ((codes[i]?).getD 0)) := by
  simp only [rowBucketCheckB, Bool.and_eq_true] at h
  constructor
  · intro code i hi
    have hc : code < buckets.size := by
      by_contra hn
      simp [indexBucket, Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at hi
    have hh := List.all_eq_true.mp h.1 code (List.mem_range.mpr hc)
    have hv := List.all_eq_true.mp hh i (by simpa using hi)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hv
  · intro i hi
    have hh := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
    exact Array.mem_of_getElem? (of_decide_eq_true hh)

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A receiver fibre expressed as a list of raw inventory indices. -/
def rowBucketFiber (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (buckets : Array (Array Nat))
    (port : GluePort Label) : Finset (PhysicalTile (d := d) (Label := Label)) :=
  ((indexBucket buckets (encode port)).toList.map decode).toFinset

/-- Lift the linear numeric certificate to exact physical receiver membership.
The stock enumeration and per-index port-code identity are the only bridge
facts; neither is checked by comparing large sets of functions. -/
theorem mem_rowBucketFiber_iff
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count : Nat)
    (buckets : Array (Array Nat)) (codes offsets : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hcheck : rowBucketCheckB count buckets codes offsets = true)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode buckets port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := rowBucketCheckB_sound count buckets codes offsets hcheck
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

#print axioms rowBucketCheckB_sound
#print axioms mem_rowBucketFiber_iff
end Tile.Checker.FiniteSingletonTrace
