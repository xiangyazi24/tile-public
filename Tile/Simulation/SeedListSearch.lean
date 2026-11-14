/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.SeedListReplay
import Tile.Simulation.BoundedLengthSearch

/-!
# Least growth histories inside a finite envelope

Histories of length `len` whose cells lie in a finite list `E` of coordinate
vectors and whose ids are platform ids are numbered by `idx < (|E| · N) ^ len`
(`hist E N idx len`, digits by `seqAt`).  `grow index L E accept Lmax` appends to
`L` the history of least length `≤ Lmax` that is a valid temperature-one growth
history from `L` (`SeedListReplay.valid`) and whose result passes the Boolean
test `accept`; it returns `L` unchanged when there is none.

`grow_spec` states the result: a valid accepted history with cells in `E`,
shorter than or equal to every other valid accepted history with cells in `E`.
`grow_primrec` gives primitive recursion in every parameter.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace SeedListSearch

open SeedListReplay BoundedLengthSearch

universe v

noncomputable section

/-! ## 1. Numbered histories -/

/-- Entry `j` of the history numbered `idx`. -/
def histAt (E : List (List ℤ)) (N idx j : ℕ) : SeedPlacementCode :=
  ⟨E.getD (seqAt (E.length * N) idx j / N) [], seqAt (E.length * N) idx j % N⟩

/-- The history of length `len` numbered `idx`. -/
def hist (E : List (List ℤ)) (N idx len : ℕ) : List SeedPlacementCode :=
  (List.range len).map (histAt E N idx)

theorem length_hist (E : List (List ℤ)) (N idx len : ℕ) : (hist E N idx len).length = len := by
  simp [hist]

theorem getD_idxOf {E : List (List ℤ)} {l : List ℤ} (hl : l ∈ E) : E.getD (E.idxOf l) [] = l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hl),
    List.getElem_idxOf]
  rfl

/-- Every admissible history has a number. -/
theorem exists_idx (E : List (List ℤ)) (N : ℕ) (h : List SeedPlacementCode)
    (hE : ∀ c ∈ h, c.coords ∈ E ∧ c.tileId < N) :
    ∃ idx < (E.length * N) ^ h.length, hist E N idx h.length = h := by
  have hbound : ∀ j : Fin h.length,
      E.idxOf h[j].coords * N + h[j].tileId < E.length * N := by
    intro j
    obtain ⟨hmem, hlt⟩ := hE h[j] (List.getElem_mem _)
    have hidx : E.idxOf h[j].coords < E.length := List.idxOf_lt_length_iff.2 hmem
    calc E.idxOf h[j].coords * N + h[j].tileId < E.idxOf h[j].coords * N + N := by omega
      _ = (E.idxOf h[j].coords + 1) * N := by ring
      _ ≤ E.length * N := Nat.mul_le_mul_right _ hidx
  let f : Fin h.length → Fin (E.length * N) := fun j =>
    ⟨E.idxOf h[j].coords * N + h[j].tileId, hbound j⟩
  refine ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).2, ?_⟩
  apply List.ext_getElem (length_hist _ _ _ _)
  intro j hj1 hj2
  obtain ⟨hmem, hlt⟩ := hE h[j] (List.getElem_mem _)
  have hN : 0 < N := by omega
  have hs : seqAt (E.length * N) (finFunctionFinEquiv f) j =
      E.idxOf h[j].coords * N + h[j].tileId :=
    seqAt_finFunctionFinEquiv f ⟨j, hj2⟩
  simp only [hist, List.getElem_map, List.getElem_range, histAt, hs]
  have hdiv : (E.idxOf h[j].coords * N + h[j].tileId) / N = E.idxOf h[j].coords := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (E.idxOf h[j].coords * N + h[j].tileId) % N = h[j].tileId := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hdiv, hmod, getD_idxOf hmem]

/-- Numbered histories stay in the envelope. -/
theorem hist_mem {E : List (List ℤ)} {N idx len : ℕ} (hidx : idx < (E.length * N) ^ len) :
    ∀ c ∈ hist E N idx len, c.coords ∈ E ∧ c.tileId < N := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hlen : 0 < len := by
    rw [List.mem_range] at hj
    omega
  have hA : 0 < E.length * N := by
    rcases Nat.eq_zero_or_pos (E.length * N) with h0 | h0
    · rw [h0, Nat.zero_pow hlen] at hidx
      omega
    · exact h0
  have hN : 0 < N := Nat.pos_of_mul_pos_left hA
  have hs : seqAt (E.length * N) idx j < E.length * N := Nat.mod_lt _ hA
  have hq : seqAt (E.length * N) idx j / N < E.length := by
    rw [Nat.div_lt_iff_lt_mul hN]
    exact hs
  refine ⟨?_, Nat.mod_lt _ hN⟩
  unfold histAt
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  exact List.getElem_mem _

/-! ## 2. The least accepted history -/

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

/-- The search predicate: a valid history from `L` whose result is accepted. -/
def searchValid (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (len idx : ℕ) : Bool :=
  valid index L (hist E index.tileCount idx len) &&
    accept (L ++ hist E index.tileCount idx len)

/-- **The grown list.** -/
def grow (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (Lmax : ℕ) :
    List SeedPlacementCode :=
  Option.casesOn (leastLength (E.length * index.tileCount) Lmax (searchValid index L E accept))
    L fun r => L ++ hist E index.tileCount r.2 r.1

/-- **Specification of the search.** -/
theorem grow_spec (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (Lmax : ℕ)
    (h₀ : List SeedPlacementCode) (hv₀ : valid index L h₀ = true)
    (ha₀ : accept (L ++ h₀) = true)
    (hE₀ : ∀ c ∈ h₀, c.coords ∈ E ∧ c.tileId < index.tileCount) (hlen₀ : h₀.length ≤ Lmax) :
    ∃ h : List SeedPlacementCode, grow index L E accept Lmax = L ++ h ∧
      valid index L h = true ∧ accept (L ++ h) = true ∧
      (∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount) ∧
      ∀ h' : List SeedPlacementCode, valid index L h' = true → accept (L ++ h') = true →
        (∀ c ∈ h', c.coords ∈ E ∧ c.tileId < index.tileCount) → h'.length ≤ Lmax →
          h.length ≤ h'.length := by
  obtain ⟨idx₀, hidx₀, hh₀⟩ := exists_idx E index.tileCount h₀ hE₀
  have hsv₀ : searchValid index L E accept h₀.length idx₀ = true := by
    unfold searchValid
    rw [hh₀, hv₀, ha₀]
    rfl
  obtain ⟨len, idx, hsome, hidx, hsv, hmin⟩ :=
    leastLength_spec (E.length * index.tileCount) Lmax (searchValid index L E accept)
      hlen₀ hidx₀ hsv₀
  refine ⟨hist E index.tileCount idx len, ?_, ?_, ?_, hist_mem hidx, ?_⟩
  · unfold grow
    rw [hsome]
  · unfold searchValid at hsv
    exact (Bool.and_eq_true _ _ ▸ hsv).1
  · unfold searchValid at hsv
    exact (Bool.and_eq_true _ _ ▸ hsv).2
  · intro h' hv' ha' hE' hlen'
    obtain ⟨idx', hidx', hh'⟩ := exists_idx E index.tileCount h' hE'
    have hsv' : searchValid index L E accept h'.length idx' = true := by
      unfold searchValid
      rw [hh', hv', ha']
      rfl
    rw [length_hist]
    exact hmin h'.length idx' hlen' hidx' hsv'

/-! ## 3. Primitive recursion -/

theorem histAt_primrec (N : ℕ) :
    Primrec (fun x : List (List ℤ) × ℕ × ℕ => histAt x.1 N x.2.1 x.2.2) := by
  have hA : Primrec (fun x : List (List ℤ) × ℕ × ℕ => x.1.length * N) :=
    Primrec.nat_mul.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const N)
  have hs : Primrec (fun x : List (List ℤ) × ℕ × ℕ => seqAt (x.1.length * N) x.2.1 x.2.2) :=
    seqAt_primrec.comp (Primrec.pair hA Primrec.snd)
  exact (mk_primrec.comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.nat_div.comp hs (Primrec.const N)))
    (Primrec.nat_mod.comp hs (Primrec.const N))).of_eq fun _ => rfl

theorem hist_primrec (N : ℕ) :
    Primrec (fun x : List (List ℤ) × ℕ × ℕ => hist x.1 N x.2.1 x.2.2) := by
  have hj : Primrec₂ (fun (x : List (List ℤ) × ℕ × ℕ) (j : ℕ) => histAt x.1 N x.2.1 j) :=
    ((histAt_primrec N).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) hj).of_eq
    fun _ => rfl

theorem grow_primrec (index : PlatformTileIndex platform) {α : Type*} [Primcodable α]
    {L : α → List SeedPlacementCode} {E : α → List (List ℤ)}
    {accept : α → List SeedPlacementCode → Bool} {Lmax : α → ℕ}
    (hL : Primrec L) (hE : Primrec E) (haccept : Primrec₂ accept) (hLmax : Primrec Lmax) :
    Primrec (fun a => grow index (L a) (E a) (accept a) (Lmax a)) := by
  have hhist : Primrec (fun x : α × ℕ × ℕ => hist (E x.1) index.tileCount x.2.2 x.2.1) :=
    (hist_primrec index.tileCount).comp (Primrec.pair (hE.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
  have hsv : Primrec (fun x : α × ℕ × ℕ =>
      searchValid index (L x.1) (E x.1) (accept x.1) x.2.1 x.2.2) := by
    have happ : Primrec (fun x : α × ℕ × ℕ => L x.1 ++ hist (E x.1) index.tileCount x.2.2 x.2.1) :=
      Primrec.list_append.comp (hL.comp Primrec.fst) hhist
    exact (Primrec.and.comp ((valid_primrec index).comp (Primrec.pair (hL.comp Primrec.fst) hhist))
      (haccept.comp Primrec.fst happ)).of_eq fun _ => rfl
  have hA : Primrec (fun a => (E a).length * index.tileCount) :=
    Primrec.nat_mul.comp (Primrec.list_length.comp hE) (Primrec.const _)
  have hsearch := leastLength_primrec (valid := fun a => searchValid index (L a) (E a) (accept a))
    hA hLmax hsv
  have hsome : Primrec₂ (fun (a : α) (r : ℕ × ℕ) => L a ++ hist (E a) index.tileCount r.2 r.1) :=
    (Primrec.list_append.comp (hL.comp Primrec.fst) ((hist_primrec index.tileCount).comp
      (Primrec.pair (hE.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))))).to₂
  exact (Primrec.option_casesOn hsearch hL hsome).of_eq fun _ => rfl

#print axioms exists_idx
#print axioms hist_mem
#print axioms grow_spec
#print axioms grow_primrec

end

end SeedListSearch
end Simulation
end Tile
