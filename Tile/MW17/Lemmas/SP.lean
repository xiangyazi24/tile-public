/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.DLastContact
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: the splice fact (SP), statement S8 of ANSWER-d8 §18, bounded form

`F` low and grown from the seed, `Y ∈ PU`, `Y_b = F_v` as tiles, and no cell of `Y[b+1..]` is a
cell of `F[0..v]`: then `F[0..v] Y[b+1..] ∈ PU` (`sp_mem_PU`), and `b + 1 < |Y|` (`sp_succ_lt`).
The bounds `v < |F|`, `b < |Y|` are needed (the source analysis: without them the statement is false for the
frozen accessor `tl = getD`).
-/

namespace MW17.SP

open Tile Tile.ATAM MW17 MW17.DSplice MW17.DLastContact

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_mem {P : List (PTile Label)} {i : ℕ} (hi : i < P.length) : tl P i ∈ P := by
  unfold tl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem sp_succ_lt {S : System 2 Label} {m : ℕ+} {F Y : List (PTile Label)} {v b : ℕ}
    (hlow : NowhereHSuccessful m F) (hY : HSuccessful S m Y) (hv : v < F.length)
    (hb : b < Y.length) (heq : tl Y b = tl F v) : b + 1 < Y.length := by
  have h1 : ps Y b 1 ≠ hHeight m := by
    unfold ps; rw [heq]; exact hlow _ (tl_mem hv)
  have h2 := hY.2 b hb
  by_contra h
  exact h1 (h2.2 (by omega))

/-- **S8 (SP)**, bounded form. -/
theorem sp_mem_PU {S : System 2 Label} {m : ℕ+} {F Y : List (PTile Label)} {v b : ℕ}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F)
    (hY : HSuccessful S m Y) (hv : v < F.length) (hb : b < Y.length)
    (heq : tl Y b = tl F v)
    (hdisj : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F a) :
    HSuccessful S m (F.take (v + 1) ++ Y.drop (b + 1)) := by
  have hb1 := sp_succ_lt hlow hY hv hb heq
  have hQ : F.take (v + 1) ++ Y.drop (b + 1) = splice F Y v b := rfl
  rw [hQ]
  have hlen := length_splice F Y v b hv
  obtain ⟨hFp, -, hFvac, hFanc, hFinv⟩ := hF
  obtain ⟨⟨hYp, -, hYvac, -, hYinv⟩, hYh⟩ := hY
  have hmem : ∀ a ∈ splice F Y v b, a ∈ F ∨ a ∈ Y := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (List.mem_of_mem_drop h)
  refine ⟨⟨splice_isPath S F Y v b hFp hYp hv hb heq.symm hdisj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen, List.length_nil] at this
    omega
  · intro a ha
    rcases hmem a ha with h | h
    · exact hFvac a h
    · exact hYvac a h
  · obtain ⟨q, t, h1, h2⟩ := hFanc
    exact ⟨q, t, h1, by rw [tl_splice_le F Y v b 0 hv (Nat.zero_le _)]; exact h2⟩
  · intro a ha
    rcases hmem a ha with h | h
    · exact hFinv a h
    · exact hYinv a h
  · intro i hi
    rw [hlen] at hi ⊢
    rcases Nat.lt_or_ge v i with hiv | hiv
    · have := hYh (b + (i - v)) (by omega)
      unfold ps at this ⊢
      rw [tl_splice_gt F Y v b i hv hiv, this]
      constructor <;> intro h <;> omega
    · unfold ps
      rw [tl_splice_le F Y v b i hv hiv]
      have := hlow _ (tl_mem (show i < F.length by omega))
      constructor
      · intro h; exact absurd h this
      · intro h; omega

end MW17.SP
