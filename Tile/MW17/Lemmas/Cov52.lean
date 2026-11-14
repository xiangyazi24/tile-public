/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ClaimU
import Tile.MW17.Lemmas.RepKey
import Tile.ATAM.Paths.Compatible
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

namespace RepKey

open Finset

variable (X Y : ℕ → ℤ) (a b : ℕ)

/-- **KEY, endpoint form.** As `key`, with the "top" hypothesis `htop` weakened to a witness `e` of the
tail `b < e ≤ n` that is strictly above, or strictly to the right of, every vertex `a..b`. -/
theorem key_end (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (e : ℕ) (hbe : b + 1 ≤ e) (hen : e ≤ n)
    (hend : (∀ t, a ≤ t → t ≤ b → Y t < Y e) ∨ (∀ t, a ≤ t → t ≤ b → X t < X e))
    (hab : a < b) (hva : Vis X Y n a) (hvb : Vis X Y n b)
    (hcol : X a + X (a + 1) ≠ X b + X (b + 1)) :
    0 < (X (b + 1) - X b) * ((X b + X (b + 1)) - (X a + X (a + 1))) := by
  obtain ⟨hbn, hb, hvb'⟩ := hvb
  obtain ⟨han, ha, hva'⟩ := hva
  by_contra hneg
  have offV : ∀ j, b < j → j ≤ n → OffV X Y a b (X j) (Y j) := by
    intro j hj hjn k hk1 hk2 hk
    have := hinj k j (by omega) hjn hk.1 hk.2
    omega
  have step : ∀ j, b < j → j < n →
      G X Y a b (X (j + 1)) (Y (j + 1)) = G X Y a b (X j) (Y j) := by
    intro j hj hjn
    rcases hadj j hjn with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hA : ¬ (X a + X (a + 1) = 2 * X j + 1 ∧ Y j ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X j + 1 ∧ Y j ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      rw [hx, hy, G_hor X Y a b n hadj hbn hab ha hb (X j) (Y j) (offV j hj hjn.le),
        if_neg hA, if_neg hB, add_zero, add_zero]
    · have hA : ¬ (X a + X (a + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      have e1 : X j = X (j + 1) + 1 := by omega
      rw [e1, ← hy, G_hor X Y a b n hadj hbn hab ha hb (X (j + 1)) (Y (j + 1))
        (offV (j + 1) (by omega) (by omega)), if_neg hA, if_neg hB, add_zero, add_zero]
    · rw [hx, hy, G_vert X Y a b (X j) (Y j) (offV j hj hjn.le)]
    · have h' := offV (j + 1) (by omega) (by omega)
      rw [hx] at h'
      rw [hx, show Y j = Y (j + 1) + 1 by omega, G_vert X Y a b (X j) (Y (j + 1)) h']
  have chain : ∀ t, b + 1 + t ≤ e →
      G X Y a b (X (b + 1 + t)) (Y (b + 1 + t)) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      rw [show b + 1 + (t + 1) = (b + 1 + t) + 1 by omega,
        step (b + 1 + t) (by omega) (by omega), ih (by omega)]
  have hGn : G X Y a b (X e) (Y e) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    have h := chain (e - (b + 1)) (by omega)
    rwa [show b + 1 + (e - (b + 1)) = e by omega] at h
  have bound : ∀ k, k ≤ n → X k ≤ X 0 + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := hadj k (by omega)
      have h2 := ih (by omega)
      omega
  have row : ∀ t : ℕ, G X Y a b (X e + t) (Y e) = G X Y a b (X e) (Y e) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hoff : OffV X Y a b (X e + t) (Y e) := by
        intro k hk1 hk2 hk
        rcases hend with h | h
        · have := h k (by omega) hk2; omega
        · have := h k (by omega) hk2; omega
      have hA : ¬ (X a + X (a + 1) = 2 * (X e + t) + 1 ∧ Y e ≤ Y a) := by
        rcases hend with h | h
        · have := h a le_rfl hab.le; omega
        · have h1 := h a le_rfl hab.le
          have h2 := h (a + 1) (by omega) (by omega)
          omega
      have hB : ¬ (X b + X (b + 1) = 2 * (X e + t) + 1 ∧ Y e ≤ Y b) := by
        rcases hend with h | h
        · have := h b hab.le le_rfl; omega
        · have h1 := h b hab.le le_rfl
          have h2 := hadj b hbn
          omega
      rw [show X e + ((t + 1 : ℕ) : ℤ) = (X e + t) + 1 by omega,
        G_hor X Y a b n hadj hbn hab ha hb (X e + t) (Y e) hoff, if_neg hA, if_neg hB,
        add_zero, add_zero, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, X 0 + b + 2 ≤ X e + t :=
    ⟨(X 0 + b + 2 - X e).toNat, by have := Int.self_le_toNat (X 0 + b + 2 - X e); omega⟩
  have top0 : G X Y a b (X e) (Y e) = 0 := by
    rw [← row t]
    have hL : L X Y a b (X e + t) (Y e) = 0 := by
      unfold L
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 := bound j (by omega)
      have h2 := bound (j + 1) (by omega)
      unfold Lt
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    have hcl : cl X a b (X e + t) = 0 := by
      have h1 := bound a (by omega)
      have h2 := bound (a + 1) (by omega)
      have h3 := bound b (by omega)
      have h4 := bound (b + 1) (by omega)
      unfold cl
      split_ifs <;> first | rfl | (exfalso; omega)
    unfold G
    rw [hL, hcl, add_zero]
  have bot1 : G X Y a b (X (b + 1)) (Y (b + 1)) = 1 := by
    have hpa := hadj a han
    rcases hadj b hbn with ⟨_, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hlt : X b + X (b + 1) < X a + X (a + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = 1 by omega, one_mul]
        omega
      have hL : L X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold L
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inr ⟨by omega, by omega⟩)]
      unfold G
      rw [hL, hcl, zero_add]
    · have hgt : X a + X (a + 1) < X b + X (b + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = -1 by omega, neg_one_mul]
        omega
      have hR : R X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold R
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hLR := L_eq_R X Y a b n hadj hbn hab ha hb (X (b + 1)) (Y (b + 1))
        (offV (b + 1) (by omega) (by omega))
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inl ⟨by omega, by omega⟩)]
      unfold G
      rw [hLR, hR, hcl, zero_add]
    · exfalso; omega
    · exfalso; omega
  rw [hGn, bot1] at top0
  exact absurd top0 (by decide)


end RepKey

namespace Lemma52Example

/-- The all-glue tile: every side carries the single glue. -/
def tile : TileType 2 (GluePort Unit) := fun _ => some ()

def sys : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {tile}
  seed := System.SingletonRoot.raw (![0, -1] : Pos) tile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t hp
    by_cases hpo : p = (![0, -1] : Pos)
    · subst hpo
      rw [System.SingletonRoot.raw_root] at hp
      cases hp
      simp
    · rw [System.SingletonRoot.raw_of_ne _ hpo] at hp
      cases hp
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

theorem interacts_of (p c : Pos) (d : Direction 2) (h : Position.translate d.step c = p) :
    Interacts sys (p, tile) (c, tile) := by
  refine ⟨d, h, ?_⟩
  show 0 < sys.glue.interactionLaw.strength (tile d) (tile d.opposite)
  simp [tile, sys, GluePhysics.interactionLaw]


def path : List (PTile Unit) :=
  [(![0, 0], tile), (![1, 0], tile), (![1, 1], tile), (![0, 1], tile), (![-1, 1], tile),
    (![-1, 2], tile)]

theorem translate_eq (d : Direction 2) (c : Pos) :
    Position.translate d.step c = d.step + c := rfl

theorem isPath : IsPath sys path := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < 5 := by have : i + 1 < 6 := by simpa [path] using hi
                           omega
    interval_cases i
    · exact interacts_of _ _ west (by funext k; fin_cases k <;> simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ south (by funext k; fin_cases k <;> simp [south, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ south (by funext k; fin_cases k <;> simp [south, Direction.step, AxisSign.coefficient])
  · intro i j hi hj h
    have hi' : i < 6 := by simpa [path] using hi
    have hj' : j < 6 := by simpa [path] using hj
    interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; simp [ps, tl, path, funext_iff, Fin.forall_fin_two] at h)

theorem growsFrom : GrowsFrom sys sys.seedState path := by
  refine ⟨isPath, by simp [path], ?_, ?_, ?_⟩
  · intro a ha
    show System.SingletonRoot.raw (![0, -1] : Pos) tile a.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [funext_iff, Fin.forall_fin_two]
  · refine ⟨![0, -1], tile, ?_, ?_⟩
    · exact (System.SingletonRoot.raw_root (![0, -1] : Pos) tile : System.SingletonRoot.raw (![0, -1] : Pos) tile (![0, -1] : Pos) = some tile)
    · exact interacts_of _ _ south (by funext k; fin_cases k <;> simp [south, Direction.step, AxisSign.coefficient])
  · intro a ha
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sys]

theorem visible0 : VSide path .plus 0 := by
  refine ⟨⟨by simp [HasGlue, path], ?_, ?_⟩, by simp [HasGlue, path], ?_⟩
  · simp [ps, tl, path]
  · intro j hj hne
    have hj' : j < 5 := by have : j + 1 < 6 := by simpa [HasGlue, path] using hj
                           omega
    interval_cases j <;> simp_all [mid2, ps, tl, path]
  · funext k; fin_cases k <;> simp [ps, tl, path, Side.dir, east, Direction.step, AxisSign.coefficient]

theorem visible3 : VSide path .minus 3 := by
  refine ⟨⟨by simp [HasGlue, path], ?_, ?_⟩, by simp [HasGlue, path], ?_⟩
  · simp [ps, tl, path]
  · intro j hj hne
    have hj' : j < 5 := by have : j + 1 < 6 := by simpa [HasGlue, path] using hj
                           omega
    interval_cases j <;> simp_all [mid2, ps, tl, path]
  · funext k; fin_cases k <;> simp [ps, tl, path, Side.dir, west, Direction.step, AxisSign.coefficient]

end Lemma52Example

/-- **MW17 Lemma 5.2, printed form, is false** (errata MW17-E5).  In the one-tile-type system whose
tile carries the same glue on all four sides (temperature 1, seed at `(0,-1)`), the assemblable path
`(0,0),(1,0),(1,1),(0,1),(-1,1),(-1,2)` has the visible glue `0` in `V⁺` and the visible glue `3` in `V⁻`,
and `P₅` lies strictly above every tile of `P₀..P₃`, yet `x_{P₀} = x_{P₃} = 0` (so `x_{P_i} > x_{P_j}` fails). -/
theorem lemma_5_2_printed_false :
    ∃ (S : System 2 Unit) (P : List (PTile Unit)), S.TemperatureOne ∧ GrowsFrom S S.seedState P ∧
      ∃ i j k : ℕ, VSide P .plus i ∧ VSide P .minus j ∧ k < P.length ∧ max i j < k ∧
        ((∀ t, min i j ≤ t → t ≤ max i j → ps P t 0 < ps P k 0) ∨
         (∀ t, min i j ≤ t → t ≤ max i j → ps P t 1 < ps P k 1)) ∧
        ¬ (ps P j 0 < ps P i 0) := by
  refine ⟨Lemma52Example.sys, Lemma52Example.path, rfl, Lemma52Example.growsFrom,
    0, 3, 5, Lemma52Example.visible0, Lemma52Example.visible3, by simp [Lemma52Example.path],
    by decide, Or.inr ?_, by simp [ps, tl, Lemma52Example.path]⟩
  intro t h1 h2
  simp only [min_eq_left (by decide : (0:ℕ) ≤ 3), max_eq_right (by decide : (0:ℕ) ≤ 3)] at h1 h2
  interval_cases t <;> simp [ps, tl, Lemma52Example.path]

/-! ## Lemma 5.2, repaired (strict midpoint order) -/

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem outputDir_east {P : List (PTile Label)} {i : ℕ} (h : OutputDir P i east) :
    ps P (i + 1) 0 = ps P i 0 + 1 := by
  have := congrFun h.2 0
  simpa [east, Direction.step, AxisSign.coefficient, add_comm] using this

omit [DecidableEq Label] in
theorem outputDir_west {P : List (PTile Label)} {i : ℕ} (h : OutputDir P i west) :
    ps P (i + 1) 0 = ps P i 0 - 1 := by
  have := congrFun h.2 0
  simpa [west, Direction.step, AxisSign.coefficient, sub_eq_add_neg, add_comm] using this

/-- **MW17 Lemma 5.2 (repaired; `V_P^+` glues are to the right of `V_P^-` glues).**  Let `P` be an
assemblable (indeed any) path, `glue(P_i P_{i+1}) ∈ V_P^+`, `glue(P_j P_{j+1}) ∈ V_P^-`, and suppose
`P` has a tile `P_k`, `k > max(i,j)`, strictly to the right of, or strictly above, all tiles of
`P_{min(i,j)..max(i,j)}`.  Then the midpoint of `glue(P_i P_{i+1})` is strictly to the right of that of
`glue(P_j P_{j+1})`.  (The printed conclusion `x_{P_i} > x_{P_j}` on the source tiles is false, see
`lemma_5_2_printed_false`; the weak form `x_{P_j} ≤ x_{P_i}` is `lemma_5_2_weak`.) -/
theorem lemma_5_2 {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    {i j k : ℕ} (hi : VSide P .plus i) (hj : VSide P .minus j)
    (hk : k < P.length) (hik : max i j < k)
    (hpos : (∀ t, min i j ≤ t → t ≤ max i j → ps P t 0 < ps P k 0) ∨
            (∀ t, min i j ≤ t → t ≤ max i j → ps P t 1 < ps P k 1)) :
    mid2 P j 0 < mid2 P i 0 := by
  have hix := outputDir_east hi.2
  have hjx := outputDir_west hj.2
  have hi1 : i + 1 < P.length := hi.1.1
  have hj1 : j + 1 < P.length := hj.1.1
  have hcol : mid2 P i 0 ≠ mid2 P j 0 := by
    intro h
    have hne : i ≠ j := by
      rintro rfl; omega
    rcases le_total (mid2 P j 1) (mid2 P i 1) with hle | hle
    · exact hi.1.2.2 j hj1 (Ne.symm hne) ⟨h.symm, hle⟩
    · exact hj.1.2.2 i hi1 hne ⟨h, hle⟩
  have hne : i ≠ j := by
    rintro rfl; omega
  have hadj := ClaimU.adj_of_isPath hP
  have hinj := ClaimU.inj_of_isPath hP (by omega)
  have hvi := ClaimU.vis_of_visible hi.1
  have hvj := ClaimU.vis_of_visible hj.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : min i j = i := min_eq_left hlt.le
    have hM : max i j = j := max_eq_right hlt.le
    rw [hm, hM] at hpos
    have hik' : j < k := by rw [hM] at hik; exact hik
    have := RepKey.key_end (fun t => ps P t 0) (fun t => ps P t 1) i j (P.length - 1) hadj hinj
      k (by omega) (by omega) hpos.symm hlt hvi hvj
      (by simpa [mid2] using hcol)
    simp only [mid2] at hcol ⊢
    simp only [Pi.add_apply]
    nlinarith [this, hjx]
  · have hm : min i j = j := min_eq_right hgt.le
    have hM : max i j = i := max_eq_left hgt.le
    rw [hm, hM] at hpos
    have hik' : i < k := by rw [hM] at hik; exact hik
    have := RepKey.key_end (fun t => ps P t 0) (fun t => ps P t 1) j i (P.length - 1) hadj hinj
      k (by omega) (by omega) hpos.symm hgt hvj hvi
      (by simpa [mid2] using hcol.symm)
    simp only [mid2] at hcol ⊢
    simp only [Pi.add_apply]
    nlinarith [this, hix]

/-- Weak form of Lemma 5.2 on the source tiles: `x_{P_j} ≤ x_{P_i}`. -/
theorem lemma_5_2_weak {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    {i j k : ℕ} (hi : VSide P .plus i) (hj : VSide P .minus j)
    (hk : k < P.length) (hik : max i j < k)
    (hpos : (∀ t, min i j ≤ t → t ≤ max i j → ps P t 0 < ps P k 0) ∨
            (∀ t, min i j ≤ t → t ≤ max i j → ps P t 1 < ps P k 1)) :
    ps P j 0 ≤ ps P i 0 := by
  have h := lemma_5_2 hP hi hj hk hik hpos
  have hix := outputDir_east hi.2
  have hjx := outputDir_west hj.2
  simp only [mid2, Pi.add_apply] at h
  omega

end MW17
