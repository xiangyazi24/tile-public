/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.PlanarToolkit
import Tile.MW17.Lemmas.TNPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16 curve kit: the closed curves of Part A as closed walks on the doubled lattice

ANSWER-d7 §§3, 4, 6.  Every curve of Claim U, Lemma T and Lemma S is a concatenation of
* arcs of tile paths: the cells `dbl c_i` and edge midpoints `midP c_i c_{i+1}` of a cell
  sequence `c`, i.e. `dpt c j = c (j/2) + c ((j+1)/2)` for a range of `j`;
* vertical runs at odd doubled abscissa (rays below glue midpoints, segments of `l`);
* horizontal runs (the bottom segment of Claim U).
A `Seg` is a finite point sequence; `Seg.cat` concatenates; `Seg.close` closes it into a
`ClosedWalk` (port GEO1), whose `Visits` is `Seg.Mem` and whose simplicity is `Seg.Inj`.
-/

namespace MW17.Curve

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar

/-! ## Lattice neighbours -/

/-- Two tile positions are lattice neighbours. -/
def Nbr (p q : MW17.Pos) : Prop := UnitStep (Point.ofPosition p) (Point.ofPosition q)

theorem nbr_iff (p q : MW17.Pos) : Nbr p q ↔
    (q 0 = p 0 + 1 ∧ q 1 = p 1) ∨ (q 0 = p 0 - 1 ∧ q 1 = p 1) ∨
      (q 0 = p 0 ∧ q 1 = p 1 + 1) ∨ (q 0 = p 0 ∧ q 1 = p 1 - 1) := by
  simp [Nbr, UnitStep, Point.ofPosition]

theorem Nbr.symm {p q : MW17.Pos} (h : Nbr p q) : Nbr q p := by
  rw [nbr_iff] at h ⊢; omega

theorem Nbr.ne {p q : MW17.Pos} (h : Nbr p q) : p ≠ q := by
  intro e; subst e; rw [nbr_iff] at h; omega

theorem nbr_of_interacts {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {a b : PTile Label} (h : Interacts S a b) : Nbr a.1 b.1 := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rw [nbr_iff]
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem nbr_of_isPath {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {P : List (PTile Label)} (hP : IsPath S P) {i : ℕ} (hi : i + 1 < P.length) :
    Nbr (ps P i) (ps P (i + 1)) :=
  nbr_of_interacts (hP.1 i hi)

theorem midP_eq_iff_mid2 {Label : Type*} (P : List (PTile Label)) (i : ℕ) :
    midP (ps P i) (ps P (i + 1)) = (mid2 P i 0, mid2 P i 1) := by
  simp [midP, mid2]

/-- The midpoint of a lattice edge determines the edge. -/
theorem midP_inj {p q p' q' : MW17.Pos} (h : Nbr p q) (h' : Nbr p' q')
    (e : midP p q = midP p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  simp only [midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h h'
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
    first
    | (left; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)
    | (right; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)

theorem dbl_ne_midP {p q r : MW17.Pos} (h : Nbr q r) : dbl p ≠ midP q r := by
  intro e
  simp only [dbl, midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h
  omega

theorem dbl_inj {p q : MW17.Pos} (e : dbl p = dbl q) : p = q := by
  simp only [dbl, Prod.mk.injEq] at e
  exact pos_ext (by omega) (by omega)

/-- A finite family of integers has a lower bound. -/
theorem exists_lower_bound (f : ℕ → ℤ) (n : ℕ) : ∃ M, ∀ i < n, M ≤ f i := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨min M (f n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact le_trans (min_le_left _ _) (hM i h)
    · subst h; exact min_le_right _ _

/-! ## Segments -/

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg

def Mem (A : Seg) (p : Point) : Prop := ∃ i < A.n, A.f i = p

def Steps (A : Seg) : Prop := ∀ i, i + 1 < A.n → UnitStep (A.f i) (A.f (i + 1))

def Inj (A : Seg) : Prop := ∀ i < A.n, ∀ j < A.n, A.f i = A.f j → i = j

def cat (A B : Seg) : Seg := ⟨A.n + B.n, fun i => if i < A.n then A.f i else B.f (i - A.n)⟩

theorem cat_n (A B : Seg) : (A.cat B).n = A.n + B.n := rfl

theorem cat_f (A B : Seg) (i : ℕ) :
    (A.cat B).f i = if i < A.n then A.f i else B.f (i - A.n) := rfl

theorem cat_f_left (A B : Seg) {i : ℕ} (hi : i < A.n) : (A.cat B).f i = A.f i := by
  simp [cat_f, hi]

theorem cat_f_right (A B : Seg) (j : ℕ) : (A.cat B).f (A.n + j) = B.f j := by
  simp [cat_f]

theorem cat_f_ge (A B : Seg) {i : ℕ} (hi : A.n ≤ i) : (A.cat B).f i = B.f (i - A.n) := by
  simp [cat_f, show ¬ i < A.n by omega]

theorem cat_f_last (A B : Seg) (hB : 0 < B.n) : (A.cat B).f ((A.cat B).n - 1) = B.f (B.n - 1) := by
  rw [cat_n, cat_f_ge A B (by omega)]
  congr 1
  omega

theorem cat_f_zero (A B : Seg) (hA : 0 < A.n) : (A.cat B).f 0 = A.f 0 := cat_f_left A B hA

theorem cat_mem {A B : Seg} {p : Point} : (A.cat B).Mem p ↔ A.Mem p ∨ B.Mem p := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < A.n
    · exact Or.inl ⟨i, h, (cat_f_left A B h).symm⟩
    · refine Or.inr ⟨i - A.n, by rw [cat_n] at hi; omega, ?_⟩
      rw [cat_f_ge A B (by omega)]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by rw [cat_n]; omega, cat_f_left A B hi⟩
    · exact ⟨A.n + j, by rw [cat_n]; omega, cat_f_right A B j⟩

theorem cat_steps {A B : Seg} (hA : A.Steps) (hB : B.Steps)
    (hj : 0 < A.n → 0 < B.n → UnitStep (A.f (A.n - 1)) (B.f 0)) : (A.cat B).Steps := by
  intro i hi
  rw [cat_n] at hi
  by_cases h1 : i + 1 < A.n
  · rw [cat_f_left A B h1, cat_f_left A B (by omega)]
    exact hA i h1
  · by_cases h2 : i < A.n
    · have hi' : i = A.n - 1 := by omega
      rw [cat_f_left A B h2, cat_f_ge A B (by omega), show i + 1 - A.n = 0 by omega, hi']
      exact hj (by omega) (by omega)
    · rw [cat_f_ge A B (by omega), cat_f_ge A B (by omega),
        show i + 1 - A.n = i - A.n + 1 by omega]
      exact hB _ (by omega)

theorem cat_inj {A B : Seg} (hA : A.Inj) (hB : B.Inj)
    (hd : ∀ p, A.Mem p → B.Mem p → False) : (A.cat B).Inj := by
  intro i hi j hj h
  rw [cat_n] at hi hj
  rw [cat_f, cat_f] at h
  split_ifs at h with h1 h2 h2
  · exact hA i h1 j h2 h
  · exact (hd _ ⟨i, h1, rfl⟩ ⟨j - A.n, by omega, h.symm⟩).elim
  · exact (hd _ ⟨j, h2, rfl⟩ ⟨i - A.n, by omega, h⟩).elim
  · have := hB _ (by omega) _ (by omega) h
    omega

/-- Close a sequence into a closed walk (the last point steps back to the first). -/
def close (A : Seg) (hs : A.Steps) (hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)) :
    ClosedWalk where
  length := A.n
  vertex := fun i => A.f (i % A.n)
  step := by
    intro i hi
    show UnitStep (A.f (i % A.n)) (A.f ((i + 1) % A.n))
    rw [Nat.mod_eq_of_lt hi]
    by_cases h : i + 1 < A.n
    · rw [Nat.mod_eq_of_lt h]
      exact hs i h
    · rw [show i + 1 = A.n by omega, Nat.mod_self, show i = A.n - 1 by omega]
      exact hc (by omega)
  closed := by simp [Nat.mod_self]

variable {A : Seg} {hs : A.Steps} {hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)}

theorem close_length : (A.close hs hc).length = A.n := rfl

theorem close_vertex {i : ℕ} (hi : i < A.n) : (A.close hs hc).vertex i = A.f i := by
  show A.f (i % A.n) = A.f i
  rw [Nat.mod_eq_of_lt hi]

theorem close_visits (hpos : 0 < A.n) {p : Point} : (A.close hs hc).Visits p ↔ A.Mem p := by
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i % A.n, Nat.mod_lt _ hpos, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, le_of_lt hi, by rw [close_vertex hi]; exact h⟩

theorem close_isSimple (h3 : 3 ≤ A.n) (hi : A.Inj) : (A.close hs hc).IsSimple :=
  ⟨h3, fun i hi' j hj h => by
    rw [close_vertex hi', close_vertex hj] at h
    exact hi i hi' j hj h⟩

theorem close_vertex_mem (hpos : 0 < A.n) (j : ℕ) : A.Mem ((A.close hs hc).vertex j) :=
  ⟨j % A.n, Nat.mod_lt _ hpos, rfl⟩

section cat4
variable {A B C D : Seg}

theorem cat4_n : (((A.cat B).cat C).cat D).n = A.n + B.n + C.n + D.n := rfl

theorem cat4_mem {p : Point} :
    (((A.cat B).cat C).cat D).Mem p ↔ A.Mem p ∨ B.Mem p ∨ C.Mem p ∨ D.Mem p := by
  simp only [cat_mem, or_assoc]

theorem cat4_f_A {t : ℕ} (ht : t < A.n) : (((A.cat B).cat C).cat D).f t = A.f t := by
  rw [cat_f_left _ _ (show t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show t < (A.cat B).n by rw [cat_n]; omega), cat_f_left _ _ ht]

theorem cat4_f_B {t : ℕ} (ht : t < B.n) : (((A.cat B).cat C).cat D).f (A.n + t) = B.f t := by
  rw [cat_f_left _ _ (show A.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show A.n + t < (A.cat B).n by rw [cat_n]; omega), cat_f_right]

theorem cat4_f_C {t : ℕ} (ht : t < C.n) :
    (((A.cat B).cat C).cat D).f (A.n + B.n + t) = C.f t := by
  rw [cat_f_left _ _ (show A.n + B.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega)]
  exact cat_f_right (A.cat B) C t

theorem cat4_f_D (t : ℕ) : (((A.cat B).cat C).cat D).f (A.n + B.n + C.n + t) = D.f t :=
  cat_f_right _ D t

theorem cat4_f_last (hD : 0 < D.n) :
    (((A.cat B).cat C).cat D).f ((((A.cat B).cat C).cat D).n - 1) = D.f (D.n - 1) :=
  cat_f_last _ _ hD

theorem cat4_steps (hA : A.Steps) (hB : B.Steps) (hC : C.Steps) (hD : D.Steps)
    (pB : 0 < B.n) (pC : 0 < C.n)
    (j1 : UnitStep (A.f (A.n - 1)) (B.f 0)) (j2 : UnitStep (B.f (B.n - 1)) (C.f 0))
    (j3 : UnitStep (C.f (C.n - 1)) (D.f 0)) : (((A.cat B).cat C).cat D).Steps :=
  cat_steps (cat_steps (cat_steps hA hB fun _ _ => j1) hC
    fun _ _ => by rw [cat_f_last A B pB]; exact j2) hD
    fun _ _ => by rw [cat_f_last (A.cat B) C pC]; exact j3

theorem cat4_inj (hA : A.Inj) (hB : B.Inj) (hC : C.Inj) (hD : D.Inj)
    (dAB : ∀ p, A.Mem p → B.Mem p → False) (dAC : ∀ p, A.Mem p → C.Mem p → False)
    (dAD : ∀ p, A.Mem p → D.Mem p → False) (dBC : ∀ p, B.Mem p → C.Mem p → False)
    (dBD : ∀ p, B.Mem p → D.Mem p → False) (dCD : ∀ p, C.Mem p → D.Mem p → False) :
    (((A.cat B).cat C).cat D).Inj := by
  refine cat_inj (cat_inj (cat_inj hA hB dAB) hC ?_) hD ?_
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · exact dAC p h1 h2
    · exact dBC p h1 h2
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · rcases cat_mem.1 h1 with h1 | h1
      · exact dAD p h1 h2
      · exact dBD p h1 h2
    · exact dCD p h1 h2

end cat4

end Seg

/-! ## Pieces -/

/-- Vertical run `(x, y0 + σ i)`, `i < n`. -/
def vert (x y0 σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x, y0 + σ * i)⟩

/-- Horizontal run `(x0 + σ i, y)`, `i < n`. -/
def horiz (x0 y σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x0 + σ * i, y)⟩

@[simp] theorem vert_n (x y0 σ : ℤ) (n : ℕ) : (vert x y0 σ n).n = n := rfl
@[simp] theorem horiz_n (x0 y σ : ℤ) (n : ℕ) : (horiz x0 y σ n).n = n := rfl

theorem vert_f (x y0 σ : ℤ) (n i : ℕ) : (vert x y0 σ n).f i = (x, y0 + σ * i) := rfl
theorem horiz_f (x0 y σ : ℤ) (n i : ℕ) : (horiz x0 y σ n).f i = (x0 + σ * i, y) := rfl

theorem vert_mem {x y0 σ : ℤ} {n : ℕ} {p : Point} :
    (vert x y0 σ n).Mem p ↔ ∃ i < n, p = (x, y0 + σ * i) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem horiz_mem {x0 y σ : ℤ} {n : ℕ} {p : Point} :
    (horiz x0 y σ n).Mem p ↔ ∃ i < n, p = (x0 + σ * i, y) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem unitStep_vert (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x, y + σ) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, by ring⟩

theorem unitStep_horiz (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x + σ, y) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨by ring, rfl⟩

theorem vert_steps (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Steps := by
  intro i _
  rw [vert_f, vert_f, show y0 + σ * ((i + 1 : ℕ) : ℤ) = (y0 + σ * i) + σ by push_cast; ring]
  exact unitStep_vert _ _ _ hσ

theorem horiz_steps (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Steps := by
  intro i _
  rw [horiz_f, horiz_f, show x0 + σ * ((i + 1 : ℕ) : ℤ) = (x0 + σ * i) + σ by push_cast; ring]
  exact unitStep_horiz _ _ _ hσ

theorem vert_inj (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Inj := by
  intro i _ j _ h
  simp only [vert, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega

theorem horiz_inj (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Inj := by
  intro i _ j _ h
  simp only [horiz, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega

/-! ## Arcs of cell sequences -/

/-- The `j`-th doubled point of the cell sequence `c`: `dbl (c i)` for `j = 2i`,
`midP (c i) (c (i+1))` for `j = 2i + 1`. -/
def dpt (c : ℕ → MW17.Pos) (j : ℕ) : Point :=
  (c (j / 2) 0 + c ((j + 1) / 2) 0, c (j / 2) 1 + c ((j + 1) / 2) 1)

theorem dpt_even (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i) = dbl (c i) := by
  simp only [dpt, dbl, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
  ext <;> simp only <;> ring

theorem dpt_odd (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i + 1) = midP (c i) (c (i + 1)) := by
  simp only [dpt, midP, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega]

/-- Arc: the points `dpt c (a + i)`, `i < n`. -/
def arc (c : ℕ → MW17.Pos) (a n : ℕ) : Seg := ⟨n, fun i => dpt c (a + i)⟩

theorem arc_f (c : ℕ → MW17.Pos) (a n i : ℕ) : (arc c a n).f i = dpt c (a + i) := rfl

theorem arc_n (c : ℕ → MW17.Pos) (a n : ℕ) : (arc c a n).n = n := rfl

theorem arc_mem {c : ℕ → MW17.Pos} {a n : ℕ} {p : Point} :
    (arc c a n).Mem p ↔ ∃ j, a ≤ j ∧ j < a + n ∧ dpt c j = p := by
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [arc_n] at hi; exact ⟨a + i, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - a, by rw [arc_n]; omega, by simp only [arc_f]; congr 1; omega⟩

theorem dpt_of_even {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i) : dpt c t = dbl (c i) := by
  subst h; exact dpt_even c i

theorem dpt_of_odd {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i + 1) :
    dpt c t = midP (c i) (c (i + 1)) := by
  subst h; exact dpt_odd c i

/-- A point of an arc is a doubled cell or a glue midpoint, in coordinates. -/
theorem arc_pt {c : ℕ → MW17.Pos} {a n : ℕ} {q : Point} (h : (arc c a n).Mem q) :
    (∃ i, a ≤ 2 * i ∧ 2 * i < a + n ∧ q = (2 * c i 0, 2 * c i 1)) ∨
      (∃ i, a ≤ 2 * i + 1 ∧ 2 * i + 1 < a + n ∧
        q = (c i 0 + c (i + 1) 0, c i 1 + c (i + 1) 1)) := by
  obtain ⟨t, h1, h2, rfl⟩ := arc_mem.1 h
  rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, h1, h2, dpt_even c i⟩
  · exact Or.inr ⟨i, h1, h2, dpt_odd c i⟩

/-- Every doubled point is a cell or the midpoint of a consecutive pair. -/
theorem dpt_cases (c : ℕ → MW17.Pos) (j : ℕ) :
    (∃ i, j = 2 * i ∧ dpt c j = dbl (c i)) ∨
      (∃ i, j = 2 * i + 1 ∧ dpt c j = midP (c i) (c (i + 1))) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl, dpt_even c i⟩
  · exact Or.inr ⟨i, rfl, dpt_odd c i⟩

theorem dpt_step (c : ℕ → MW17.Pos) (j : ℕ) (h : Nbr (c (j / 2)) (c (j / 2 + 1))) :
    UnitStep (dpt c j) (dpt c (j + 1)) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 2 * i / 2 = i by omega] at h
    rw [dpt_even, show 2 * i + 1 = 2 * i + 1 from rfl, dpt_odd]
    exact (unitStep_dbl_midP h).1
  · rw [show (2 * i + 1) / 2 = i by omega] at h
    rw [dpt_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, dpt_even]
    exact (unitStep_dbl_midP h).2

theorem arc_steps (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j + 1 < a + n → Nbr (c (j / 2)) (c (j / 2 + 1))) :
    (arc c a n).Steps := by
  intro i hi
  rw [arc_n] at hi
  simp only [arc_f, show a + (i + 1) = a + i + 1 by omega]
  exact dpt_step c (a + i) (hadj _ (by omega) (by omega))

/-- Two equal doubled points: both cells (equal), or both midpoints of the same edge. -/
theorem dpt_eq (c : ℕ → MW17.Pos) {j j' : ℕ} (hj : Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hj' : Nbr (c (j' / 2)) (c (j' / 2 + 1))) (h : dpt c j = dpt c j') :
    (∃ i i', j = 2 * i ∧ j' = 2 * i' ∧ c i = c i') ∨
      (∃ i i', j = 2 * i + 1 ∧ j' = 2 * i' + 1 ∧
        ((c i = c i' ∧ c (i + 1) = c (i' + 1)) ∨ (c i = c (i' + 1) ∧ c (i + 1) = c i'))) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j' with ⟨i', rfl | rfl⟩
  · rw [dpt_even, dpt_even] at h
    exact Or.inl ⟨i, i', rfl, rfl, dbl_inj h⟩
  · rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_even, dpt_odd] at h
    exact absurd h (dbl_ne_midP hj')
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [dpt_odd, dpt_even] at h
    exact absurd h.symm (dbl_ne_midP hj)
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_odd, dpt_odd] at h
    exact Or.inr ⟨i, i', rfl, rfl, midP_inj hj hj' h⟩

/-- An arc of a cell sequence without repeated cells has no repeated point. -/
theorem arc_inj (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j < a + n → Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hinj : ∀ i i', a ≤ 2 * i + 1 → 2 * i ≤ a + n → a ≤ 2 * i' + 1 → 2 * i' ≤ a + n →
      c i = c i' → i = i') :
    (arc c a n).Inj := by
  intro u hu v hv h
  rw [arc_n] at hu hv
  simp only [arc_f] at h
  rcases dpt_eq c (hadj _ (by omega) (by omega)) (hadj _ (by omega) (by omega)) h with
    ⟨i, i', e1, e2, hc⟩ | ⟨i, i', e1, e2, hc | hc⟩
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc
    omega
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc.1
    omega
  · have h1 := hinj i (i' + 1) (by omega) (by omega) (by omega) (by omega) hc.1
    have h2 := hinj (i + 1) i' (by omega) (by omega) (by omega) (by omega) hc.2
    omega

/-! ## Side constancy along runs and parity facts -/

theorem vp_vert (w : ClosedWalk) (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    (hoff : ∀ i ≤ n, ¬ w.Visits (x, y0 + σ * i)) :
    w.vertexParity (x, y0 + σ * n) = w.vertexParity (x, y0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih (fun i hi => hoff i (by omega))]
    refine (w.vertexParity_eq_of_unitStep ?_ (hoff n (by omega)) (hoff (n + 1) le_rfl)).symm
    rw [show y0 + σ * ((n + 1 : ℕ) : ℤ) = (y0 + σ * n) + σ by push_cast; ring]
    exact unitStep_vert _ _ _ hσ

/-- On a simple closed walk all right cells have the same parity. -/
theorem rightParity_eq (w : ClosedWalk) (hs : w.IsSimple) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (rightCell (w.vertex j) (w.vertex (j + 1))) := by
  rw [hs.rightCell_parity hi, hs.rightCell_parity hj, hs.leftCell_parity_const i hi,
    hs.leftCell_parity_const j hj]

/-- Below-the-curve version of (LP): a dual cell below every vertex has parity 0. -/
theorem parity_eq_zero_of_below (w : ClosedWalk) {H : ℤ}
    (hhigh : ∀ j ≤ w.length, H ≤ (w.vertex j).2) (c : Cell) (hc : c.2 < H) : w.parity c = 0 :=
  parity_eq_zero_of_ray w c c.1 (Or.inl rfl) (fun j hj _ => lt_of_lt_of_le hc (hhigh j hj))

end MW17.Curve
