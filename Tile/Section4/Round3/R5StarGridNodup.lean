/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Pairwise distinct cells of a column grid (colored one-step proof §4.6, generic part)

The SELECT continuation, the CBP phases, the nine FUP passes and the FAN of a delivery list
are *levels*: level `ℓ` sits at `y`-offset `17 ℓ`, and inside a level every piece is a
*column component* placed at the anchor shift `X a = (32 a, 0, 0)` of a column `a < L`.
Every level has the same shape (`LevelData.cells`):

* a station `S (β a)` at every column `a`, chosen by the column's bits `β a`;
* the last-column component `Lst` at `L - 1`;
* the not-last component `NL` at the columns `L - 2, …, 0`;
* the first-column component `Fst` at `0`.

Every component lies in the box `InBox` (`x ∈ [-3,32]`, `y ∈ [-1,25]`, `z ∈ [-44,18]`), so
two components can meet only when their columns differ by at most one, and two levels only
when they are consecutive.  The finitely many remaining comparisons are a windowed linear
check `disjB` with proved soundness (`disjB_sound`), bundled per level (`LevelData.ok`) and
per consecutive pair of levels (`pairOK`, with the bit coupling `couple` of the shared column).

* `LevelData.cells_nodup`: the cells of one level are pairwise distinct;
* `pair_disjoint`: the cells of consecutive levels are disjoint;
* `nodup_levels`: a chain of levels at consecutive `y`-levels is pairwise distinct.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarGridNodup

/-- Local lattice points. -/
abbrev Pt := ℤ × ℤ × ℤ

/-! ## 1. The box and the windowed check -/

/-- The local box of every column component. -/
def InBox (p : Pt) : Prop :=
  -3 ≤ p.1 ∧ p.1 ≤ 32 ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 25 ∧ -44 ≤ p.2.2 ∧ p.2.2 ≤ 18

instance (p : Pt) : Decidable (InBox p) := by unfold InBox; infer_instance

/-- Every point of the list is in the box. -/
def boxB (A : List Pt) : Bool := A.all fun p => decide (InBox p)

theorem boxB_mem {A : List Pt} (h : boxB A = true) {p : Pt} (hp : p ∈ A) : InBox p := by
  have := List.all_eq_true.mp h p hp
  simpa using this

/-- **The windowed check**: no `a ∈ A` equals `b + v` with `b ∈ B`.  Only the points that can
take part in such an equation (`a - v`, resp. `b + v`, in the box) are compared. -/
def disjB (A B : List Pt) (v : Pt) : Bool :=
  (A.filter fun a => decide (InBox (a - v))).all fun a =>
    (B.filter fun b => decide (InBox (b + v))).all fun b => decide (a ≠ b + v)

theorem disjB_sound {A B : List Pt} {v : Pt} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) {a b : Pt} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b + v := by
  intro hab
  have ha' : InBox (a - v) := by
    have e : a - v = b := by rw [hab]; exact add_sub_cancel_right b v
    rw [e]; exact boxB_mem hB hb
  have hb' : InBox (b + v) := by rw [← hab]; exact boxB_mem hA ha
  have h1 := List.all_eq_true.mp h a (List.mem_filter.mpr ⟨ha, by simpa using ha'⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_filter.mpr ⟨hb, by simpa using hb'⟩)
  simp only [decide_eq_true_eq] at h2
  exact h2 hab

/-! ## 2. Anchors -/

/-- The anchor shift of column `a`. -/
def X (a : ℕ) : Pt := ((32 * (a : ℤ)), 0, 0)

@[simp] theorem X_zero : X 0 = 0 := by simp [X]

/-- The components of the columns `as`. -/
def fam (as : List ℕ) (C : ℕ → List Pt) : List Pt :=
  as.flatMap fun a => (C a).map (· + X a)

theorem mem_fam {as : List ℕ} {C : ℕ → List Pt} {p : Pt} :
    p ∈ fam as C ↔ ∃ a ∈ as, ∃ q ∈ C a, p = q + X a := by
  simp only [fam, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩

/-- Coordinates of an equation between two anchored points. -/
theorem coords {q q' w : Pt} {a b : ℕ} (e : q + X a = q' + X b + w) :
    q.1 + 32 * (a : ℤ) = q'.1 + 32 * (b : ℤ) + w.1 ∧ q.2.1 = q'.2.1 + w.2.1 ∧
      q.2.2 = q'.2.2 + w.2.2 := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e
  simp only
  omega

/-- Two boxed points at anchors more than one column apart are apart (any shift `w` with no
`x` component). -/
theorem near {q q' w : Pt} {a b : ℕ} (hq : InBox q) (hq' : InBox q') (hw : w.1 = 0)
    (e : q + X a = q' + X b + w) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨e1, -, -⟩ := coords e
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨h1', h2', -⟩ := hq'
  omega

/-- A check closes an anchored equation: `a = b + δ` gives `q = q' + (32 (b - a), 0, 0) + w`. -/
theorem close {A B : List Pt} {v w q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a) + w.1, w.2.1, w.2.2)) (e : q + X a = q' + X b + w) : False := by
  apply disjB_sound hA hB h hq hq'
  obtain ⟨e1, e2, e3⟩ := coords e
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only at e1 e2 e3
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-! ## 3. A level -/

/-- Column bits: read bit, written bit, and a variant index. -/
abbrev Bits := Bool × Bool × Fin 3

/-- **The shape of a level**: a station per column (by its bits), the last-column component,
the not-last component and the first-column component. -/
structure LevelData where
  /-- The column bits that occur. -/
  dom : List Bits
  /-- The station of a column. -/
  S : Bits → List Pt
  /-- The component at the last column. -/
  Lst : List Pt
  /-- The component at every column but the last. -/
  NL : List Pt
  /-- The component at the first column. -/
  Fst : List Pt

/-- The cells of a level of `L` columns with column bits `β`. -/
def LevelData.cells (D : LevelData) (β : ℕ → Bits) (L : ℕ) : List Pt :=
  fam (List.range L) (fun a => D.S (β a)) ++
    (D.Lst.map (· + X (L - 1)) ++ (fam (List.range (L - 1)).reverse (fun _ => D.NL) ++ D.Fst))

/-- The shift of the next column. -/
def X1 : Pt := (32, 0, 0)

/-- **The checks of one level.** -/
def LevelData.ok (D : LevelData) : Bool :=
  boxB D.Lst && boxB D.NL && boxB D.Fst &&
  decide D.Lst.Nodup && decide D.NL.Nodup && decide D.Fst.Nodup &&
  disjB D.Lst D.Fst 0 && disjB D.NL D.Fst 0 &&
  disjB D.NL D.NL X1 && disjB D.NL D.Lst X1 && disjB D.Fst D.NL X1 && disjB D.Fst D.Lst X1 &&
  D.dom.all fun d =>
    boxB (D.S d) && decide (D.S d).Nodup &&
    disjB (D.S d) D.Lst 0 && disjB (D.S d) D.NL 0 && disjB (D.S d) D.Fst 0 &&
    disjB (D.S d) D.Lst X1 && disjB (D.S d) D.NL X1 && disjB D.NL (D.S d) X1 &&
    disjB D.Fst (D.S d) X1 &&
    D.dom.all fun d' => disjB (D.S d) (D.S d') X1

/-- The unpacked checks of one level. -/
structure LevelData.OK (D : LevelData) : Prop where
  bL : boxB D.Lst = true
  bN : boxB D.NL = true
  bF : boxB D.Fst = true
  nL : D.Lst.Nodup
  nN : D.NL.Nodup
  nF : D.Fst.Nodup
  LF : disjB D.Lst D.Fst 0 = true
  NF : disjB D.NL D.Fst 0 = true
  NN1 : disjB D.NL D.NL X1 = true
  NL1 : disjB D.NL D.Lst X1 = true
  FN1 : disjB D.Fst D.NL X1 = true
  FL1 : disjB D.Fst D.Lst X1 = true
  bS : ∀ d ∈ D.dom, boxB (D.S d) = true
  nS : ∀ d ∈ D.dom, (D.S d).Nodup
  SL : ∀ d ∈ D.dom, disjB (D.S d) D.Lst 0 = true
  SN : ∀ d ∈ D.dom, disjB (D.S d) D.NL 0 = true
  SF : ∀ d ∈ D.dom, disjB (D.S d) D.Fst 0 = true
  SL1 : ∀ d ∈ D.dom, disjB (D.S d) D.Lst X1 = true
  SN1 : ∀ d ∈ D.dom, disjB (D.S d) D.NL X1 = true
  NS1 : ∀ d ∈ D.dom, disjB D.NL (D.S d) X1 = true
  FS1 : ∀ d ∈ D.dom, disjB D.Fst (D.S d) X1 = true
  SS1 : ∀ d ∈ D.dom, ∀ d' ∈ D.dom, disjB (D.S d) (D.S d') X1 = true

theorem LevelData.ok_sound {D : LevelData} (h : D.ok = true) : D.OK := by
  simp only [LevelData.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bL, bN⟩, bF⟩, nL⟩, nN⟩, nF⟩, LF⟩, NF⟩, NN1⟩, NL1⟩, FN1⟩, FL1⟩, hS⟩ := h
  exact ⟨bL, bN, bF, nL, nN, nF, LF, NF, NN1, NL1, FN1, FL1,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.1.1, fun d hd => (hS d hd).1.1.1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.2, fun d hd => (hS d hd).1.1.2,
    fun d hd => (hS d hd).1.2, fun d hd => (hS d hd).2⟩

/-- The components of a level, with the columns they occupy. -/
inductive Part | st | lst | nl | fst
  deriving DecidableEq

/-- The local list of a part at column `a`. -/
def LevelData.part (D : LevelData) (β : ℕ → Bits) : Part → ℕ → List Pt
  | .st, a => D.S (β a)
  | .lst, _ => D.Lst
  | .nl, _ => D.NL
  | .fst, _ => D.Fst

/-- The columns a part occupies. -/
def Part.Occ (L : ℕ) : Part → ℕ → Prop
  | .st, a => a < L
  | .lst, a => a = L - 1
  | .nl, a => a + 1 < L
  | .fst, a => a = 0

theorem LevelData.mem_cells {D : LevelData} {β : ℕ → Bits} {L : ℕ} {p : Pt} :
    p ∈ D.cells β L ↔ ∃ c a, c.Occ L a ∧ ∃ q ∈ D.part β c a, p = q + X a := by
  simp only [LevelData.cells, List.mem_append, mem_fam, List.mem_range, List.mem_reverse,
    List.mem_map]
  constructor
  · rintro (⟨a, ha, q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨a, ha, q, hq, rfl⟩ | hp)
    · exact ⟨.st, a, ha, q, hq, rfl⟩
    · exact ⟨.lst, L - 1, rfl, q, hq, rfl⟩
    · exact ⟨.nl, a, (by show a + 1 < L; omega), q, hq, rfl⟩
    · exact ⟨.fst, 0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  · rintro ⟨c, a, hc, q, hq, rfl⟩
    cases c
    · exact Or.inl ⟨a, hc, q, hq, rfl⟩
    · exact Or.inr (Or.inl ⟨q, hq, by rw [show a = L - 1 from hc]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, (by have : a + 1 < L := hc; omega), q, hq, rfl⟩))
    · have ha : a = 0 := hc
      subst ha
      exact Or.inr (Or.inr (Or.inr (by rw [X_zero, add_zero]; exact hq)))

theorem LevelData.part_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (c : Part) (a : ℕ) : boxB (D.part β c a) = true := by
  cases c
  · exact hD.bS _ (hβ a)
  · exact hD.bL
  · exact hD.bN
  · exact hD.bF

theorem LevelData.part_nodup {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (c : Part) (a : ℕ) : (D.part β c a).Nodup := by
  cases c
  · exact hD.nS _ (hβ a)
  · exact hD.nL
  · exact hD.nN
  · exact hD.nF

/-- **Two parts of a level meet only as the same part at the same column.** -/
theorem close0 {A B : List Pt} {v q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a), 0, 0)) (e : q + X a = q' + X b) : False := by
  apply disjB_sound hA hB h hq hq'
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e ⊢
  omega

theorem LevelData.part_apart {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') :
    c = c' ∧ a = a' := by
  have hb := D.part_box hD hβ
  have hn := near (w := 0) (boxB_mem (hb c a) hq) (boxB_mem (hb c' a') hq') rfl
    (by rw [add_zero]; exact e)
  have hbS := fun a => hD.bS _ (hβ a)
  have hSL := fun a => hD.SL _ (hβ a)
  have hSN := fun a => hD.SN _ (hβ a)
  have hSF := fun a => hD.SF _ (hβ a)
  have hSL1 := fun a => hD.SL1 _ (hβ a)
  have hSN1 := fun a => hD.SN1 _ (hβ a)
  have hNS1 := fun a => hD.NS1 _ (hβ a)
  have hFS1 := fun a => hD.FS1 _ (hβ a)
  have hSS1 := fun a b => hD.SS1 _ (hβ a) _ (hβ b)
  rcases hn with h | h | h
  · subst h
    have e' := e.symm
    have hv0 : (0 : Pt) = (32 * ((a : ℤ) - a), 0, 0) := by
      rw [sub_self, mul_zero]; rfl
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | exact ⟨rfl, rfl⟩
      | omega
      | (exfalso; first
          | exact close0 (hbS _) hD.bL (hSL _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bN (hSN _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bF (hSF _) hq hq' hv0 e
          | exact close0 hD.bL hD.bF hD.LF hq hq' hv0 e
          | exact close0 hD.bN hD.bF hD.NF hq hq' hv0 e
          | exact close0 (hbS _) hD.bL (hSL _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bN (hSN _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bF (hSF _) hq' hq hv0 e'
          | exact close0 hD.bL hD.bF hD.LF hq' hq hv0 e'
          | exact close0 hD.bN hD.bF hD.NF hq' hq hv0 e')
  · -- `a = a' + 1`: the primed part is the left one
    subst h
    have e' := e.symm
    have hv : X1 = (32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq' hq hv e'
      | exact close0 (hbS _) hD.bL (hSL1 _) hq' hq hv e'
      | exact close0 (hbS _) hD.bN (hSN1 _) hq' hq hv e'
      | exact close0 hD.bN (hbS _) (hNS1 _) hq' hq hv e'
      | exact close0 hD.bF (hbS _) (hFS1 _) hq' hq hv e'
      | exact close0 hD.bN hD.bN hD.NN1 hq' hq hv e'
      | exact close0 hD.bN hD.bL hD.NL1 hq' hq hv e'
      | exact close0 hD.bF hD.bN hD.FN1 hq' hq hv e'
      | exact close0 hD.bF hD.bL hD.FL1 hq' hq hv e'
  · -- `a' = a + 1`
    subst h
    have hv : X1 = (32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq hq' hv e
      | exact close0 (hbS _) hD.bL (hSL1 _) hq hq' hv e
      | exact close0 (hbS _) hD.bN (hSN1 _) hq hq' hv e
      | exact close0 hD.bN (hbS _) (hNS1 _) hq hq' hv e
      | exact close0 hD.bF (hbS _) (hFS1 _) hq hq' hv e
      | exact close0 hD.bN hD.bN hD.NN1 hq hq' hv e
      | exact close0 hD.bN hD.bL hD.NL1 hq hq' hv e
      | exact close0 hD.bF hD.bN hD.FN1 hq hq' hv e
      | exact close0 hD.bF hD.bL hD.FL1 hq hq' hv e

theorem fam_nodup {as : List ℕ} {C : ℕ → List Pt} (has : as.Nodup) (hC : ∀ a ∈ as, (C a).Nodup)
    (hdis : ∀ a ∈ as, ∀ b ∈ as, ∀ q ∈ C a, ∀ q' ∈ C b, q + X a = q' + X b → a = b) :
    (fam as C).Nodup := by
  unfold fam
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => (hC a ha).map (add_left_injective _), ?_⟩
  refine has.pairwise_of_forall_ne fun a ha b hb hab => ?_
  intro p hpa hpb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpa
  obtain ⟨q', hq', e⟩ := List.mem_map.mp hpb
  exact hab (hdis a ha b hb q hq q' hq' e.symm)

/-- **The cells of one level are pairwise distinct.** -/
theorem LevelData.cells_nodup {D : LevelData} (hD : D.OK) {β : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (L : ℕ) : (D.cells β L).Nodup := by
  have ap := fun {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') =>
    D.part_apart hD hβ hc hc' hq hq' e
  unfold LevelData.cells
  have hSt : (fam (List.range L) fun a => D.S (β a)).Nodup :=
    fam_nodup (List.nodup_range ..) (fun a _ => hD.nS _ (hβ a))
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .st) (c' := .st) (List.mem_range.mp ha) (List.mem_range.mp hb) hq hq' e).2)
  have hNL : (fam (List.range (L - 1)).reverse fun _ => D.NL).Nodup :=
    fam_nodup (List.nodup_reverse.mpr (List.nodup_range ..)) (fun _ _ => hD.nN)
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .nl) (c' := .nl) (a := a) (a' := b)
          (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega)
          (by have := List.mem_range.mp (List.mem_reverse.mp hb); show b + 1 < L; omega)
          hq hq' e).2)
  have hLst : (D.Lst.map (· + X (L - 1))).Nodup := hD.nL.map (add_left_injective _)
  -- membership in the four blocks as parts
  have mSt : ∀ p ∈ fam (List.range L) (fun a => D.S (β a)),
      ∃ a, Part.Occ L .st a ∧ ∃ q ∈ D.part β .st a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, List.mem_range.mp ha, q, hq, rfl⟩
  have mL : ∀ p ∈ D.Lst.map (· + X (L - 1)),
      ∃ a, Part.Occ L .lst a ∧ ∃ q ∈ D.part β .lst a, p = q + X a := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨L - 1, rfl, q, hq, rfl⟩
  have mN : ∀ p ∈ fam (List.range (L - 1)).reverse (fun _ => D.NL),
      ∃ a, Part.Occ L .nl a ∧ ∃ q ∈ D.part β .nl a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega),
      q, hq, rfl⟩
  have mF : ∀ p ∈ D.Fst, ∃ a, Part.Occ L .fst a ∧ ∃ q ∈ D.part β .fst a, p = q + X a :=
    fun p hp => ⟨0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  have dis : ∀ {c c' : Part}, c ≠ c' → ∀ {A B : List Pt},
      (∀ p ∈ A, ∃ a, Part.Occ L c a ∧ ∃ q ∈ D.part β c a, p = q + X a) →
      (∀ p ∈ B, ∃ a, Part.Occ L c' a ∧ ∃ q ∈ D.part β c' a, p = q + X a) → List.Disjoint A B := by
    intro c c' hcc A B hA hB p hpA hpB
    obtain ⟨a, ha, q, hq, rfl⟩ := hA p hpA
    obtain ⟨a', ha', q', hq', e⟩ := hB _ hpB
    exact hcc (ap ha ha' hq hq' e).1
  refine List.Nodup.append hSt (List.Nodup.append hLst (List.Nodup.append hNL hD.nF ?_) ?_) ?_
  · exact dis (c := .nl) (c' := .fst) (by decide) mN mF
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .lst) (c' := .nl) (by decide) mL mN hp h
    · exact dis (c := .lst) (c' := .fst) (by decide) mL mF hp h
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .st) (c' := .lst) (by decide) mSt mL hp h
    rcases List.mem_append.mp h with h | h
    · exact dis (c := .st) (c' := .nl) (by decide) mSt mN hp h
    · exact dis (c := .st) (c' := .fst) (by decide) mSt mF hp h

/-- Every cell of a level is a boxed point at a column `a < L` (for `1 ≤ L`). -/
theorem LevelData.cells_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) {L : ℕ} (hL : 1 ≤ L) {p : Pt} (hp : p ∈ D.cells β L) :
    ∃ a < L, ∃ q, InBox q ∧ p = q + X a := by
  obtain ⟨c, a, hc, q, hq, rfl⟩ := LevelData.mem_cells.mp hp
  refine ⟨a, ?_, q, boxB_mem (D.part_box hD hβ c a) hq, rfl⟩
  cases c <;> simp only [Part.Occ] at hc <;> omega

/-! ## 4. Consecutive levels -/

/-- The shift of the upper level's column `a + δ` relative to the lower's column `a`. -/
def V (δ dz : ℤ) : Pt := (32 * δ, 17, dz)

/-- **The checks of two consecutive levels** (`dz`: the upper level's extra `z`-offset;
`couple`: the relation of the bits of one column in the two levels). -/
def pairOK (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) : Bool :=
  -- same column
  (D.dom.all fun d => D'.dom.all fun d' => !(couple d d') || disjB (D.S d) (D'.S d') (V 0 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 0 dz) && disjB (D.S d) D'.NL (V 0 dz) &&
    disjB (D.S d) D'.Fst (V 0 dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V 0 dz) && disjB D.NL (D'.S d') (V 0 dz) &&
    disjB D.Fst (D'.S d') (V 0 dz)) &&
  disjB D.Lst D'.Lst (V 0 dz) && disjB D.Lst D'.Fst (V 0 dz) && disjB D.NL D'.NL (V 0 dz) &&
  disjB D.NL D'.Fst (V 0 dz) && disjB D.Fst D'.Lst (V 0 dz) && disjB D.Fst D'.NL (V 0 dz) &&
  disjB D.Fst D'.Fst (V 0 dz) &&
  -- the upper column one to the right: lower ∈ {S, NL, Fst}, upper ∈ {S, Lst, NL}
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V 1 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 1 dz) && disjB (D.S d) D'.NL (V 1 dz)) &&
  (D'.dom.all fun d' => disjB D.NL (D'.S d') (V 1 dz) && disjB D.Fst (D'.S d') (V 1 dz)) &&
  disjB D.NL D'.Lst (V 1 dz) && disjB D.NL D'.NL (V 1 dz) && disjB D.Fst D'.Lst (V 1 dz) &&
  disjB D.Fst D'.NL (V 1 dz) &&
  -- the upper column one to the left: lower ∈ {S, Lst, NL}, upper ∈ {S, NL, Fst}
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) && disjB D.NL (D'.S d') (V (-1) dz)) &&
  disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) && disjB D.NL D'.NL (V (-1) dz) &&
  disjB D.NL D'.Fst (V (-1) dz)

/-- The check of one pair of parts at relative column `δ`, as a Prop. -/
def PairPart (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) (β β' : ℕ → Bits)
    (c c' : Part) (a a' : ℕ) (δ : ℤ) : Prop :=
  (c = .st → c' = .st → δ = 0 → couple (β a) (β' a') = true) →
    disjB (D.part β c a) (D'.part β' c' a') (V δ dz) = true

theorem pairOK_part {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) {β β' : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (hβ' : ∀ a, β' a ∈ D'.dom) {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a)
    (hc' : c'.Occ L a') (hd : a' = a ∨ a' = a + 1 ∨ a = a' + 1) :
    PairPart D D' dz couple β β' c c' a a' ((a' : ℤ) - a) := by
  intro hcpl
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  have g2 := fun a => h2 _ (hβ a)
  have g3 := fun a => h3 _ (hβ' a)
  have g12 := fun a => h12 _ (hβ a)
  have g13 := fun a => h13 _ (hβ' a)
  have g19 := fun a => h19 _ (hβ a)
  have g20 := fun a => h20 _ (hβ' a)
  rcases hd with rfl | rfl | rfl
  · rw [sub_self]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact (g2 _).1.1 | exact (g2 _).1.2 | exact (g2 _).2
      | exact (g3 _).1.1 | exact (g3 _).1.2 | exact (g3 _).2
      | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
      | (rcases h1 _ (hβ _) _ (hβ' _) with h | h
         · rw [hcpl rfl rfl (sub_self _)] at h; exact absurd h (by decide)
         · exact h)
  · have e : (((a + 1 : ℕ) : ℤ) - a) = 1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h11 _ (hβ _) _ (hβ' _)
      | exact (g12 _).1 | exact (g12 _).2 | exact (g13 _).1 | exact (g13 _).2
      | exact h14 | exact h15 | exact h16 | exact h17
  · have e : ((a' : ℤ) - ((a' + 1 : ℕ) : ℤ)) = -1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h18 _ (hβ _) _ (hβ' _)
      | exact (g19 _).1 | exact (g19 _).2 | exact (g20 _).1 | exact (g20 _).2
      | exact h21 | exact h22 | exact h23 | exact h24

/-- The relative shift of two levels: the upper level at `(0, 17, dz)`. -/
def up (dz : ℤ) : Pt := (0, 17, dz)

/-- **Consecutive levels are disjoint**, given the bit coupling of every shared column. -/
theorem pair_disjoint {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) (hD : D.OK) (hD' : D'.OK) {β β' : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (hβ' : ∀ a, β' a ∈ D'.dom)
    (hc : ∀ a, couple (β a) (β' a) = true) (L : ℕ) :
    List.Disjoint (D.cells β L) ((D'.cells β' L).map (· + up dz)) := by
  intro p hp hp'
  obtain ⟨c, a, hca, q, hq, rfl⟩ := LevelData.mem_cells.mp hp
  obtain ⟨r, hr, e⟩ := List.mem_map.mp hp'
  obtain ⟨c', a', hca', q', hq', rfl⟩ := LevelData.mem_cells.mp hr
  have e' : q + X a = q' + X a' + up dz := e.symm
  have hb := boxB_mem (D.part_box hD hβ c a) hq
  have hb' := boxB_mem (D'.part_box hD' hβ' c' a') hq'
  have hd : a = a' ∨ a = a' + 1 ∨ a' = a + 1 := near hb hb' rfl e'
  have hd' : a' = a ∨ a' = a + 1 ∨ a = a' + 1 := by omega
  have hpp := pairOK_part h hβ hβ' hca hca' hd'
  refine close (D.part_box hD hβ c a) (D'.part_box hD' hβ' c' a') (hpp ?_) hq hq'
    (by simp [V, up]) e'
  intro h1 h2 h3
  have : a = a' := by omega
  subst this
  exact hc a

/-! ## 5. A chain of levels -/

/-- The `y` range of the level at height `m`. -/
def InLevel (m : ℕ) (p : Pt) : Prop := 17 * (m : ℤ) - 1 ≤ p.2.1 ∧ p.2.1 ≤ 17 * (m : ℤ) + 25

/-- **A chain of levels at consecutive heights is pairwise distinct**: each level is
pairwise distinct and in its height range, and consecutive levels are disjoint. -/
theorem nodup_levels : ∀ (ls : List (ℕ × List Pt)),
    (∀ x ∈ ls, x.2.Nodup ∧ ∀ p ∈ x.2, InLevel x.1 p) →
    List.IsChain (fun x y => y.1 = x.1 + 1 ∧ List.Disjoint x.2 y.2) ls →
    (ls.flatMap (·.2)).Nodup ∧
      ∀ x ∈ ls.head?, ∀ p ∈ ls.flatMap (·.2), 17 * (x.1 : ℤ) - 1 ≤ p.2.1
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | [x], h, _ => by
    refine ⟨by simpa using (h x (by simp)).1, ?_⟩
    intro y hy p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
    exact ((h _ (by simp)).2 p hp).1
  | x :: y :: rest, h, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨hxy, hdis⟩, hc'⟩ := hc
    obtain ⟨ih, ihb⟩ := nodup_levels (y :: rest) (fun z hz => h z (List.mem_cons_of_mem _ hz)) hc'
    have hx := h x (by simp)
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons]
      refine List.Nodup.append hx.1 ih ?_
      intro p hpx hpr
      have hlow := ihb y (by simp) p hpr
      rcases List.mem_flatMap.mp hpr with ⟨z, hz, hpz⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hdis hpx hpz
      · -- a later level: at height at least `y.1 + 1`
        have hxp := (hx.2 p hpx).2
        have hz' : ∀ z ∈ rest, y.1 + 1 ≤ z.1 := by
          have key : ∀ (l : List (ℕ × List Pt)) (y : ℕ × List Pt),
              List.IsChain (fun x y => y.1 = x.1 + 1 ∧ List.Disjoint x.2 y.2) (y :: l) →
              ∀ z ∈ l, y.1 + 1 ≤ z.1 := by
            intro l
            induction l with
            | nil => intro y _ z hz; simp at hz
            | cons w l ihl =>
              intro y hcw z hz
              rw [List.isChain_cons_cons] at hcw
              rcases List.mem_cons.mp hz with rfl | hz
              · omega
              · have := ihl w hcw.2 z hz
                omega
          exact key rest y hc'
        have hzl := ((h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2 p hpz).1
        have := hz' z hz
        have hzz : (17 : ℤ) * (z.1 : ℤ) ≥ 17 * ((x.1 : ℤ) + 2) := by
          have : (x.1 : ℤ) + 2 ≤ z.1 := by omega
          omega
        omega
    · intro z hz p hp
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      rw [List.flatMap_cons] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (hx.2 p hp).1
      · have := ihb y (by simp) p hp
        omega

/-! ## 6. The checks in parts

A kernel `decide` of a whole `LevelData.ok` or `pairOK` of a FAN level holds every intermediate
term of the check at once (31.8 GB for one FAN level, the build host probe 60604288; kernel memory is
bounded per declaration, lean pattern).  The parts below are the same Boolean checks,
grouped so that a level or a pair can be decided one part per declaration; `ok_of_parts` and
`pairOK_of_parts` reassemble the original checks. -/

/-- The checks of a level that involve no station. -/
def LevelData.okBase (D : LevelData) : Bool :=
  boxB D.Lst && boxB D.NL && boxB D.Fst &&
  decide D.Lst.Nodup && decide D.NL.Nodup && decide D.Fst.Nodup &&
  disjB D.Lst D.Fst 0 && disjB D.NL D.Fst 0 &&
  disjB D.NL D.NL X1 && disjB D.NL D.Lst X1 && disjB D.Fst D.NL X1 && disjB D.Fst D.Lst X1

/-- The checks of the station with bits `d` against itself and the other components. -/
def LevelData.okOwn (D : LevelData) (d : Bits) : Bool :=
  boxB (D.S d) && decide (D.S d).Nodup &&
  disjB (D.S d) D.Lst 0 && disjB (D.S d) D.NL 0 && disjB (D.S d) D.Fst 0 &&
  disjB (D.S d) D.Lst X1 && disjB (D.S d) D.NL X1 && disjB D.NL (D.S d) X1 &&
  disjB D.Fst (D.S d) X1

/-- The station with bits `d` against the stations of the next column. -/
def LevelData.okCross (D : LevelData) (d : Bits) : Bool :=
  D.dom.all fun d' => disjB (D.S d) (D.S d') X1

theorem LevelData.ok_eq_parts (D : LevelData) :
    D.ok = (D.okBase && D.dom.all fun d => D.okOwn d && D.okCross d) := rfl

theorem LevelData.ok_of_parts {D : LevelData} (h0 : D.okBase = true)
    (h : ∀ d ∈ D.dom, D.okOwn d = true ∧ D.okCross d = true) : D.ok = true := by
  rw [LevelData.ok_eq_parts, h0, Bool.true_and, List.all_eq_true]
  intro d hd
  rw [(h d hd).1, (h d hd).2]
  rfl

/-- The same-column checks of a pair that involve the lower station with bits `d`. -/
def pairSameAt (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) (d : Bits) : Bool :=
  (D'.dom.all fun d' => !(couple d d') || disjB (D.S d) (D'.S d') (V 0 dz)) &&
  (disjB (D.S d) D'.Lst (V 0 dz) && disjB (D.S d) D'.NL (V 0 dz) &&
    disjB (D.S d) D'.Fst (V 0 dz))

/-- The other same-column checks of a pair. -/
def pairSameRest (D D' : LevelData) (dz : ℤ) : Bool :=
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V 0 dz) && disjB D.NL (D'.S d') (V 0 dz) &&
    disjB D.Fst (D'.S d') (V 0 dz)) &&
  disjB D.Lst D'.Lst (V 0 dz) && disjB D.Lst D'.Fst (V 0 dz) && disjB D.NL D'.NL (V 0 dz) &&
  disjB D.NL D'.Fst (V 0 dz) && disjB D.Fst D'.Lst (V 0 dz) && disjB D.Fst D'.NL (V 0 dz) &&
  disjB D.Fst D'.Fst (V 0 dz)

/-- The checks of a pair with the upper column one to the right. -/
def pairRight (D D' : LevelData) (dz : ℤ) : Bool :=
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V 1 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 1 dz) && disjB (D.S d) D'.NL (V 1 dz)) &&
  (D'.dom.all fun d' => disjB D.NL (D'.S d') (V 1 dz) && disjB D.Fst (D'.S d') (V 1 dz)) &&
  disjB D.NL D'.Lst (V 1 dz) && disjB D.NL D'.NL (V 1 dz) && disjB D.Fst D'.Lst (V 1 dz) &&
  disjB D.Fst D'.NL (V 1 dz)

/-- The checks of a pair with the upper column one to the left. -/
def pairLeft (D D' : LevelData) (dz : ℤ) : Bool :=
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) && disjB D.NL (D'.S d') (V (-1) dz)) &&
  disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) && disjB D.NL D'.NL (V (-1) dz) &&
  disjB D.NL D'.Fst (V (-1) dz)

theorem pairOK_of_parts {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (hS : ∀ d ∈ D.dom, pairSameAt D D' dz couple d = true) (hT : pairSameRest D D' dz = true)
    (hR : pairRight D D' dz = true) (hL : pairLeft D D' dz = true) :
    pairOK D D' dz couple = true := by
  simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hS hT hR hL
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  obtain ⟨⟨⟨⟨⟨⟨⟨t3, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩ := hT
  obtain ⟨⟨⟨⟨⟨⟨r11, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩ := hR
  obtain ⟨⟨⟨⟨⟨⟨l18, l19⟩, l20⟩, l21⟩, l22⟩, l23⟩, l24⟩ := hL
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun d hd => (hS d hd).1, fun d hd => (hS d hd).2⟩, t3⟩, t4⟩,
    t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩, r11⟩, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩, l18⟩, l19⟩, l20⟩,
    l21⟩, l22⟩, l23⟩, l24⟩

end Tile.Section4.Round3.R5StarGridNodup

#print axioms Tile.Section4.Round3.R5StarGridNodup.disjB_sound
#print axioms Tile.Section4.Round3.R5StarGridNodup.LevelData.cells_nodup
#print axioms Tile.Section4.Round3.R5StarGridNodup.LevelData.cells_box
#print axioms Tile.Section4.Round3.R5StarGridNodup.pair_disjoint
#print axioms Tile.Section4.Round3.R5StarGridNodup.nodup_levels
#print axioms Tile.Section4.Round3.R5StarGridNodup.LevelData.ok_of_parts
#print axioms Tile.Section4.Round3.R5StarGridNodup.pairOK_of_parts
