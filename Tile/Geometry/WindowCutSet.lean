/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Checked 2026-11-10 (realplane stage, mw17-sync-check): 54 theorems, standard axioms only.
controller fixed four small
elaboration errors (Bool notation parenthesization, rfl/explicit proofs for Set membership,
`Window.shore halfPlane` in place of dot notation). Statements unchanged.
-/
import Tile.Geometry.Reachability
import Tile.Geometry.Planar.CycleParity

/-!
# MPSTWW14 windows and grid cut-sets

Source: docs/paper/T1IU.txt at the source pin above, lines 627-628:

"Definition 3.1. A window w is a set of edges forming a cut-set in the infinite
grid graph."

Lines 630-636 discuss splitting an assembly into two configurations and allow
those configurations to be disconnected. This does not assert that the entire
residual grid has exactly two connected components. Nor does the definition
explicitly specify minimality or prohibit redundant removed edges.

We therefore distinguish:
* IsCutSet: deletion disconnects the grid (the weak deletion reading);
* ExactlyTwo: the residual grid has exactly two reachability classes;
* NoRedundantEdges: every removed edge joins distinct residual classes.

An exact Boolean boundary with nonempty shores is an IsCutSet. It has exactly
two components precisely when both full-grid shores are connected. Conversely,
ExactlyTwo together with NoRedundantEdges gives an exact Boolean boundary.
The representing Window is unique up to Boolean complementation. Without
NoRedundantEdges the converse fails, even with exactly two components.

Planar.UnitEdge is the repository's canonical unoriented unit edge. No new
edge quotient or altered Window definition is introduced. Point coordinates
are used at scale one here, not at the scale-four tile embedding.
-/

namespace Tile.Geometry.WindowCutSet

open Planar

/-! ## Existing edge carrier and its relation to oriented faces -/

/-- The scale-one coordinate adapter from the existing planar point type. -/
def pointPosition (p : Point) : Position 2 := ![p.1, p.2]

@[simp] theorem coordinates_pointPosition (p : Point) :
    Point.ofPosition (pointPosition p) = p := by
  cases p
  rfl

@[simp] theorem pointPosition_coordinates (p : Position 2) :
    pointPosition (Point.ofPosition p) = p := by
  funext i
  fin_cases i <;> rfl

def baseVertex (e : UnitEdge) : Position 2 := pointPosition e.base

def tipVertex (e : UnitEdge) : Position 2 := pointPosition e.tip

theorem traverses_vertices (e : UnitEdge) (p q : Position 2) :
    e.Traverses (Point.ofPosition p) (Point.ofPosition q) ↔
      (p = baseVertex e ∧ q = tipVertex e) ∨
      (p = tipVertex e ∧ q = baseVertex e) := by
  constructor
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · left
      constructor
      · simpa [baseVertex] using congrArg pointPosition hp
      · simpa [tipVertex] using congrArg pointPosition hq
    · right
      constructor
      · simpa [tipVertex] using congrArg pointPosition hp
      · simpa [baseVertex] using congrArg pointPosition hq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [baseVertex, tipVertex, UnitEdge.Traverses]

theorem edge_adjacent (e : UnitEdge) :
    Adjacent (baseVertex e) (tipVertex e) := by
  apply unitStep_ofPosition_iff.mp
  cases e <;>
    simp [baseVertex, tipVertex, UnitEdge.base, UnitEdge.tip, UnitStep]

theorem traverses_adjacent {e : UnitEdge} {p q : Position 2}
    (h : e.Traverses (Point.ofPosition p) (Point.ofPosition q)) :
    Adjacent p q := by
  rcases (traverses_vertices e p q).mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact edge_adjacent e
  · exact (edge_adjacent e).symm

/-- The unoriented edge version of the existing derived boundary. -/
def edgeBoundary (w : Window 2) : Set UnitEdge :=
  {e | w (baseVertex e) ≠ w (tipVertex e)}

theorem edgeBoundary_traverses (w : Window 2) {e : UnitEdge}
    {p q : Position 2}
    (h : e.Traverses (Point.ofPosition p) (Point.ofPosition q)) :
    e ∈ edgeBoundary w ↔ w p ≠ w q := by
  rcases (traverses_vertices e p q).mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ne_comm

/-- Exact incidence bridge to Window.boundary, in either orientation. -/
theorem face_boundary_iff (w : Window 2) (f : Face 2) (e : UnitEdge)
    (h : e.Traverses (Point.ofPosition f.cell)
      (Point.ofPosition f.neighbor)) :
    f ∈ w.boundary ↔ e ∈ edgeBoundary w :=
  (edgeBoundary_traverses w h).symm

/-- Every existing oriented face has a corresponding canonical grid edge. -/
theorem face_has_edge (f : Face 2) :
    ∃ e : UnitEdge, e.Traverses (Point.ofPosition f.cell)
      (Point.ofPosition f.neighbor) := by
  apply UnitEdge.exists_traverses
  apply unitStep_ofPosition_iff.mpr
  exact Adjacent.of_step f.cell f.direction

/-- The edge set is exactly the orientation-forgetting image of the old
boundary, not a larger separator selected from a drawing. -/
theorem edgeBoundary_faces (w : Window 2) :
    edgeBoundary w =
      {e | ∃ f : Face 2, f ∈ w.boundary ∧
        e.Traverses (Point.ofPosition f.cell)
          (Point.ofPosition f.neighbor)} := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, _⟩ := Face.existsUnique_between (edge_adjacent e)
    refine ⟨f, ?_, ?_⟩
    · change w f.cell ≠ w f.neighbor
      rw [hf.1, hf.2]
      exact he
    · apply (traverses_vertices e f.cell f.neighbor).mpr
      exact Or.inl hf
  · rintro ⟨f, hf, he⟩
    exact (face_boundary_iff w f e he).mp hf

/-! ## Deletion semantics: do not conflate cuts with exact boundaries -/

/-- An undirected grid step surviving deletion of W. -/
def Survives (W : Set UnitEdge) (p q : Position 2) : Prop :=
  ∃ e : UnitEdge, e ∉ W ∧
    e.Traverses (Point.ofPosition p) (Point.ofPosition q)

/-- Finite graph reachability after deleting W. -/
def Reach (W : Set UnitEdge) : Position 2 → Position 2 → Prop :=
  Relation.ReflTransGen (Survives W)

/-- Weak deletion reading of Definition 3.1. The original grid is connected;
this predicate says that deletion has separated some pair of vertices. -/
def IsCutSet (W : Set UnitEdge) : Prop :=
  ∃ p q : Position 2, ¬ Reach W p q

/-- Exactly two connected components, expressed without choosing labels:
two inequivalent representatives whose classes cover every grid vertex. -/
def ExactlyTwo (W : Set UnitEdge) : Prop :=
  ∃ a b : Position 2, ¬ Reach W a b ∧
    ∀ p : Position 2, Reach W a p ∨ Reach W b p

/-- An edge deleted inside an already connected residual component is
redundant for the proposed boundary representation. -/
def NoRedundantEdges (W : Set UnitEdge) : Prop :=
  ∀ e ∈ W, ¬ Reach W (baseVertex e) (tipVertex e)

/-- A set of existing unit edges with the weak cut-set property. -/
abbrev PaperWindow := {W : Set UnitEdge // IsCutSet W}

/-- The separately requested two-component strengthening. -/
abbrev TwoComponentWindow := {W : Set UnitEdge // ExactlyTwo W}

/-- The strengthening admitting exact Boolean-boundary reconstruction. -/
abbrev ExactTwoComponentWindow :=
  {W : Set UnitEdge // ExactlyTwo W ∧ NoRedundantEdges W}

def Nondegenerate (w : Window 2) : Prop :=
  (w.shore false).Nonempty ∧ (w.shore true).Nonempty

def ConnectedShores (w : Window 2) : Prop :=
  ∀ s : Bool, ConnectedWithin Adjacent (w.shore s)

def swap (w : Window 2) : Window 2 := fun p => !(w p)

theorem survives_symm {W : Set UnitEdge} {p q : Position 2}
    (h : Survives W p q) : Survives W q p := by
  obtain ⟨e, he, ht⟩ := h
  exact ⟨e, he, (UnitEdge.traverses_comm e _ _).mp ht⟩

theorem reach_symm {W : Set UnitEdge} {p q : Position 2}
    (h : Reach W p q) : Reach W q p :=
  reflTransGen_symm_of_symm (fun {_ _} he => survives_symm he) h

theorem survives_edge {W : Set UnitEdge} {e : UnitEdge}
    (he : e ∉ W) : Survives W (baseVertex e) (tipVertex e) := by
  refine ⟨e, he, ?_⟩
  exact (traverses_vertices e _ _).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Removing more edges cannot create a new path. -/
theorem reach_mono {W V : Set UnitEdge} (hWV : W ⊆ V)
    {p q : Position 2} (h : Reach V p q) : Reach W p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, he, ht⟩ := hstep
      exact ih.tail ⟨e, fun hw => he (hWV hw), ht⟩

theorem cutSet_mono {W V : Set UnitEdge} (hWV : W ⊆ V)
    (h : IsCutSet W) : IsCutSet V := by
  obtain ⟨p, q, hpq⟩ := h
  exact ⟨p, q, fun hr => hpq (reach_mono hWV hr)⟩

theorem exactlyTwo_isCutSet {W : Set UnitEdge}
    (h : ExactlyTwo W) : IsCutSet W := by
  obtain ⟨a, b, hab, _⟩ := h
  exact ⟨a, b, hab⟩

/-! ## Forward bridge and the precise role of shore connectivity -/

theorem survives_boundary_iff (w : Window 2) (p q : Position 2) :
    Survives (edgeBoundary w) p q ↔ Adjacent p q ∧ w p = w q := by
  constructor
  · rintro ⟨e, he, ht⟩
    refine ⟨traverses_adjacent ht, ?_⟩
    by_contra hne
    exact he ((edgeBoundary_traverses w ht).mpr hne)
  · rintro ⟨hadj, heq⟩
    obtain ⟨e, ht⟩ := UnitEdge.exists_traverses
      (unitStep_ofPosition_iff.mpr hadj)
    exact ⟨e, fun he => ((edgeBoundary_traverses w ht).mp he) heq, ht⟩

theorem reach_boundary_eq (w : Window 2) {p q : Position 2}
    (h : Reach (edgeBoundary w) p q) : w p = w q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      exact ih.trans ((survives_boundary_iff w _ _).mp hstep).2

/-- A residual path is an ordinary grid path within its starting shore. -/
theorem reach_boundary_in_shore (w : Window 2) {p q : Position 2}
    (h : Reach (edgeBoundary w) p q) :
    Relation.ReflTransGen (RestrictedEdge Adjacent (w.shore (w p))) p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hprefix hstep ih =>
      have hpy := reach_boundary_eq w hprefix
      obtain ⟨hadj, hyz⟩ := (survives_boundary_iff w y z).mp hstep
      exact ih.tail ⟨hpy.symm, hyz.symm.trans hpy.symm, hadj⟩

theorem connectedShores_iff (w : Window 2) :
    ConnectedShores w ↔
      ∀ p q : Position 2, w p = w q → Reach (edgeBoundary w) p q := by
  constructor
  · intro hc p q hpq
    have hr := hc (w p) (show p ∈ w.shore (w p) from rfl)
      (show q ∈ w.shore (w p) from hpq.symm)
    have hm : RestrictedEdge Adjacent (w.shore (w p)) ≤
        Survives (edgeBoundary w) := by
      intro x y hxy
      exact (survives_boundary_iff w x y).mpr
        ⟨hxy.2.2, hxy.1.trans hxy.2.1.symm⟩
    exact Relation.ReflTransGen.mono hm p q hr
  · intro hc s p hp q hq
    have hp' : w p = s := hp
    have hq' : w q = s := hq
    have hr := reach_boundary_in_shore w (hc p q (hp'.trans hq'.symm))
    simpa only [hp'] using hr

/-- Both nonempty shores suffice for the weak paper cut-set property;
connectivity of the individual shores is not needed for this direction. -/
theorem boundary_isCutSet (w : Window 2) (hn : Nondegenerate w) :
    IsCutSet (edgeBoundary w) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hn
  refine ⟨p, q, ?_⟩
  intro hr
  have heq := reach_boundary_eq w hr
  change w p = false at hp
  change w q = true at hq
  rw [hp, hq] at heq
  cases heq

/-- Every nondegenerate repository Window gives a cut-set on the paper's
edge carrier. -/
def paperWindowOfWindow (w : Window 2) (hn : Nondegenerate w) : PaperWindow :=
  ⟨edgeBoundary w, boundary_isCutSet w hn⟩

/-- Exact criterion for the stronger, two-connected-components reading. -/
theorem boundary_exactlyTwo_iff (w : Window 2) (hn : Nondegenerate w) :
    ExactlyTwo (edgeBoundary w) ↔ ConnectedShores w := by
  rw [connectedShores_iff]
  constructor
  · rintro ⟨a, b, _hab, cover⟩
    have hcolors : w a ≠ w b := by
      intro heq
      have hall : ∀ p, w p = w a := by
        intro p
        rcases cover p with hp | hp
        · exact (reach_boundary_eq w hp).symm
        · exact (reach_boundary_eq w hp).symm.trans heq.symm
      obtain ⟨⟨f, hf⟩, ⟨t, ht⟩⟩ := hn
      have hft := (hall f).trans (hall t).symm
      change w f = false at hf
      change w t = true at ht
      rw [hf, ht] at hft
      cases hft
    intro p q hpq
    rcases cover p with hp | hp <;> rcases cover q with hq | hq
    · exact (reach_symm hp).trans hq
    · exact (hcolors ((reach_boundary_eq w hp).trans
        (hpq.trans (reach_boundary_eq w hq).symm))).elim
    · exact (hcolors ((reach_boundary_eq w hq).trans
        (hpq.symm.trans (reach_boundary_eq w hp).symm))).elim
    · exact (reach_symm hp).trans hq
  · intro hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hn
    change w a = false at ha
    change w b = true at hb
    refine ⟨a, b, ?_, ?_⟩
    · intro hr
      have heq := reach_boundary_eq w hr
      rw [ha, hb] at heq
      cases heq
    · intro p
      cases hp : w p with
      | false => exact Or.inl (hc a p (ha.trans hp.symm))
      | true => exact Or.inr (hc b p (hb.trans hp.symm))

/-- No edge of an exact Boolean boundary is internal to a residual component. -/
theorem boundary_noRedundantEdges (w : Window 2) :
    NoRedundantEdges (edgeBoundary w) := by
  intro e he hr
  exact he (reach_boundary_eq w hr)

/-! ## The converse: component coloring, subset versus equality -/

/-- Color precisely the component of a true, and all other components false. -/
noncomputable def componentWindow (W : Set UnitEdge) (a : Position 2) :
    Window 2 := by
  classical
  exact fun p => decide (Reach W a p)

theorem componentWindow_eq_of_reach (W : Set UnitEdge) (a : Position 2)
    {p q : Position 2} (h : Reach W p q) :
    componentWindow W a p = componentWindow W a q := by
  classical
  have hi : Reach W a p ↔ Reach W a q :=
    ⟨fun hp => hp.trans h, fun hq => hq.trans (reach_symm h)⟩
  simp [componentWindow, hi]

/-- For an arbitrary deletion set, component coloring gives only inclusion.
The omitted deleted edges are precisely the possible redundant ones. -/
theorem component_boundary_subset (W : Set UnitEdge) (a : Position 2) :
    edgeBoundary (componentWindow W a) ⊆ W := by
  intro e he
  by_contra hnot
  exact he (componentWindow_eq_of_reach W a
    (Relation.ReflTransGen.single (survives_edge hnot)))

theorem componentWindow_nondegenerate {W : Set UnitEdge}
    {a b : Position 2} (hab : ¬ Reach W a b) :
    Nondegenerate (componentWindow W a) := by
  classical
  constructor
  · refine ⟨b, ?_⟩
    change componentWindow W a b = false
    simp [componentWindow, hab]
  · refine ⟨a, ?_⟩
    change componentWindow W a a = true
    have haa : Reach W a a := Relation.ReflTransGen.refl
    simp [componentWindow, haa]

/-- The sharp general deletion-cut correspondence: some exact nontrivial
Boolean boundary is contained in W, not necessarily equal to W. -/
theorem cutSet_iff_contains_boundary (W : Set UnitEdge) :
    IsCutSet W ↔ ∃ w : Window 2,
      Nondegenerate w ∧ edgeBoundary w ⊆ W := by
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨componentWindow W a, componentWindow_nondegenerate hab,
      component_boundary_subset W a⟩
  · rintro ⟨w, hn, hsub⟩
    exact cutSet_mono hsub (boundary_isCutSet w hn)

/-- When two component representatives cover the grid, equality of the
component color is exactly residual reachability. -/
theorem componentWindow_eq_iff (W : Set UnitEdge) (a b : Position 2)
    (cover : ∀ p, Reach W a p ∨ Reach W b p) (p q : Position 2) :
    componentWindow W a p = componentWindow W a q ↔ Reach W p q := by
  classical
  constructor
  · intro heq
    by_cases hp : Reach W a p
    · have hq : Reach W a q := by
        by_contra hq
        simp [componentWindow, hp, hq] at heq
      exact (reach_symm hp).trans hq
    · have hq : ¬ Reach W a q := by
        intro hq
        simp [componentWindow, hp, hq] at heq
      exact (reach_symm ((cover p).resolve_left hp)).trans
        ((cover q).resolve_left hq)
  · exact componentWindow_eq_of_reach W a

/-- Reconstruction of every deleted edge needs the no-redundancy condition. -/
theorem component_boundary_eq (W : Set UnitEdge) (a b : Position 2)
    (cover : ∀ p, Reach W a p ∨ Reach W b p)
    (hnr : NoRedundantEdges W) :
    edgeBoundary (componentWindow W a) = W := by
  apply Set.Subset.antisymm (component_boundary_subset W a)
  intro e he
  change componentWindow W a (baseVertex e) ≠
    componentWindow W a (tipVertex e)
  intro heq
  exact hnr e he ((componentWindow_eq_iff W a b cover _ _).mp heq)

/-- Necessary and sufficient conditions for an exact two-component bridge. -/
theorem twoComponent_correspondence (W : Set UnitEdge) :
    (ExactlyTwo W ∧ NoRedundantEdges W) ↔
      ∃ w : Window 2, Nondegenerate w ∧ ConnectedShores w ∧
        edgeBoundary w = W := by
  constructor
  · rintro ⟨⟨a, b, hab, cover⟩, hnr⟩
    let w := componentWindow W a
    have hn : Nondegenerate w := componentWindow_nondegenerate hab
    have heq : edgeBoundary w = W := component_boundary_eq W a b cover hnr
    have ht : ExactlyTwo (edgeBoundary w) := by
      rw [heq]
      exact ⟨a, b, hab, cover⟩
    exact ⟨w, hn, (boundary_exactlyTwo_iff w hn).mp ht, heq⟩
  · rintro ⟨w, hn, hc, rfl⟩
    exact ⟨(boundary_exactlyTwo_iff w hn).mpr hc,
      boundary_noRedundantEdges w⟩

/-! ## Full-grid connectivity and uniqueness, even for disconnected shores -/

private theorem intervalWalk {α : Type*} (R : α → α → Prop)
    (f : ℤ → α) {a b : ℤ} (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → R (f t) (f (t + 1))) :
    Relation.ReflTransGen R (f a) (f b) := by
  have walk : ∀ n : ℕ, a + (n : ℤ) ≤ b →
      Relation.ReflTransGen R (f a) (f (a + (n : ℤ))) := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa using (Relation.ReflTransGen.refl :
          Relation.ReflTransGen R (f a) (f a))
    | succ n ih =>
        intro hn
        have hprefix := ih (by omega)
        have hlast := hstep (a + (n : ℤ)) (by omega) (by omega)
        simpa only [Nat.cast_succ, add_assoc] using hprefix.tail hlast
  have hcast : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [hcast] using walk (b - a).toNat (by omega)

private theorem intervalWalkAny {α : Type*} (R : α → α → Prop)
    (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    (f : ℤ → α) (a b : ℤ)
    (hstep : ∀ t, min a b ≤ t → t < max a b → R (f t) (f (t + 1))) :
    Relation.ReflTransGen R (f a) (f b) := by
  by_cases hab : a ≤ b
  · apply intervalWalk R f hab
    intro t ht ht'
    exact hstep t (by simpa [min_eq_left hab] using ht)
      (by simpa [max_eq_right hab] using ht')
  · have hba : b ≤ a := by omega
    apply reflTransGen_symm_of_symm hsymm
    apply intervalWalk R f hba
    intro t ht ht'
    exact hstep t (by simpa [min_eq_right hba] using ht)
      (by simpa [max_eq_left hba] using ht')

private theorem horizontalAdjacent (x y : ℤ) :
    Adjacent (pointPosition (x, y)) (pointPosition (x + 1, y)) := by
  apply unitStep_ofPosition_iff.mp
  simp [UnitStep]

private theorem verticalAdjacent (x y : ℤ) :
    Adjacent (pointPosition (x, y)) (pointPosition (x, y + 1)) := by
  apply unitStep_ofPosition_iff.mp
  simp [UnitStep]

/-- The ambient four-neighbour grid, before deletion, is connected. -/
theorem grid_reach (p q : Position 2) :
    Relation.ReflTransGen Adjacent p q := by
  have hx := intervalWalkAny Adjacent
    (fun {_ _} h => Adjacent.symm h)
    (fun x : ℤ => pointPosition (x, p 1)) (p 0) (q 0)
    (fun x _ _ => horizontalAdjacent x (p 1))
  have hy := intervalWalkAny Adjacent
    (fun {_ _} h => Adjacent.symm h)
    (fun y : ℤ => pointPosition (q 0, y)) (p 1) (q 1)
    (fun y _ _ => verticalAdjacent (q 0) y)
  have hp : pointPosition (p 0, p 1) = p := pointPosition_coordinates p
  have hq : pointPosition (q 0, q 1) = q := pointPosition_coordinates q
  simpa only [hp, hq] using hx.trans hy

@[simp] theorem edgeBoundary_swap (w : Window 2) :
    edgeBoundary (swap w) = edgeBoundary w := by
  ext e
  change ((!(w (baseVertex e))) ≠ (!(w (tipVertex e)))) ↔
    w (baseVertex e) ≠ w (tipVertex e)
  cases w (baseVertex e) <;> cases w (tipVertex e) <;> decide

/-- An exact boundary determines every Boolean shore assignment up to
complementation. Connectedness of the individual shores is unnecessary. -/
theorem same_boundary_iff (u v : Window 2) :
    edgeBoundary u = edgeBoundary v ↔ u = v ∨ u = swap v := by
  constructor
  · intro hbound
    have localAgreement {p q : Position 2} (hpq : Adjacent p q) :
        (u p = v p ↔ u q = v q) := by
      obtain ⟨e, he⟩ := UnitEdge.exists_traverses
        (unitStep_ofPosition_iff.mpr hpq)
      have hm : e ∈ edgeBoundary u ↔ e ∈ edgeBoundary v := by rw [hbound]
      have hc : (u p ≠ u q) ↔ (v p ≠ v q) :=
        (edgeBoundary_traverses u he).symm.trans
          (hm.trans (edgeBoundary_traverses v he))
      cases hup : u p <;> cases hvp : v p <;>
        cases huq : u q <;> cases hvq : v q <;> simp_all
    let root : Position 2 := pointPosition (0, 0)
    have agreement : ∀ p, (u root = v root ↔ u p = v p) := by
      intro p
      have hr := grid_reach root p
      induction hr with
      | refl => exact Iff.rfl
      | tail _ hstep ih => exact ih.trans (localAgreement hstep)
    by_cases hroot : u root = v root
    · left
      funext p
      exact (agreement p).mp hroot
    · right
      funext p
      have hne : u p ≠ v p := fun h => hroot ((agreement p).mpr h)
      change u p = !(v p)
      cases hup : u p <;> cases hvp : v p <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact edgeBoundary_swap v

/-- Packaged converse and uniqueness for exact two-component cut-sets. -/
theorem exactTwoComponent_unique (W : Set UnitEdge)
    (ht : ExactlyTwo W) (hnr : NoRedundantEdges W) :
    ∃ w : Window 2, Nondegenerate w ∧ ConnectedShores w ∧
      edgeBoundary w = W ∧
      ∀ v : Window 2, edgeBoundary v = W → v = w ∨ v = swap w := by
  obtain ⟨w, hn, hc, heq⟩ := (twoComponent_correspondence W).mp ⟨ht, hnr⟩
  exact ⟨w, hn, hc, heq, fun v hv =>
    (same_boundary_iff v w).mp (hv.trans heq.symm)⟩

/-! ## Counterexamples to omitted hypotheses -/

namespace Examples

/-- A genuine vertical half-plane window: true on x <= 0. -/
def halfPlane (p : Position 2) : Bool := decide (p 0 ≤ 0)

theorem halfPlane_nondegenerate : Nondegenerate halfPlane := by
  refine ⟨⟨pointPosition (1, 0), ?_⟩, ⟨pointPosition (0, 0), ?_⟩⟩ <;>
    exact rfl

theorem halfPlane_connectedShores : ConnectedShores halfPlane := by
  intro s p hp q hq
  change halfPlane p = s at hp
  change halfPlane q = s at hq
  have hinterval : ∀ x : ℤ, min (p 0) (q 0) ≤ x →
      x ≤ max (p 0) (q 0) → halfPlane (pointPosition (x, p 1)) = s := by
    intro x hlo hhi
    cases s with
    | false =>
        have hp' : ¬p 0 ≤ 0 := by simpa [halfPlane] using hp
        have hq' : ¬q 0 ≤ 0 := by simpa [halfPlane] using hq
        have hx : ¬x ≤ 0 := by omega
        simp [halfPlane, pointPosition, hx]
    | true =>
        have hp' : p 0 ≤ 0 := by simpa [halfPlane] using hp
        have hq' : q 0 ≤ 0 := by simpa [halfPlane] using hq
        have hx : x ≤ 0 := by omega
        simp [halfPlane, pointPosition, hx]
  have hs : ∀ ⦃a b⦄,
      RestrictedEdge Adjacent (Window.shore halfPlane s) a b →
      RestrictedEdge Adjacent (Window.shore halfPlane s) b a := by
    intro a b h
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  have hx := intervalWalkAny
    (RestrictedEdge Adjacent (Window.shore halfPlane s)) hs
    (fun x : ℤ => pointPosition (x, p 1)) (p 0) (q 0) (by
      intro x hlo hhi
      exact ⟨hinterval x hlo (by omega),
        hinterval (x + 1) (by omega) (by omega), horizontalAdjacent x (p 1)⟩)
  have hy := intervalWalkAny
    (RestrictedEdge Adjacent (Window.shore halfPlane s)) hs
    (fun y : ℤ => pointPosition (q 0, y)) (p 1) (q 1) (by
      intro y _ _
      refine ⟨?_, ?_, verticalAdjacent (q 0) y⟩
      · change decide (q 0 ≤ 0) = s
        exact hq
      · change decide (q 0 ≤ 0) = s
        exact hq)
  have hp' : pointPosition (p 0, p 1) = p := pointPosition_coordinates p
  have hq' : pointPosition (q 0, q 1) = q := pointPosition_coordinates q
  simpa only [hp', hq'] using hx.trans hy

theorem halfPlane_exactlyTwo : ExactlyTwo (edgeBoundary halfPlane) :=
  (boundary_exactlyTwo_iff halfPlane halfPlane_nondegenerate).mpr
    halfPlane_connectedShores

/-- One extra internal edge on the right of the wall. -/
def extraEdge : UnitEdge := .vertical (1, 0)

def redundantCut : Set UnitEdge := insert extraEdge (edgeBoundary halfPlane)

/-- A finite arithmetic certificate for the three surviving square edges. -/
theorem detour_edges_retained :
    UnitEdge.horizontal (1, 0) ∉ redundantCut ∧
      UnitEdge.vertical (2, 0) ∉ redundantCut ∧
      UnitEdge.horizontal (1, 1) ∉ redundantCut := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases h with h | h <;>
    first
    | exact absurd h (by decide)
    | exact (show _ ≠ _ from h) (by decide)

/-- The removed edge's endpoints remain joined by three edges:
(1,0) -> (2,0) -> (2,1) -> (1,1). -/
theorem redundant_detour :
    Reach redundantCut (baseVertex extraEdge) (tipVertex extraEdge) := by
  have ha : Survives redundantCut
      (pointPosition (1, 0)) (pointPosition (2, 0)) :=
    ⟨.horizontal (1, 0), detour_edges_retained.1, by decide⟩
  have hb : Survives redundantCut
      (pointPosition (2, 0)) (pointPosition (2, 1)) :=
    ⟨.vertical (2, 0), detour_edges_retained.2.1, by decide⟩
  have hc : Survives redundantCut
      (pointPosition (2, 1)) (pointPosition (1, 1)) :=
    ⟨.horizontal (1, 1), detour_edges_retained.2.2, by decide⟩
  exact (Relation.ReflTransGen.single ha).tail hb |>.tail hc

end Examples

/-- Deleting an edge with a surviving detour does not change reachability. -/
theorem insert_reach_iff (W : Set UnitEdge) (e : UnitEdge)
    (hdetour : Reach (insert e W) (baseVertex e) (tipVertex e))
    (p q : Position 2) : Reach (insert e W) p q ↔ Reach W p q := by
  constructor
  · exact reach_mono (by intro f hf; exact Or.inr hf)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        obtain ⟨f, hf, ht⟩ := hstep
        by_cases hfe : f = e
        · subst f
          rcases (traverses_vertices e _ _).mp ht with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih.trans hdetour
          · exact ih.trans (reach_symm hdetour)
        · apply ih.tail
          refine ⟨f, ?_, ht⟩
          rintro (h | h)
          · exact hfe h
          · exact hf h

namespace Examples

/-- The extra internal deletion leaves exactly the same two components. -/
theorem redundantCut_exactlyTwo : ExactlyTwo redundantCut := by
  obtain ⟨a, b, hab, cover⟩ := halfPlane_exactlyTwo
  have hi := insert_reach_iff (edgeBoundary halfPlane) extraEdge redundant_detour
  refine ⟨a, b, fun h => hab ((hi a b).mp h), ?_⟩
  intro p
  rcases cover p with hp | hp
  · exact Or.inl ((hi a p).mpr hp)
  · exact Or.inr ((hi b p).mpr hp)

/-- Nevertheless this edge set cannot be any Boolean boundary. -/
theorem redundantCut_not_boundary :
    ¬ ∃ w : Window 2, edgeBoundary w = redundantCut := by
  rintro ⟨w, hw⟩
  have hn := boundary_noRedundantEdges w
  rw [hw] at hn
  exact hn extraEdge (by simp [redundantCut]) redundant_detour

/-- Explicit refutation of the requested converse without exactness. -/
theorem two_components_do_not_imply_boundary :
    ExactlyTwo redundantCut ∧ IsCutSet redundantCut ∧
      ¬ ∃ w : Window 2, edgeBoundary w = redundantCut :=
  ⟨redundantCut_exactlyTwo, exactlyTwo_isCutSet redundantCut_exactlyTwo,
    redundantCut_not_boundary⟩

/-- A nondegenerate Boolean window whose residual graph has far more than
two components: the checkerboard deletes every unit edge. -/
def alternating (p : Position 2) : Bool := decide ((p 0 + p 1) % 2 = 0)

theorem alternating_nondegenerate : Nondegenerate alternating := by
  refine ⟨⟨pointPosition (1, 0), ?_⟩, ⟨pointPosition (0, 0), ?_⟩⟩ <;>
    exact rfl

theorem alternating_boundary : edgeBoundary alternating = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  cases e with
  | horizontal b =>
      change decide ((b.1 + b.2) % 2 = 0) ≠
        decide ((b.1 + 1 + b.2) % 2 = 0)
      by_cases h : (b.1 + b.2) % 2 = 0
      · have hn : (b.1 + 1 + b.2) % 2 ≠ 0 := by omega
        simp [h, hn]
      · have hn : (b.1 + 1 + b.2) % 2 = 0 := by omega
        simp [h, hn]
  | vertical b =>
      change decide ((b.1 + b.2) % 2 = 0) ≠
        decide ((b.1 + (b.2 + 1)) % 2 = 0)
      by_cases h : (b.1 + b.2) % 2 = 0
      · have hn : (b.1 + (b.2 + 1)) % 2 ≠ 0 := by omega
        simp [h, hn]
      · have hn : (b.1 + (b.2 + 1)) % 2 = 0 := by omega
        simp [h, hn]

theorem reach_all_edges_iff (p q : Position 2) :
    Reach Set.univ p q ↔ p = q := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
        obtain ⟨e, he, _⟩ := hstep
        exact (he (Set.mem_univ e)).elim
  · rintro rfl
    exact Relation.ReflTransGen.refl

theorem all_edges_not_exactlyTwo : ¬ ExactlyTwo (Set.univ : Set UnitEdge) := by
  rintro ⟨a, b, _hab, cover⟩
  let p : Position 2 := pointPosition (max (a 0) (b 0) + 1, 0)
  rcases cover p with hp | hp
  · have heq := congrArg (fun v : Position 2 => v 0)
      ((reach_all_edges_iff a p).mp hp)
    change a 0 = max (a 0) (b 0) + 1 at heq
    omega
  · have heq := congrArg (fun v : Position 2 => v 0)
      ((reach_all_edges_iff b p).mp hp)
    change b 0 = max (a 0) (b 0) + 1 at heq
    omega

theorem nonempty_shores_do_not_imply_two_components :
    Nondegenerate alternating ∧ IsCutSet (edgeBoundary alternating) ∧
      ¬ ExactlyTwo (edgeBoundary alternating) := by
  refine ⟨alternating_nondegenerate,
    boundary_isCutSet alternating alternating_nondegenerate, ?_⟩
  rw [alternating_boundary]
  exact all_edges_not_exactlyTwo

/-- A constant predicate is a Window but is not a nontrivial cut-set. -/
theorem constant_window_not_cutSet :
    ¬ IsCutSet (edgeBoundary (fun _ : Position 2 => false)) := by
  rintro ⟨p, q, hpq⟩
  apply hpq
  have hr := grid_reach p q
  have hm : Adjacent ≤ Survives (edgeBoundary (fun _ : Position 2 => false)) := by
    intro a b hab
    exact (survives_boundary_iff (fun _ : Position 2 => false) a b).mpr
      ⟨hab, rfl⟩
  exact Relation.ReflTransGen.mono hm p q hr

end Examples

end Tile.Geometry.WindowCutSet
