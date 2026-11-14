/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalTarget

@[expose] public section


/-!
# The paper's Figure-13 side encoder and its target-side binding sets

Meunier et al., §4.2.1 (paper p. 27): at temperature one *the glue on one edge
of a tile characterizes the set of all tiles capable of binding to that edge*,
so the simulator never encodes glue identities at all.  It encodes, for each
tile `t'` of the target and each side `e`, the full list of the target's tile
types with a mark saying whether that type binds to `t'` across `e`.  Figure 13
prints the mark *before* the index: `n` for a non-binder, `y` for a binder that
is not the last one, and `f` for the last binder in the enumeration.

This module is the pure-data half of hypothesis H3 of
`Tile.Section4.Paper.C7Assembly`'s `SupertileSemantics` bundle.  It supplies:

* `bindingSet` — the target tiles that bond positively to `t'` across `e`, as a
  `Finset` cut out of the code's decoded inventory, together with
  `bindingSet_spec`, which is literally the bundle's `bindingSet_spec` field
  modulo `e := sideDir s`;
* `sideString` — the Figure-13 mark/index string of one side, with its length,
  its per-entry characterization, and the three facts that pin the `f` mark
  down: it exists exactly when the binding set is nonempty, it is unique, and
  it sits at the last binding index;
* `listOf` — the set of target tiles the printed string names, and
  `listOf_eq_bindingSet`, the encoder's correctness: reading the marks back off
  the string recovers exactly the binding set.

The bond is read in the orientation of the bundle's field: the *placed* tile's
`e` face against the anchor's opposite face, i.e. the placed tile sits at `q`
and the anchor `t'` at `q + e.step`.  The geometric bit encoding of an index
(Figure 13's binary numerals) is the gadget layer's business; here an index is
a real `Fin code.tiles.length`.

Nothing in this file is dynamic: no assembly, no producibility, no gadget.
Only the validity witness `hcode` is carried, and only because the packaged
`System` takes it; `tiles_nodup` is *not* needed anywhere, in particular not
for `listOf_eq_bindingSet`.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace SideEncoder

open ATAM Geometry Simulation

variable {targetDim : ℕ}

/-- The decoded target tile type of a canonical target code. -/
abbrev TargetTile (code : CanonicalTargetCode targetDim) : Type :=
  TileType targetDim (GluePort code.Label)

variable (code : CanonicalTargetCode targetDim)

/-! ## 1. The inventory read by index

Figure 13 enumerates `t₀, …, t_{|T|-1}`; that enumeration is the code's own
tile list, decoded entry by entry. -/

/-- The decoded tile at inventory index `j`. -/
def tileAt (j : Fin code.tiles.length) : TargetTile code :=
  code.decodeTile (code.tiles[(j : ℕ)]'j.isLt)

/-- The decoded inventory is exactly the image of the index enumeration. -/
theorem mem_tileFinset_iff (t : TargetTile code) :
    t ∈ code.tileFinset ↔ ∃ j : Fin code.tiles.length, tileAt code j = t := by
  simp only [CanonicalTargetCode.tileFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨tc, htc, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htc
    exact ⟨⟨i, hi⟩, congrArg code.decodeTile hget⟩
  · rintro ⟨j, rfl⟩
    exact ⟨code.tiles[(j : ℕ)]'j.isLt, List.getElem_mem j.isLt, rfl⟩

/-- Every enumerated index decodes into the inventory. -/
theorem tileAt_mem_tileFinset (j : Fin code.tiles.length) :
    tileAt code j ∈ code.tileFinset :=
  (mem_tileFinset_iff code (tileAt code j)).mpr ⟨j, rfl⟩

variable (hcode : code.Valid) (t' : TargetTile code) (e : Direction targetDim)

/-! ## 2. Binding across one side -/

/-- `Binds code hcode t' e t` : the target tile `t`, placed one `e`-step *away*
from the anchor `t'`, bonds to it with positive strength.  The orientation is
the one `ATAM.contribution` uses and the one `SupertileSemantics.bindingSet_spec`
demands: the placed tile's `e` face against the anchor's `e.opposite` face. -/
def Binds (t : TargetTile code) : Prop :=
  0 < bondStrength (code.system hcode).glue.interactionLaw t t' e

/-- Binding is decidable: glue strengths are list lookups and ports have
decidable equality, so the bond is a computable numeral. -/
instance instDecidableBinds (t : TargetTile code) :
    Decidable (Binds code hcode t' e t) :=
  Nat.decLt 0 (bondStrength (code.system hcode).glue.interactionLaw t t' e)

/-- `Binds` is by definition the positive-bond condition. -/
theorem binds_iff (t : TargetTile code) :
    Binds code hcode t' e t ↔
      0 < bondStrength (code.system hcode).glue.interactionLaw t t' e :=
  Iff.rfl

/-- The binding set of the anchor `t'` across side `e`: the decoded inventory
tiles that bond positively to `t'` in that orientation. -/
def bindingSet : Finset (TargetTile code) :=
  code.tileFinset.filter (Binds code hcode t' e)

/-- Raw membership in the binding set. -/
theorem mem_bindingSet (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ code.tileFinset ∧ Binds code hcode t' e t := by
  simp only [bindingSet, Finset.mem_filter]

/-- Membership in the binding set, in exactly the shape of the
`SupertileSemantics.bindingSet_spec` field. -/
theorem mem_bindingSet_iff (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ (code.system hcode).tileSet ∧
        0 < bondStrength (code.system hcode).glue.interactionLaw t t' e := by
  simp only [mem_bindingSet, CanonicalTargetCode.system_tileSet, binds_iff]

/-- **H3's target-side clause.**  A member of the binding set of `t'` across
`e` is an inventory tile of the packaged target system that bonds positively to
`t'` across `e`.  This is the `SupertileSemantics.bindingSet_spec` field with
`e := sideDir s`. -/
theorem bindingSet_spec (t : TargetTile code)
    (h : t ∈ bindingSet code hcode t' e) :
    t ∈ (code.system hcode).tileSet ∧
      0 < bondStrength (code.system hcode).glue.interactionLaw t t' e :=
  (mem_bindingSet_iff code hcode t' e t).mp h

/-- The binding set lies inside the target inventory. -/
theorem bindingSet_subset_tileSet :
    bindingSet code hcode t' e ⊆ (code.system hcode).tileSet :=
  fun _ h => ((mem_bindingSet_iff code hcode t' e _).mp h).1

/-- The inventory indices that bind, as a finite set of indices. -/
def bindingIdx : Finset (Fin code.tiles.length) :=
  Finset.univ.filter fun j => Binds code hcode t' e (tileAt code j)

/-- Membership in the index-level binding set. -/
theorem mem_bindingIdx (j : Fin code.tiles.length) :
    j ∈ bindingIdx code hcode t' e ↔ Binds code hcode t' e (tileAt code j) := by
  simp only [bindingIdx, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## 3. The Figure-13 side string -/

/-- A Figure-13 mark.  `y` is a binder that is not the last one, `f` is the
last binder, `n` is a non-binder. -/
inductive Mark
  | y
  | f
  | n
  deriving DecidableEq, Repr

/-- Some strictly later inventory index also binds; this is Figure 13's inner
`for j < k < |T|` loop, whose result is the `last` flag. -/
def LaterBinds (j : Fin code.tiles.length) : Prop :=
  ∃ k : Fin code.tiles.length, j < k ∧ Binds code hcode t' e (tileAt code k)

instance instDecidableLaterBinds (j : Fin code.tiles.length) :
    Decidable (LaterBinds code hcode t' e j) :=
  inferInstanceAs (Decidable (∃ k : Fin code.tiles.length,
    j < k ∧ Binds code hcode t' e (tileAt code k)))

/-- The Figure-13 mark printed for inventory index `j` on side `e` of `t'`. -/
def markAt (j : Fin code.tiles.length) : Mark :=
  if Binds code hcode t' e (tileAt code j) then
    if LaterBinds code hcode t' e j then Mark.y else Mark.f
  else Mark.n

/-- The Figure-13 string for one side: one mark/index entry per inventory
index, in the enumeration order, the mark printed before the index. -/
def sideString : List (Mark × Fin code.tiles.length) :=
  List.ofFn fun j => (markAt code hcode t' e j, j)

/-- The side string lists every tile type exactly once. -/
theorem sideString_length :
    (sideString code hcode t' e).length = code.tiles.length := by
  simp [sideString]

/-- The entry at index `j` is `j`'s mark paired with `j` itself. -/
theorem sideString_getElem (j : Fin code.tiles.length)
    (hj : (j : ℕ) < (sideString code hcode t' e).length) :
    (sideString code hcode t' e)[(j : ℕ)] = (markAt code hcode t' e j, j) := by
  simp [sideString]

/-- The mark component of the entry at index `j`. -/
theorem sideString_getElem_fst (j : Fin code.tiles.length)
    (hj : (j : ℕ) < (sideString code hcode t' e).length) :
    (sideString code hcode t' e)[(j : ℕ)].1 = markAt code hcode t' e j := by
  rw [sideString_getElem code hcode t' e j hj]

/-- Membership in the side string: the entries are exactly the correctly
marked indices. -/
theorem mem_sideString_iff (p : Mark × Fin code.tiles.length) :
    p ∈ sideString code hcode t' e ↔ p.1 = markAt code hcode t' e p.2 := by
  obtain ⟨m, j⟩ := p
  simp only [sideString, List.mem_ofFn, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk.symm
  · rintro rfl
    exact ⟨j, rfl, rfl⟩

/-- `n` marks exactly the non-binders. -/
theorem markAt_eq_n_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.n ↔
      ¬ Binds code hcode t' e (tileAt code j) := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- `f` marks exactly a binder with no later binder. -/
theorem markAt_eq_f_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.f ↔
      Binds code hcode t' e (tileAt code j) ∧ ¬ LaterBinds code hcode t' e j := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- `y` marks exactly a binder that some later index outranks. -/
theorem markAt_eq_y_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.y ↔
      Binds code hcode t' e (tileAt code j) ∧ LaterBinds code hcode t' e j := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- A non-`n` mark in the printed string is exactly a binding index. -/
theorem mark_ne_n_iff (j : Fin code.tiles.length)
    (hj : (j : ℕ) < (sideString code hcode t' e).length) :
    (sideString code hcode t' e)[(j : ℕ)].1 ≠ Mark.n ↔
      Binds code hcode t' e (tileAt code j) := by
  rw [sideString_getElem_fst code hcode t' e j hj]
  simp only [ne_eq, markAt_eq_n_iff, not_not]

/-- At most one `f` is printed on a side. -/
theorem f_unique (j k : Fin code.tiles.length)
    (hj : markAt code hcode t' e j = Mark.f)
    (hk : markAt code hcode t' e k = Mark.f) : j = k := by
  rw [markAt_eq_f_iff] at hj hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hj.2 ⟨k, h, hk.1⟩
  · exact hk.2 ⟨j, h, hj.1⟩

/-- The `f` entry, if any, sits at the last binding index. -/
theorem f_is_last (j : Fin code.tiles.length)
    (hj : markAt code hcode t' e j = Mark.f) (k : Fin code.tiles.length)
    (hk : Binds code hcode t' e (tileAt code k)) : k ≤ j := by
  rw [markAt_eq_f_iff] at hj
  by_contra h
  exact hj.2 ⟨k, not_le.mp h, hk⟩

/-- An `f` is printed on a side exactly when something binds on that side. -/
theorem exists_f_iff :
    (∃ j : Fin code.tiles.length, markAt code hcode t' e j = Mark.f) ↔
      (bindingSet code hcode t' e).Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    rw [markAt_eq_f_iff] at hj
    exact ⟨tileAt code j,
      (mem_bindingSet code hcode t' e _).mpr ⟨tileAt_mem_tileFinset code j, hj.1⟩⟩
  · rintro ⟨t, ht⟩
    rw [mem_bindingSet] at ht
    obtain ⟨j, rfl⟩ := (mem_tileFinset_iff code t).mp ht.1
    have hne : (bindingIdx code hcode t' e).Nonempty :=
      ⟨j, (mem_bindingIdx code hcode t' e j).mpr ht.2⟩
    refine ⟨(bindingIdx code hcode t' e).max' hne, ?_⟩
    rw [markAt_eq_f_iff]
    refine ⟨(mem_bindingIdx code hcode t' e _).mp
      ((bindingIdx code hcode t' e).max'_mem hne), ?_⟩
    rintro ⟨k, hlt, hk⟩
    exact absurd ((bindingIdx code hcode t' e).le_max' k
      ((mem_bindingIdx code hcode t' e k).mpr hk)) (not_le.mpr hlt)

/-- The `f` entry, when there is one, is printed at the maximal binding
index. -/
theorem markAt_max'_eq_f (hne : (bindingIdx code hcode t' e).Nonempty) :
    markAt code hcode t' e ((bindingIdx code hcode t' e).max' hne) = Mark.f := by
  rw [markAt_eq_f_iff]
  refine ⟨(mem_bindingIdx code hcode t' e _).mp
    ((bindingIdx code hcode t' e).max'_mem hne), ?_⟩
  rintro ⟨k, hlt, hk⟩
  exact absurd ((bindingIdx code hcode t' e).le_max' k
    ((mem_bindingIdx code hcode t' e k).mpr hk)) (not_le.mpr hlt)

/-! ## 4. Reading the printed string back -/

/-- The set of target tiles named by the printed side string: every entry whose
mark is not `n`, decoded at its index. -/
def listOf : Finset (TargetTile code) :=
  ((sideString code hcode t' e).filterMap fun p =>
    if p.1 = Mark.n then none else some (tileAt code p.2)).toFinset

/-- **The encoder is correct.**  The tiles named by the Figure-13 side string
are exactly the binding set of the anchor across that side.  No injectivity of
`decodeTile` and no `tiles_nodup` is needed: both sides are characterized by the
same existential over inventory indices. -/
theorem listOf_eq_bindingSet :
    listOf code hcode t' e = bindingSet code hcode t' e := by
  ext t
  rw [listOf, List.mem_toFinset, List.mem_filterMap, mem_bindingSet]
  constructor
  · rintro ⟨p, hp, hval⟩
    rw [mem_sideString_iff] at hp
    by_cases hn : p.1 = Mark.n
    · rw [if_pos hn] at hval
      exact absurd hval (by simp)
    · rw [if_neg hn, Option.some.injEq] at hval
      subst hval
      refine ⟨tileAt_mem_tileFinset code p.2, ?_⟩
      by_contra hb
      exact hn (hp.trans ((markAt_eq_n_iff code hcode t' e p.2).mpr hb))
  · rintro ⟨hmem, hb⟩
    obtain ⟨j, rfl⟩ := (mem_tileFinset_iff code t).mp hmem
    have hn : markAt code hcode t' e j ≠ Mark.n := fun h =>
      (markAt_eq_n_iff code hcode t' e j).mp h hb
    exact ⟨(markAt code hcode t' e j, j),
      (mem_sideString_iff code hcode t' e _).mpr rfl, by simp [hn]⟩

/-- Restated as the two inclusions, for callers that only need one. -/
theorem listOf_subset_bindingSet :
    listOf code hcode t' e ⊆ bindingSet code hcode t' e :=
  (listOf_eq_bindingSet code hcode t' e).subset

theorem bindingSet_subset_listOf :
    bindingSet code hcode t' e ⊆ listOf code hcode t' e :=
  (listOf_eq_bindingSet code hcode t' e).symm.subset

#print axioms bindingSet_spec
#print axioms listOf_eq_bindingSet
#print axioms exists_f_iff
#print axioms f_unique
#print axioms f_is_last
#print axioms mark_ne_n_iff
#print axioms sideString_length

end SideEncoder
end Paper
end Section4
end Tile
