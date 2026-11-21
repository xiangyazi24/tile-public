/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SealedFreshBound

/-!
# Adding one fresh face to one seed tile

A program scaffold has to be bonded to the old seed, and at temperature one the
old seed exposes no free face for it.  The remedy is to replace exactly one seed
tile by the same tile carrying one extra face, whose glue no inventory tile
carries anywhere.

Everything a `SeedPatchRun` asks for then follows from four facts, three of them
static:

* the cell is a seed cell and the face being added is blank there;
* the glue is fresh, that is, no inventory tile carries it on any face;
* the system runs at temperature one;
* and the one dynamic fact, that the **original** tile is never enabled at a
  vacant cell of a production.

The last is irreducible: the patched tile keeps the old faces, so if the old
tile could attach somewhere so could the patched one.  It is a statement about
the system's dynamics, and it is where the reachable-support characterizations
have to be used.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One seed tile, one blank face of it, and a glue that appears nowhere in the
inventory. -/
structure SocketPatch (S : System d Label) where
  /-- The patched cell. -/
  cell : Geometry.Position d
  /-- The tile the seed already carries there. -/
  base : TileType d (GluePort Label)
  /-- The face to add. -/
  dir : Geometry.Direction d
  /-- The glue to put on it. -/
  glue : Label
  seed_at : S.seed cell = some base
  base_blank : base dir = none
  /-- No inventory tile carries the new glue anywhere. -/
  glue_fresh : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue
  temp_one : S.temperature = 1
  /-- The original tile is never enabled at a vacant cell of a production. -/
  base_not_enabled : ∀ A : S.State, S.FiniteProduces S.seedState A →
    ∀ p, A.1 p = none →
      attachmentStrength S.glue.interactionLaw A.1 p base < S.temperature

namespace SocketPatch

variable {S : System d Label} (I : SocketPatch S)

/-- The replacement tile. -/
def patched : TileType d (GluePort Label) := fun e =>
  if e = I.dir then some I.glue else I.base e

theorem patched_dir : I.patched I.dir = some I.glue := by
  unfold patched; rw [if_pos rfl]

theorem patched_of_ne {e : Geometry.Direction d} (h : e ≠ I.dir) :
    I.patched e = I.base e := by
  unfold patched; rw [if_neg h]

/-- The one-cell patch assembly. -/
def raw : RawAssembly d (GluePort Label) := fun p =>
  if p = I.cell then some I.patched else none

theorem raw_cell : I.raw I.cell = some I.patched := by
  unfold raw; rw [if_pos rfl]

theorem raw_of_ne {p : Geometry.Position d} (h : p ≠ I.cell) : I.raw p = none := by
  unfold raw; rw [if_neg h]

theorem raw_eq_some {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : I.raw p = some t) : p = I.cell ∧ t = I.patched := by
  by_cases hp : p = I.cell
  · subst hp; exact ⟨rfl, (Option.some.inj (I.raw_cell ▸ h)).symm⟩
  · rw [I.raw_of_ne hp] at h; cases h

/-! ## 1. The patched seed occupies the same cells -/

theorem overlay_eq_of_ne {p : Geometry.Position d} (h : p ≠ I.cell) :
    overlay I.raw S.seed p = S.seed p := overlay_of_none (I.raw_of_ne h)

theorem overlay_cell : overlay I.raw S.seed I.cell = some I.patched :=
  overlay_of_some I.raw_cell

theorem support_eq : (overlay I.raw S.seed).support = S.seed.support := by
  ext p
  by_cases hp : p = I.cell
  · subst hp
    simp only [Configuration.mem_support, I.overlay_cell, I.seed_at]
    simp
  · rw [Configuration.mem_support, Configuration.mem_support, I.overlay_eq_of_ne hp]

/-! ## 2. Old bonds survive -/

/-- The patched seed carries, at every occupied cell, a tile agreeing with the
old one on every face the old one used. -/
theorem overlay_dominates {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : S.seed p = some t) :
    ∃ t', overlay I.raw S.seed p = some t' ∧
      ∀ e : Geometry.Direction d, t e ≠ none → t' e = t e := by
  by_cases h1 : p = I.cell
  · subst h1
    refine ⟨I.patched, I.overlay_cell, ?_⟩
    intro e he
    have hbt : t = I.base := Option.some.inj (h.symm.trans I.seed_at)
    subst hbt
    exact I.patched_of_ne (fun hd => he (by rw [hd, I.base_blank]))
  · exact ⟨t, by rw [I.overlay_eq_of_ne h1, h], fun _ _ => rfl⟩

theorem bonded_mono {p r : Geometry.Position d}
    (h : Bonded S.glue.interactionLaw S.seed p r) :
    Bonded S.glue.interactionLaw (overlay I.raw S.seed) p r := by
  obtain ⟨f, hc, hn, hpos⟩ := h
  refine ⟨f, hc, hn, ?_⟩
  unfold PositiveBond faceStrength at hpos ⊢
  cases hcell : S.seed f.cell with
  | none => rw [hcell] at hpos; simp at hpos
  | some t =>
    cases hnbr : S.seed f.neighbor with
    | none => rw [hcell, hnbr] at hpos; simp at hpos
    | some u =>
      rw [hcell, hnbr] at hpos
      change 0 < S.glue.bond (t f.direction) (u f.direction.opposite) at hpos
      have hte : t f.direction ≠ none := by
        intro hx; rw [hx] at hpos; simp at hpos
      have hue : u f.direction.opposite ≠ none := by
        intro hx; rw [hx] at hpos; simp at hpos
      obtain ⟨t', ht', htdom⟩ := I.overlay_dominates hcell
      obtain ⟨u', hu', hudom⟩ := I.overlay_dominates hnbr
      rw [ht', hu']
      change 0 < S.glue.bond (t' f.direction) (u' f.direction.opposite)
      rw [htdom _ hte, hudom _ hue]
      exact hpos

theorem seed_bindingConnected :
    BindingConnected S.glue.interactionLaw (overlay I.raw S.seed) := by
  have hbase : BindingConnected S.glue.interactionLaw S.seed := by
    refine bindingConnected_of_stable_one ?_
    have := S.seed_stable
    rwa [I.temp_one] at this
  intro x hx y hy
  rw [I.support_eq] at hx hy
  refine Relation.ReflTransGen.mono ?_ x y (hbase hx hy)
  intro a b hab
  exact ⟨by rw [I.support_eq]; exact hab.1, by rw [I.support_eq]; exact hab.2.1,
    I.bonded_mono hab.2.2⟩

/-! ## 3. The strengths offered are unchanged -/

theorem strength_eq_aux (A : RawAssembly d (GluePort Label))
    (hAcell : A I.cell = some I.base)
    (p : Geometry.Position d)
    (t : TileType d (GluePort Label))
    (ht : ∀ e : Geometry.Direction d, t e ≠ some I.glue) :
    attachmentStrength S.glue.interactionLaw (overlay I.raw A) p t =
      attachmentStrength S.glue.interactionLaw A p t := by
  unfold attachmentStrength
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold contribution
  by_cases hc : Geometry.Position.translate e.step p = I.cell
  · rw [hc, overlay_of_some I.raw_cell, hAcell]
    by_cases hd : e.opposite = I.dir
    · change S.glue.bond (t e) (I.patched e.opposite) =
        S.glue.bond (t e) (I.base e.opposite)
      rw [hd, I.patched_dir, I.base_blank]
      cases hte : t e with
      | none => simp
      | some g =>
        have : g ≠ I.glue := by
          intro hg; exact ht e (by rw [hte, hg])
        simp [GluePhysics.bond, this]
    · change S.glue.bond (t e) (I.patched e.opposite) =
        S.glue.bond (t e) (I.base e.opposite)
      rw [I.patched_of_ne hd]
  · rw [overlay_of_none (I.raw_of_ne hc)]


theorem opposite_ne (e : Geometry.Direction d) : e.opposite ≠ e := by
  intro h
  have hs : e.sign.opposite = e.sign := congrArg Geometry.Direction.sign h
  cases hsign : e.sign <;> rw [hsign] at hs <;> exact absurd hs (by decide)

theorem base_mem : I.base ∈ S.tileSet := S.seed_usesOnly I.cell I.base I.seed_at

/-- At any cell the patched tile offers exactly what the original one did: the
fresh face bonds nothing, because no inventory tile carries its glue. -/
theorem strength_patched_eq (A : RawAssembly d (GluePort Label))
    (hA : UsesOnly S.tileSet A) (hAcell : A I.cell = some I.base)
    (p : Geometry.Position d) :
    attachmentStrength S.glue.interactionLaw (overlay I.raw A) p I.patched =
      attachmentStrength S.glue.interactionLaw A p I.base := by
  unfold attachmentStrength
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold contribution
  by_cases hc : Geometry.Position.translate e.step p = I.cell
  · rw [hc, overlay_of_some I.raw_cell, hAcell]
    change S.glue.bond (I.patched e) (I.patched e.opposite) =
      S.glue.bond (I.base e) (I.base e.opposite)
    by_cases hd : e = I.dir
    · rw [hd, I.patched_dir, I.base_blank]
      rw [show I.patched (I.dir.opposite) = I.base (I.dir.opposite) from
        I.patched_of_ne (opposite_ne I.dir)]
      cases hb : I.base I.dir.opposite with
      | none => simp
      | some g =>
        have hgg : I.glue ≠ g :=
          Ne.symm (fun hg => I.glue_fresh I.base I.base_mem _ (by rw [hb, hg]))
        simp [GluePhysics.bond, hgg]
    · rw [I.patched_of_ne hd]
      by_cases hd2 : e.opposite = I.dir
      · rw [hd2, I.patched_dir, I.base_blank]
        cases hb : I.base e with
        | none => simp
        | some g =>
          have hgg : g ≠ I.glue :=
            fun hg => I.glue_fresh I.base I.base_mem _ (by rw [hb, hg])
          simp [GluePhysics.bond, hgg]
      · rw [I.patched_of_ne hd2]
  · rw [overlay_of_none (I.raw_of_ne hc)]
    cases hw : A (Geometry.Position.translate e.step p) with
    | none => rfl
    | some w =>
      change S.glue.bond (I.patched e) (w e.opposite) = S.glue.bond (I.base e) (w e.opposite)
      by_cases hd : e = I.dir
      · rw [hd, I.patched_dir, I.base_blank]
        cases hw2 : w I.dir.opposite with
        | none => simp
        | some g =>
          have hgg : I.glue ≠ g := Ne.symm (fun hg =>
            I.glue_fresh w (hA _ _ hw) _ (by rw [hw2, hg]))
          simp [GluePhysics.bond, hgg]
      · rw [I.patched_of_ne hd]

/-! ## 4. The patch -/

/-- The socket patch as a production-quantified seed patch. -/
def toRun : SeedPatchRun S where
  patch := I.raw
  patchTiles := {I.patched}
  patch_finite := by
    refine (Set.finite_singleton I.cell).subset ?_
    intro p hp
    by_contra hne
    exact hp (I.raw_of_ne hne)
  patch_usesOnly := by
    intro p t hp
    rw [(I.raw_eq_some hp).2]
    exact Finset.mem_singleton_self _
  patch_in_seed := by
    intro p hp
    by_cases h : p = I.cell
    · subst h; rw [I.seed_at]; exact Option.some_ne_none _
    · exact absurd (I.raw_of_ne h) hp
  seed_isAssembly := by
    have h := S.seed_isAssembly
    unfold IsAssembly at h ⊢
    rw [I.support_eq]
    exact h
  seed_stable := by
    rw [I.temp_one]
    exact stable_one_of_bindingConnected I.seed_bindingConnected
  strength_eq := by
    intro A hA p _ t ht
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    exact I.strength_eq_aux A.1 (hsub I.cell I.base I.seed_at) p t
      (fun e => I.glue_fresh t ht e)
  fresh_not_enabled := by
    intro A hA p hvac u hu _
    rw [Finset.mem_singleton.mp hu]
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    rw [I.strength_patched_eq A.1 A.2.1 (hsub I.cell I.base I.seed_at) p]
    refine I.base_not_enabled A hA p ?_
    by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have : overlay I.raw A.1 p ≠ none := by
      cases hx : I.raw p with
      | none => rw [overlay_of_none hx, hw]; exact Option.some_ne_none _
      | some v => rw [overlay_of_some hx]; exact Option.some_ne_none _
    exact this hvac

theorem toRun_patch : I.toRun.patch = I.raw := rfl

end SocketPatch
end System
end ATAM
end Tile

namespace Tile.ATAM.System.SocketPatch
#print axioms patched
#print axioms support_eq
#print axioms bonded_mono
#print axioms seed_bindingConnected
#print axioms strength_eq_aux
#print axioms strength_patched_eq
#print axioms toRun
end Tile.ATAM.System.SocketPatch
