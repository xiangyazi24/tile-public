/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketFamily

/-!
# A family of sockets is a seed patch

The single-socket proofs go through cell by cell.  The only new point is that
two patched tiles never bond: the added face points the same way at every
socket, and a direction is never its own opposite, so the fresh glue of one
socket faces the old face of the other, which does not carry it.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SocketFamily

variable {S : System d Label} (F : SocketFamily S)

attribute [local instance] SocketFamily.decide

theorem overlay_socket {p : Geometry.Position d} (h : F.socket p) :
    overlay F.raw S.seed p = some (F.patched p) := overlay_of_some (F.raw_socket h)

theorem overlay_not_socket {p : Geometry.Position d} (h : ¬ F.socket p) :
    overlay F.raw S.seed p = S.seed p := overlay_of_none (F.raw_not_socket h)

theorem support_eq : (overlay F.raw S.seed).support = S.seed.support := by
  ext p
  by_cases hp : F.socket p
  · simp only [Configuration.mem_support, F.overlay_socket hp, F.seed_at p hp]
    simp
  · rw [Configuration.mem_support, Configuration.mem_support, F.overlay_not_socket hp]

/-- The patched seed carries, at every occupied cell, a tile agreeing with the
old one on every face the old one used. -/
theorem overlay_dominates {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : S.seed p = some t) :
    ∃ t', overlay F.raw S.seed p = some t' ∧
      ∀ e : Geometry.Direction d, t e ≠ none → t' e = t e := by
  by_cases hp : F.socket p
  · refine ⟨F.patched p, F.overlay_socket hp, ?_⟩
    intro e he
    have hbt : t = F.base p := Option.some.inj (h.symm.trans (F.seed_at p hp))
    subst hbt
    exact F.patched_of_ne (fun hd => he (by rw [hd, F.base_blank p hp]))
  · exact ⟨t, by rw [F.overlay_not_socket hp, h], fun _ _ => rfl⟩

theorem bonded_mono {p r : Geometry.Position d}
    (h : Bonded S.glue.interactionLaw S.seed p r) :
    Bonded S.glue.interactionLaw (overlay F.raw S.seed) p r := by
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
      have hte : t f.direction ≠ none := by intro hx; rw [hx] at hpos; simp at hpos
      have hue : u f.direction.opposite ≠ none := by
        intro hx; rw [hx] at hpos; simp at hpos
      obtain ⟨t', ht', htdom⟩ := F.overlay_dominates hcell
      obtain ⟨u', hu', hudom⟩ := F.overlay_dominates hnbr
      rw [ht', hu']
      change 0 < S.glue.bond (t' f.direction) (u' f.direction.opposite)
      rw [htdom _ hte, hudom _ hue]
      exact hpos

theorem seed_bindingConnected :
    BindingConnected S.glue.interactionLaw (overlay F.raw S.seed) := by
  have hbase : BindingConnected S.glue.interactionLaw S.seed := by
    refine bindingConnected_of_stable_one ?_
    have := S.seed_stable
    rwa [F.temp_one] at this
  intro x hx y hy
  rw [F.support_eq] at hx hy
  refine Relation.ReflTransGen.mono ?_ x y (hbase hx hy)
  intro a b hab
  exact ⟨by rw [F.support_eq]; exact hab.1, by rw [F.support_eq]; exact hab.2.1,
    F.bonded_mono hab.2.2⟩

/-! ## The strengths offered are unchanged -/

theorem strength_eq_aux (A : RawAssembly d (GluePort Label))
    (hAcell : ∀ c, F.socket c → A c = some (F.base c))
    (p : Geometry.Position d) (t : TileType d (GluePort Label))
    (ht : ∀ e : Geometry.Direction d, t e ≠ some F.glue) :
    attachmentStrength S.glue.interactionLaw (overlay F.raw A) p t =
      attachmentStrength S.glue.interactionLaw A p t := by
  unfold attachmentStrength
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold contribution
  by_cases hc : F.socket (Geometry.Position.translate e.step p)
  · rw [overlay_of_some (F.raw_socket hc), hAcell _ hc]
    change S.glue.bond (t e) (F.patched _ e.opposite) =
      S.glue.bond (t e) (F.base _ e.opposite)
    by_cases hd : e.opposite = F.dir
    · rw [hd, F.patched_dir, F.base_blank _ hc]
      cases hte : t e with
      | none => simp
      | some g =>
        have hgg : g ≠ F.glue := fun hg => ht e (by rw [hte, hg])
        simp [GluePhysics.bond, hgg]
    · rw [F.patched_of_ne hd]
  · rw [overlay_of_none (F.raw_not_socket hc)]

/-- At any cell a patched tile offers exactly what the original one did. -/
theorem strength_patched_eq (A : RawAssembly d (GluePort Label))
    (hA : UsesOnly S.tileSet A) (hAcell : ∀ c, F.socket c → A c = some (F.base c))
    (p : Geometry.Position d) (c : Geometry.Position d) (hc : F.socket c) :
    attachmentStrength S.glue.interactionLaw (overlay F.raw A) p (F.patched c) =
      attachmentStrength S.glue.interactionLaw A p (F.base c) := by
  have hbase : ∀ x, F.socket x → F.base x ∈ S.tileSet := fun x hx =>
    S.seed_usesOnly x (F.base x) (F.seed_at x hx)
  unfold attachmentStrength
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold contribution
  by_cases hs : F.socket (Geometry.Position.translate e.step p)
  · rw [overlay_of_some (F.raw_socket hs), hAcell _ hs]
    change S.glue.bond (F.patched c e) (F.patched _ e.opposite) =
      S.glue.bond (F.base c e) (F.base _ e.opposite)
    by_cases hd : e = F.dir
    · subst hd
      rw [F.patched_dir c, F.base_blank c hc,
        F.patched_of_ne (SocketPatch.opposite_ne F.dir)]
      cases hb : F.base (Geometry.Position.translate F.dir.step p) F.dir.opposite with
      | none => simp
      | some g =>
        have hgg : F.glue ≠ g :=
          Ne.symm (fun hg => F.glue_fresh _ (hbase _ hs) _ (by rw [hb, hg]))
        simp [GluePhysics.bond, hgg]
    · rw [F.patched_of_ne hd]
      by_cases hd2 : e.opposite = F.dir
      · rw [hd2, F.patched_dir, F.base_blank _ hs]
        cases hb : F.base c e with
        | none => simp
        | some g =>
          have hgg : g ≠ F.glue :=
            fun hg => F.glue_fresh _ (hbase c hc) _ (by rw [hb, hg])
          simp [GluePhysics.bond, hgg]
      · rw [F.patched_of_ne hd2]
  · rw [overlay_of_none (F.raw_not_socket hs)]
    cases hw : A (Geometry.Position.translate e.step p) with
    | none => rfl
    | some w =>
      change S.glue.bond (F.patched c e) (w e.opposite) =
        S.glue.bond (F.base c e) (w e.opposite)
      by_cases hd : e = F.dir
      · rw [hd, F.patched_dir, F.base_blank c hc]
        cases hw2 : w F.dir.opposite with
        | none => simp
        | some g =>
          have hgg : F.glue ≠ g :=
            Ne.symm (fun hg => F.glue_fresh w (hA _ _ hw) _ (by rw [hw2, hg]))
          simp [GluePhysics.bond, hgg]
      · rw [F.patched_of_ne hd]

end SocketFamily
end System
end ATAM
end Tile

namespace Tile.ATAM.System.SocketFamily
#print axioms support_eq
#print axioms overlay_dominates
#print axioms seed_bindingConnected
#print axioms strength_eq_aux
#print axioms strength_patched_eq
end Tile.ATAM.System.SocketFamily
