/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.GlueConfinedStep

/-!
# Sockets whose glue depends on the cell

Every scaffold carries its owner in its glues, so the socket of one candidate
must offer a different glue from the socket of another.  This is the socket
family of the previous files with the glue a function of the cell rather than a
constant; nothing else changes, because the proofs only ever compared the glue
of one socket with the faces of one tile.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite family of sockets: one cell each, all adding the same face with the
same fresh glue. -/
structure SocketFamilyOwned (S : System d Label) where
  /-- Which cells carry a socket. -/
  socket : Geometry.Position d → Prop
  decide : DecidablePred socket
  finite : {p | socket p}.Finite
  /-- The direction of the added face, the same at every socket. -/
  dir : Geometry.Direction d
  /-- The fresh glue of each socket. -/
  glue : Geometry.Position d → Label
  /-- The tile the seed already carries at a socket. -/
  base : Geometry.Position d → TileType d (GluePort Label)
  seed_at : ∀ p, socket p → S.seed p = some (base p)
  base_blank : ∀ p, socket p → (base p) dir = none
  glue_fresh : ∀ c, socket c → ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some (glue c)
  temp_one : S.temperature = 1
  base_not_enabled : ∀ A : S.State, S.FiniteProduces S.seedState A →
    ∀ p, A.1 p = none → ∀ c, socket c →
      attachmentStrength S.glue.interactionLaw A.1 p (base c) < S.temperature

namespace SocketFamilyOwned

variable {S : System d Label} (F : SocketFamilyOwned S)

attribute [local instance] SocketFamilyOwned.decide

/-- The replacement tile at a socket. -/
def patched (c : Geometry.Position d) : TileType d (GluePort Label) := fun e =>
  if e = F.dir then some (F.glue c) else (F.base c) e

theorem patched_dir (c : Geometry.Position d) : F.patched c F.dir = some (F.glue c) := by
  unfold patched; rw [if_pos rfl]

theorem patched_of_ne {c : Geometry.Position d} {e : Geometry.Direction d}
    (h : e ≠ F.dir) : F.patched c e = (F.base c) e := by
  unfold patched; rw [if_neg h]

/-- The patch assembly. -/
noncomputable def raw : RawAssembly d (GluePort Label) := fun p =>
  if F.socket p then some (F.patched p) else none

theorem raw_socket {p : Geometry.Position d} (h : F.socket p) :
    F.raw p = some (F.patched p) := by unfold raw; rw [if_pos h]

theorem raw_not_socket {p : Geometry.Position d} (h : ¬ F.socket p) : F.raw p = none := by
  unfold raw; rw [if_neg h]

theorem raw_eq_some {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : F.raw p = some t) : F.socket p ∧ t = F.patched p := by
  by_cases hp : F.socket p
  · exact ⟨hp, (Option.some.inj ((F.raw_socket hp) ▸ h)).symm⟩
  · rw [F.raw_not_socket hp] at h; cases h

theorem support_subset : F.raw.support ⊆ {p | F.socket p} := by
  intro p hp
  by_contra hs
  exact hp (F.raw_not_socket hs)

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
    (ht : ∀ c, F.socket c → ∀ e : Geometry.Direction d, t e ≠ some (F.glue c)) :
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
        have hgg : g ≠ F.glue (Geometry.Position.translate e.step p) :=
          fun hg => ht _ hc e (by rw [hte, hg])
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
        have hgg : F.glue c ≠ g :=
          Ne.symm (fun hg => F.glue_fresh c hc _ (hbase _ hs) _ (by rw [hb, hg]))
        simp [GluePhysics.bond, hgg]
    · rw [F.patched_of_ne hd]
      by_cases hd2 : e.opposite = F.dir
      · rw [hd2, F.patched_dir, F.base_blank _ hs]
        cases hb : F.base c e with
        | none => simp
        | some g =>
          have hgg : g ≠ F.glue (Geometry.Position.translate e.step p) :=
            fun hg => F.glue_fresh _ hs _ (hbase c hc) _ (by rw [hb, hg])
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
          have hgg : F.glue c ≠ g :=
            Ne.symm (fun hg => F.glue_fresh c hc w (hA _ _ hw) _ (by rw [hw2, hg]))
          simp [GluePhysics.bond, hgg]
      · rw [F.patched_of_ne hd]

/-- The tiles the family introduces. -/
noncomputable def tiles : Finset (TileType d (GluePort Label)) :=
  F.finite.toFinset.image F.patched

theorem patched_mem {c : Geometry.Position d} (hc : F.socket c) :
    F.patched c ∈ F.tiles :=
  Finset.mem_image_of_mem _ (by rw [Set.Finite.mem_toFinset]; exact hc)

theorem tiles_cases {u : TileType d (GluePort Label)} (hu : u ∈ F.tiles) :
    ∃ c, F.socket c ∧ u = F.patched c := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨c, by rwa [Set.Finite.mem_toFinset] at hc, rfl⟩

/-- **A family of sockets is a seed patch.** -/
noncomputable def toRun : SeedPatchRun S where
  patch := F.raw
  patchTiles := F.tiles
  patch_finite := F.finite.subset F.support_subset
  patch_usesOnly := by
    intro p t hp
    obtain ⟨hs, rfl⟩ := F.raw_eq_some hp
    exact F.patched_mem hs
  patch_in_seed := by
    intro p hp
    by_cases h : F.socket p
    · rw [F.seed_at p h]; exact Option.some_ne_none _
    · exact absurd (F.raw_not_socket h) hp
  seed_isAssembly := by
    have h := S.seed_isAssembly
    unfold IsAssembly at h ⊢
    rw [F.support_eq]
    exact h
  seed_stable := by
    rw [F.temp_one]
    exact stable_one_of_bindingConnected F.seed_bindingConnected
  strength_eq := by
    intro A hA p _ t ht
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    exact F.strength_eq_aux A.1 (fun c hc => hsub c (F.base c) (F.seed_at c hc)) p t
      (fun c hc e => F.glue_fresh c hc t ht e)
  fresh_not_enabled := by
    intro A hA p hvac u hu _
    obtain ⟨c, hc, rfl⟩ := F.tiles_cases hu
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    rw [F.strength_patched_eq A.1 A.2.1 (fun x hx => hsub x (F.base x) (F.seed_at x hx)) p c hc]
    refine F.base_not_enabled A hA p ?_ c hc
    by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have : overlay F.raw A.1 p ≠ none := by
      cases hx : F.raw p with
      | none => rw [overlay_of_none hx, hw]; exact Option.some_ne_none _
      | some v => rw [overlay_of_some hx]; exact Option.some_ne_none _
    exact this hvac

theorem toRun_patch : F.toRun.patch = F.raw := rfl

end SocketFamilyOwned

/-- A tile of the confined class is blank toward a vacant seed cell. -/
theorem blank_of_step {S : System d Label} {G : Label → Prop}
    (C : GlueStepConfinement S G) {cell : Geometry.Position d}
    {base : TileType d (GluePort Label)} (hseed : S.seed cell = some base)
    (hpure : PureGlue G base) {dir : Geometry.Direction d}
    (hvac : S.seed (nbr cell dir) = none) : base dir = none := by
  cases hb : base dir with
  | none => rfl
  | some g =>
    exact absurd hvac (C.seed_saturated cell base hseed dir g hb (hpure dir g hb))

/-- **A socket family from static censuses.**  The dynamic field is supplied by
the confinement of the glue class the replaced tiles belong to. -/
noncomputable def SocketFamilyOwned.ofConfined {S : System d Label} {G : Label → Prop}
    (C : GlueStepConfinement S G)
    (socket : Geometry.Position d → Prop) (dec : DecidablePred socket)
    (fin : {p | socket p}.Finite)
    (dir : Geometry.Direction d) (glue : Geometry.Position d → Label)
    (base : Geometry.Position d → TileType d (GluePort Label))
    (seed_at : ∀ p, socket p → S.seed p = some (base p))
    (above_vacant : ∀ p, socket p → S.seed (nbr p dir) = none)
    (glue_fresh : ∀ c, socket c → ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some (glue c))
    (temp_one : S.temperature = 1)
    (base_pure : ∀ p, socket p → PureGlue G (base p)) : SocketFamilyOwned S where
  socket := socket
  decide := dec
  finite := fin
  dir := dir
  glue := glue
  base := base
  seed_at := seed_at
  base_blank := fun p hp =>
    blank_of_step C (seed_at p hp) (base_pure p hp) (above_vacant p hp)
  glue_fresh := glue_fresh
  temp_one := temp_one
  base_not_enabled := by
    intro A hA p hvac c hc
    rw [C.not_enabled_of_produces hA hvac (base_pure c hc), temp_one]
    exact Nat.zero_lt_one

end System
end ATAM
end Tile

namespace Tile.ATAM.System.SocketFamilyOwned
#print axioms patched
#print axioms raw
#print axioms support_eq
#print axioms seed_bindingConnected
#print axioms strength_patched_eq
#print axioms toRun
end Tile.ATAM.System.SocketFamilyOwned
