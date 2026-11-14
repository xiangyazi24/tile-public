/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Connectivity
import Tile.ATAM.System

/-!
# Growing the alphabet without redoing the construction

A gadget built on top of a finished run needs labels the run's alphabet does not
have.  Adding a constructor to the old alphabet is not an option once the old
modules are frozen, and it would not be an option in any case: their censuses
are decided over the old type.

The alternative is to grow the carrier on the right.  The old labels embed
through `Sum.inl` and keep their strengths, the new ones are given strengths of
their own, and no old bond changes, because two labels bond only when they are
equal and a left label is never a right one.

What this file provides is that carrier growth once and for all: the physics,
the tile and assembly embeddings, the fact that every bond and every cut is
preserved, and the system whose seed is an already legal finite state of the old
system carried over.  Growing the alphabet a second time is then the same
theorem again, applied to a sum whose left summand is itself a sum.
-/
set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

universe u v

variable {d : ℕ} {L : Type u} {M : Type v} [DecidableEq L] [DecidableEq M]

/-! ## 1. The grown physics -/

/-- Old strengths on the left, the gadget's own on the right. -/
def sumPhysics (G : GluePhysics L) (t : M → ℕ) : GluePhysics (L ⊕ M) where
  strength := Sum.elim G.strength t

theorem sumPhysics_strength (G : GluePhysics L) (t : M → ℕ) (a : L) :
    (sumPhysics G t).strength (Sum.inl a) = G.strength a := rfl

theorem law_strength (G : GluePhysics L) (x y : GluePort L) :
    G.interactionLaw.strength x y = G.bond x y := rfl

/-- **No old bond changes.** -/
theorem sumPhysics_bond_carry (G : GluePhysics L) (t : M → ℕ) (x y : GluePort L) :
    (sumPhysics G t).bond (x.map Sum.inl) (y.map Sum.inl) = G.bond x y := by
  cases x with
  | none => simp [GluePhysics.bond]
  | some a =>
    cases y with
    | none => simp [GluePhysics.bond]
    | some b =>
      by_cases h : a = b
      · subst h
        simp [GluePhysics.bond, sumPhysics]
      · simp [GluePhysics.bond, h]

/-! ## 2. Carrying a tile and an assembly -/

/-- An old tile, face by face, in the grown carrier. -/
def carryTile (u : TileType d (GluePort L)) : TileType d (GluePort (L ⊕ M)) :=
  fun e => (u e).map Sum.inl

theorem carryTile_apply (u : TileType d (GluePort L)) (e : Geometry.Direction d) :
    (carryTile (M := M) u) e = (u e).map Sum.inl := rfl

theorem carryTile_bond (G : GluePhysics L) (t : M → ℕ)
    (u v : TileType d (GluePort L)) (e : Geometry.Direction d) :
    bondStrength (sumPhysics G t).interactionLaw (carryTile u) (carryTile v) e =
      bondStrength G.interactionLaw u v e := by
  simp only [bondStrength, carryTile, law_strength]
  exact sumPhysics_bond_carry G t _ _

/-- An old assembly in the grown carrier. -/
def carryAssembly (X : RawAssembly d (GluePort L)) : RawAssembly d (GluePort (L ⊕ M)) :=
  fun p => (X p).map carryTile

theorem carryAssembly_some {X : RawAssembly d (GluePort L)} {p : Geometry.Position d}
    {u : TileType d (GluePort L)} (h : X p = some u) :
    carryAssembly (M := M) X p = some (carryTile u) := by
  unfold carryAssembly; rw [h]; rfl

theorem carryAssembly_none {X : RawAssembly d (GluePort L)} {p : Geometry.Position d}
    (h : X p = none) : carryAssembly (M := M) X p = none := by
  unfold carryAssembly; rw [h]; rfl

theorem carryAssembly_support (X : RawAssembly d (GluePort L)) :
    (carryAssembly (M := M) X).support = X.support := by
  ext p
  rw [Configuration.mem_support, Configuration.mem_support]
  constructor
  · intro h hx; exact h (carryAssembly_none hx)
  · intro h hx
    cases hc : X p with
    | none => exact h hc
    | some u => rw [carryAssembly_some hc] at hx; exact absurd hx (Option.some_ne_none _)

/-! ## 3. Every cut is preserved -/

theorem carryAssembly_faceStrength (G : GluePhysics L) (t : M → ℕ)
    (X : RawAssembly d (GluePort L)) (f : Geometry.Face d) :
    faceStrength (sumPhysics G t).interactionLaw (carryAssembly X) f =
      faceStrength G.interactionLaw X f := by
  unfold faceStrength
  cases hc : X f.cell with
  | none => rw [carryAssembly_none hc]
  | some u =>
    cases hn : X f.neighbor with
    | none => rw [carryAssembly_some hc, carryAssembly_none hn]
    | some v =>
      rw [carryAssembly_some hc, carryAssembly_some hn]
      exact carryTile_bond G t u v f.direction

theorem carryAssembly_bonded {G : GluePhysics L} {t : M → ℕ}
    {X : RawAssembly d (GluePort L)} {p r : Geometry.Position d}
    (h : Bonded G.interactionLaw X p r) :
    Bonded (sumPhysics G t).interactionLaw (carryAssembly X) p r := by
  obtain ⟨f, hc, hn, hpos⟩ := h
  exact ⟨f, hc, hn, by
    unfold PositiveBond at hpos ⊢
    rwa [carryAssembly_faceStrength]⟩

theorem carryAssembly_bindingConnected {G : GluePhysics L} {t : M → ℕ}
    {X : RawAssembly d (GluePort L)} (h : BindingConnected G.interactionLaw X) :
    BindingConnected (sumPhysics G t).interactionLaw (carryAssembly X) := by
  intro x hx y hy
  rw [carryAssembly_support] at hx hy
  refine Relation.ReflTransGen.mono ?_ x y (h hx hy)
  intro a b hab
  exact ⟨by rw [carryAssembly_support]; exact hab.1,
    by rw [carryAssembly_support]; exact hab.2.1, carryAssembly_bonded hab.2.2⟩

theorem carryAssembly_stable {G : GluePhysics L} {t : M → ℕ}
    {X : RawAssembly d (GluePort L)} (h : Stable 1 G.interactionLaw X) :
    Stable 1 (sumPhysics G t).interactionLaw (carryAssembly X) :=
  stable_one_of_bindingConnected
    (carryAssembly_bindingConnected (bindingConnected_of_stable_one h))

theorem carryAssembly_isAssembly {X : RawAssembly d (GluePort L)} (h : IsAssembly X) :
    IsAssembly (carryAssembly (M := M) X) := by
  unfold IsAssembly at h ⊢
  rw [carryAssembly_support]
  exact h

theorem carryAssembly_usesOnly [DecidableEq (TileType d (GluePort (L ⊕ M)))]
    {T : Finset (TileType d (GluePort L))} {X : RawAssembly d (GluePort L)}
    (h : UsesOnly T X) : UsesOnly (T.image carryTile) (carryAssembly (M := M) X) := by
  intro p u hp
  cases hc : X p with
  | none =>
    rw [carryAssembly_none hc] at hp
    exact absurd hp.symm (Option.some_ne_none u)
  | some v =>
    rw [carryAssembly_some hc] at hp
    obtain rfl := Option.some.inj hp
    exact Finset.mem_image_of_mem _ (h p v hc)

/-! ## 4. The grown system, seeded by a finished run -/

/-- **A legal finite state of a system, frozen as the seed of a system over the
grown carrier.**  The inventory is the old inventory carried over, and the
temperature is one. -/
def carrySystem [DecidableEq (TileType d (GluePort (L ⊕ M)))]
    (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) : System d (L ⊕ M) where
  glue := sumPhysics S.glue t
  tileSet := S.tileSet.image carryTile
  seed := carryAssembly A.1
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [carryAssembly_support]; exact hfin
  seed_isAssembly := carryAssembly_isAssembly A.2.2.1
  seed_usesOnly := carryAssembly_usesOnly A.2.1
  seed_stable := carryAssembly_stable (by have := A.2.2.2; rwa [h1] at this)

variable [DecidableEq (TileType d (GluePort (L ⊕ M)))]

theorem carrySystem_glue (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) :
    (carrySystem S h1 A hfin t).glue = sumPhysics S.glue t := rfl

theorem carrySystem_temperature (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) :
    (carrySystem S h1 A hfin t).temperature = 1 := rfl

theorem carrySystem_tileSet (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) :
    (carrySystem S h1 A hfin t).tileSet = S.tileSet.image carryTile := rfl

theorem carrySystem_seed (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) :
    (carrySystem S h1 A hfin t).seed = carryAssembly A.1 := rfl

theorem carrySystem_seed_some (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) {p : Geometry.Position d}
    {u : TileType d (GluePort L)} (h : A.1 p = some u) :
    (carrySystem S h1 A hfin t).seed p = some (carryTile u) := carryAssembly_some h

theorem carrySystem_seed_none (S : System d L) (h1 : S.temperature = 1)
    (A : S.State) (hfin : A.1.support.Finite) (t : M → ℕ) {p : Geometry.Position d}
    (h : A.1 p = none) : (carrySystem S h1 A hfin t).seed p = none := carryAssembly_none h

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms Tile.ATAM.System.sumPhysics_bond_carry
#print axioms Tile.ATAM.System.carryTile_bond
#print axioms Tile.ATAM.System.carryAssembly_support
#print axioms Tile.ATAM.System.carryAssembly_faceStrength
#print axioms Tile.ATAM.System.carryAssembly_stable
#print axioms Tile.ATAM.System.carrySystem
#print axioms Tile.ATAM.System.carrySystem_seed_some
end Tile.ATAM.System
