/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SystemRelabeling

@[expose] public section


/-!
# Carrying a system along an injective glue map

A carrier alphabet is built by putting several gadgets' alphabets side by side,
and every gadget then has to be read in the carrier: its faces renamed, its
assemblies renamed, its whole system renamed.  The renaming is exact whenever
the map is injective and preserves strengths -- two faces match after the map
exactly when they matched before, and a matched pair weighs the same -- so
nothing about the dynamics survives conditionally.

That argument has been written out twice already in this development, once per
carrier, each time for one fixed target alphabet.  This file is the argument
itself, with both alphabets and both physics as parameters: bond, face strength,
inventory use, connectivity, stability, and finally the system.

`liftSystem` is the result.  Its source data are mapped facewise and everything
else -- the temperature above all -- is retained, so the lifted system has the
same dynamics as the gadget, spelled in the carrier's alphabet.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace GlueLift

open Tile.Geometry

variable {d : ℕ} {SourceLabel TargetLabel : Type*}

/-- Rename one face. -/
def liftTile (iota : SourceLabel → TargetLabel)
    (t : TileType d (GluePort SourceLabel)) : TileType d (GluePort TargetLabel) :=
  fun e => (t e).map iota

@[simp] theorem liftTile_apply (iota : SourceLabel → TargetLabel)
    (t : TileType d (GluePort SourceLabel)) (e : Direction d) :
    liftTile iota t e = (t e).map iota := rfl

theorem liftTile_injective (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota) :
    Function.Injective (liftTile (d := d) iota) := by
  intro a b h
  funext e
  exact Option.map_injective hiota (congrFun h e)

/-- Rename every tile of a raw assembly, keeping its occupied cells. -/
def liftAssembly (iota : SourceLabel → TargetLabel)
    (assembly : RawAssembly d (GluePort SourceLabel)) :
    RawAssembly d (GluePort TargetLabel) :=
  fun p => (assembly p).map (liftTile iota)

@[simp] theorem liftAssembly_apply (iota : SourceLabel → TargetLabel)
    (assembly : RawAssembly d (GluePort SourceLabel)) (p : Position d) :
    liftAssembly iota assembly p = (assembly p).map (liftTile iota) := rfl

theorem liftAssembly_some (iota : SourceLabel → TargetLabel)
    {assembly : RawAssembly d (GluePort SourceLabel)} {p : Position d}
    {t : TileType d (GluePort SourceLabel)} (h : assembly p = some t) :
    liftAssembly iota assembly p = some (liftTile iota t) := by
  rw [liftAssembly_apply, h]; rfl

theorem liftAssembly_none (iota : SourceLabel → TargetLabel)
    {assembly : RawAssembly d (GluePort SourceLabel)} {p : Position d}
    (h : assembly p = none) : liftAssembly iota assembly p = none := by
  rw [liftAssembly_apply, h]; rfl

theorem liftAssembly_support (iota : SourceLabel → TargetLabel)
    (assembly : RawAssembly d (GluePort SourceLabel)) :
    (liftAssembly iota assembly).support = assembly.support := by
  ext p
  rw [Configuration.mem_support, Configuration.mem_support, liftAssembly_apply]
  constructor
  · intro h hnone
    exact h (by rw [hnone]; rfl)
  · intro h hvalue
    cases hassembly : assembly p with
    | none => exact h hassembly
    | some t =>
        rw [hassembly] at hvalue
        exact absurd hvalue (Option.some_ne_none _)

theorem liftAssembly_place (iota : SourceLabel → TargetLabel)
    (assembly : RawAssembly d (GluePort SourceLabel)) (p : Position d)
    (t : TileType d (GluePort SourceLabel)) :
    liftAssembly iota (assembly.place p t) =
      (liftAssembly iota assembly).place p (liftTile iota t) := by
  funext q
  by_cases hq : q = p
  · subst q; simp [liftAssembly, Configuration.place]
  · simp [liftAssembly, Configuration.place, hq]

variable [DecidableEq SourceLabel] [DecidableEq TargetLabel]

/-- **Bond transport.**  Injectivity turns a match after the map back into a
match before it; strength preservation weighs the match the same. -/
theorem bond_map (source : GluePhysics SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = source.strength glue)
    (first second : GluePort SourceLabel) :
    target.bond (first.map iota) (second.map iota) = source.bond first second := by
  cases first with
  | none => simp [GluePhysics.bond]
  | some firstGlue =>
      cases second with
      | none => simp [GluePhysics.bond]
      | some secondGlue =>
          by_cases hsame : firstGlue = secondGlue
          · subst secondGlue
            simpa [GluePhysics.bond] using hstrength firstGlue
          · have hmapped : iota firstGlue ≠ iota secondGlue :=
              fun h => hsame (hiota h)
            simp [GluePhysics.bond, hsame, hmapped]

theorem bondStrength_liftTile (source : GluePhysics SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = source.strength glue)
    (first second : TileType d (GluePort SourceLabel)) (e : Direction d) :
    bondStrength target.interactionLaw (liftTile iota first) (liftTile iota second) e
      = bondStrength source.interactionLaw first second e :=
  bond_map source target iota hiota hstrength _ _

theorem liftAssembly_usesOnly {inventory : Finset (TileType d (GluePort SourceLabel))}
    {assembly : RawAssembly d (GluePort SourceLabel)}
    (iota : SourceLabel → TargetLabel)
    (huses : UsesOnly inventory assembly) :
    UsesOnly (inventory.image (liftTile iota)) (liftAssembly iota assembly) := by
  intro p t hvalue
  cases hassembly : assembly p with
  | none =>
      rw [liftAssembly_none iota hassembly] at hvalue
      exact absurd hvalue.symm (Option.some_ne_none t)
  | some sourceTile =>
      rw [liftAssembly_some iota hassembly] at hvalue
      obtain rfl := Option.some.inj hvalue
      exact Finset.mem_image_of_mem _ (huses p sourceTile hassembly)

theorem liftAssembly_faceStrength (source : GluePhysics SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = source.strength glue)
    (assembly : RawAssembly d (GluePort SourceLabel)) (face : Face d) :
    faceStrength target.interactionLaw (liftAssembly iota assembly) face
      = faceStrength source.interactionLaw assembly face := by
  unfold faceStrength
  cases hcell : assembly face.cell with
  | none => rw [liftAssembly_none iota hcell]
  | some cellTile =>
      cases hneighbour : assembly face.neighbor with
      | none =>
          rw [liftAssembly_some iota hcell, liftAssembly_none iota hneighbour]
      | some neighbourTile =>
          rw [liftAssembly_some iota hcell, liftAssembly_some iota hneighbour]
          exact bondStrength_liftTile source target iota hiota hstrength
            cellTile neighbourTile face.direction

theorem liftAssembly_stable (source : GluePhysics SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = source.strength glue)
    {temperature : ℕ} {assembly : RawAssembly d (GluePort SourceLabel)}
    (hstable : Stable temperature source.interactionLaw assembly) :
    Stable temperature target.interactionLaw (liftAssembly iota assembly) := by
  intro side hcut
  unfold NontrivialCut at hcut
  rw [liftAssembly_support] at hcut
  rcases hstable side hcut with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro face hface
    rcases hedges face hface with ⟨hfalse, htrue, hpositive⟩
    refine ⟨hfalse, htrue, ?_⟩
    unfold PositiveBond at hpositive ⊢
    rw [liftAssembly_faceStrength source target iota hiota hstrength]
    exact hpositive
  · calc
      temperature ≤ ∑ face ∈ edges,
          faceStrength source.interactionLaw assembly face := hweight
      _ = ∑ face ∈ edges,
          faceStrength target.interactionLaw (liftAssembly iota assembly) face := by
        refine Finset.sum_congr rfl fun face _ => ?_
        exact (liftAssembly_faceStrength source target iota hiota hstrength
          assembly face).symm

omit [DecidableEq SourceLabel] [DecidableEq TargetLabel] in
theorem liftAssembly_isAssembly (iota : SourceLabel → TargetLabel)
    {assembly : RawAssembly d (GluePort SourceLabel)}
    (hassembly : IsAssembly assembly) :
    IsAssembly (liftAssembly iota assembly) := by
  unfold IsAssembly at hassembly ⊢
  rw [liftAssembly_support]
  exact hassembly

/-- **The gadget, read in the carrier.**  Faces renamed, everything else -- the
temperature above all -- retained. -/
def liftSystem (S : System d SourceLabel) (target : GluePhysics TargetLabel)
    (iota : SourceLabel → TargetLabel) (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    System d TargetLabel where
  glue := target
  tileSet := S.tileSet.image (liftTile iota)
  seed := liftAssembly iota S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := by
    rw [liftAssembly_support]
    exact S.seed_finite
  seed_isAssembly := liftAssembly_isAssembly iota S.seed_isAssembly
  seed_usesOnly := liftAssembly_usesOnly iota S.seed_usesOnly
  seed_stable := liftAssembly_stable S.glue target iota hiota hstrength
    S.seed_stable

@[simp] theorem liftSystem_glue (S : System d SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    (liftSystem S target iota hiota hstrength).glue = target := rfl

@[simp] theorem liftSystem_tileSet (S : System d SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    (liftSystem S target iota hiota hstrength).tileSet
      = S.tileSet.image (liftTile iota) := rfl

@[simp] theorem liftSystem_seed (S : System d SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    (liftSystem S target iota hiota hstrength).seed = liftAssembly iota S.seed :=
  rfl

@[simp] theorem liftSystem_temperature (S : System d SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    (liftSystem S target iota hiota hstrength).temperature = S.temperature := rfl

/-! ## The lift as a relabeling

A total injective map is in particular an injective map of the used labels, so
the lifted system is the source system renamed in the checked sense as well.
The checked map sanitizes a face carrying an unused label; on inventory tiles
and on inventory-legal assemblies no such face exists, which is exactly what
turns the naive lift above into the checked one.
-/

/-- A total injective glue map, read as a map of the used labels. -/
def totalGlueMap (S : System d SourceLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota) : UsedGlueMap S TargetLabel where
  map := fun label _ => iota label
  map_injective := by
    intro a _ b _ h
    exact hiota h

omit [DecidableEq TargetLabel] in
@[simp] theorem totalGlueMap_map (S : System d SourceLabel)
    (iota : SourceLabel → TargetLabel) (hiota : Function.Injective iota)
    (label : SourceLabel) (h : S.UsedLabel label) :
    (totalGlueMap S iota hiota).map label h = iota label := rfl

omit [DecidableEq TargetLabel] in
/-- On a tile all of whose faces are used the checked relabeling is the naive
one. -/
theorem relabelTile_totalGlueMap (S : System d SourceLabel)
    (iota : SourceLabel → TargetLabel) (hiota : Function.Injective iota)
    {t : TileType d (GluePort SourceLabel)} (hfaces : S.FacesUsed t) :
    (totalGlueMap S iota hiota).relabelTile t = liftTile iota t := by
  funext e
  show (totalGlueMap S iota hiota).relabelPort (t e) = (t e).map iota
  cases hface : t e with
  | none => rfl
  | some label =>
      exact (totalGlueMap S iota hiota).relabelPort_some_of_used
        (hfaces e label hface)

omit [DecidableEq TargetLabel] in
/-- On an inventory-legal assembly the checked relabeling is the naive one. -/
theorem relabelAssembly_totalGlueMap (S : System d SourceLabel)
    (iota : SourceLabel → TargetLabel) (hiota : Function.Injective iota)
    {assembly : RawAssembly d (GluePort SourceLabel)}
    (huses : UsesOnly S.tileSet assembly) :
    (totalGlueMap S iota hiota).relabelAssembly assembly
      = liftAssembly iota assembly := by
  funext p
  cases hcell : assembly p with
  | none =>
      rw [UsedGlueMap.relabelAssembly_apply_none _ hcell,
        liftAssembly_none iota hcell]
  | some t =>
      rw [UsedGlueMap.relabelAssembly_apply_some _ hcell,
        liftAssembly_some iota hcell,
        relabelTile_totalGlueMap S iota hiota
          (S.facesUsed_of_usesOnly huses hcell)]

/-- **The lift is a relabeling.**  Every dynamics transport already proved for
`SystemRelabeling` therefore applies to the lifted gadget. -/
def relabeling (S : System d SourceLabel) (target : GluePhysics TargetLabel)
    (iota : SourceLabel → TargetLabel) (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue) :
    SystemRelabeling S (liftSystem S target iota hiota hstrength) where
  toUsedGlueMap := totalGlueMap S iota hiota
  strength_eq := fun label _ => hstrength label
  tileSet_eq := by
    show S.tileSet.image (liftTile iota)
      = S.tileSet.image (totalGlueMap S iota hiota).relabelTile
    refine Finset.image_congr ?_
    intro t ht
    exact (relabelTile_totalGlueMap S iota hiota
      (S.facesUsed_of_mem_tileSet (Finset.mem_coe.mp ht))).symm
  seed_eq :=
    (relabelAssembly_totalGlueMap S iota hiota S.seed_usesOnly).symm
  temperature_eq := rfl

@[simp] theorem relabeling_relabelTile (S : System d SourceLabel)
    (target : GluePhysics TargetLabel) (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota)
    (hstrength : ∀ glue, target.strength (iota glue) = S.glue.strength glue)
    {t : TileType d (GluePort SourceLabel)} (hfaces : S.FacesUsed t) :
    (relabeling S target iota hiota hstrength).relabelTile t = liftTile iota t :=
  relabelTile_totalGlueMap S iota hiota hfaces

end GlueLift
end ATAM
end Tile
