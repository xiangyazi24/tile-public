/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SystemRelabeling
public import Tile.ATAM.AlphabetExtension
public import Tile.ATAM.OriginParametric

@[expose] public section


/-!
# Relabelling transport of gadget contracts

A gadget family is designed and certified in its *own* glue alphabet.  The
platform runs on a single union alphabet — `PlatformInventory.PGlue`, or the
orientation-tagged `Fin 4 × L` of `Tile.ATAM.RotateContract` — into which each
family is pushed along its private injection.  `Tile.ATAM.SystemRelabeling`
already transports the *dynamics* across such a rename: legal states, one-step
production, omega runs, `Produces`, producibility and terminality.  What it
does not transport is the *contract* layer: `RegionChronology.Phase`,
`RimClean`, `RegionLocal`, `PortClosed`, `EnvBlank`, `RegionForced`,
`Gadget.Forced`, `Gadget.Step` and `Row`.

This file supplies exactly that missing half, and so closes the caveat left
open by `Tile.ATAM.GlueIdentification`: a family's certificate, proved in its
private label type, now reaches the platform's tagged label type *before* any
glue identification is performed.

## What is genuinely new here

Relabelling is not a rotation.  A quarter turn is a bijection on positions,
on face directions and on *all* tile types, so `RotateContract` can pull every
object back.  A relabelling `f : L → L'` moves no position and no direction at
all — every footprint, entry, exit, port and dead cell is literally unchanged —
but it is **not** surjective on tile types over `L'`, and it is injective only
where the inventory looks.  Three consequences shape every proof below.

* Statements quantified over target tile types split: a tile outside the image
  is outside the target inventory, hence attaches nowhere, so both sides of
  the clause are false and the clause holds vacuously.
* Injectivity is available only at the `System.FacesUsed` boundary, so a
  chronology whose tiles carry an unused glue cannot be recognized after the
  rename.  `UsedTiles` is the side condition that names this, and it is
  discharged by `usedTiles_of_mem_tileSet` for every chronology that places
  inventory tiles — that is, for every real gadget.
* The bond law is not assumed: `bondStrength_relabelTile` is *derived* from
  injectivity on used labels plus agreement of strengths, for the standard
  equal-labels glue law of `Tile.ATAM.Glue`.

## Genericity

Everything is stated in arbitrary dimension `d` and at arbitrary label
universes, for an arbitrary `SystemRelabeling`, which is strictly more general
than the ambient-map form a platform uses.  Section 3 supplies the bridge:
`ofInjOn` builds the relabelling datum from an ambient `f`, an `InjOn`
hypothesis on the used labels, and the four defining equations of the target
system.  Section 8 supplies the concrete injections a union alphabet offers.
-/

namespace Tile
namespace ATAM
namespace RelabelContract

open Geometry

/-! ## 1. The ambient relabelling maps

These are the total maps a platform actually writes down: a label map is
applied to every face, blanks staying blank.  They agree with the checked maps
of `SystemRelabeling` exactly on the used part of the alphabet (section 3), and
they are definitionally `Tile.Section4.Paper.PlatformInventory.relabel`. -/

section Ambient

universe u₁ u₂

variable {d : ℕ} {L : Type u₁} {M : Type u₂}

/-- Relabel one port; a blank port stays blank. -/
def relabelPort (f : L → M) (port : GluePort L) : GluePort M := port.map f

@[simp]
theorem relabelPort_none (f : L → M) : relabelPort f none = none := rfl

@[simp]
theorem relabelPort_some (f : L → M) (l : L) :
    relabelPort f (some l) = some (f l) := rfl

/-- Relabel one tile type, face by face. -/
def relabelTile (f : L → M) (t : TileType d (GluePort L)) :
    TileType d (GluePort M) := fun e => (t e).map f

@[simp]
theorem relabelTile_apply (f : L → M) (t : TileType d (GluePort L))
    (e : Direction d) : relabelTile f t e = (t e).map f := rfl

/-- Relabel one raw assembly, cell by cell.  Occupancy is untouched. -/
def relabelAssembly (f : L → M) (assembly : RawAssembly d (GluePort L)) :
    RawAssembly d (GluePort M) := fun p => (assembly p).map (relabelTile f)

/-- **Every nonblank face of `t` carries a label from `R`.**  This is the
alphabet-side separation predicate two families need against each other. -/
def LabelsIn (R : Set M) (t : TileType d (GluePort M)) : Prop :=
  ∀ (e : Direction d) (l : M), t e = some l → l ∈ R

/-- A relabelled tile carries only labels in the range of the relabelling. -/
theorem labelsIn_range (f : L → M) (t : TileType d (GluePort L)) :
    LabelsIn (Set.range f) (relabelTile (d := d) f t) := by
  intro e l hl
  rw [relabelTile_apply] at hl
  cases ht : t e with
  | none =>
      rw [ht] at hl
      exact absurd hl (by simp)
  | some a =>
      rw [ht] at hl
      have hl' : some (f a) = some l := hl
      exact ⟨a, Option.some.inj hl'⟩

end Ambient

/-! ## 2. The bond law, derived from injectivity

The one physical hypothesis a relabelling needs is that it changes no bond
weight between inventory tiles.  For the standard equal-labels law of
`Tile.ATAM.Glue` that hypothesis is not an assumption at all: it follows from
injectivity on the used labels together with agreement of the strengths.  Both
sides of the case split are exact — a mismatch stays a mismatch precisely
because `f` separates the two used labels. -/

section Law

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
variable [DecidableEq LabelA] [DecidableEq LabelB]

/-- The set of glue labels the inventory of `S` actually uses. -/
def usedSet (S : System d LabelA) : Set LabelA := {l | S.UsedLabel l}

@[simp]
theorem mem_usedSet {S : System d LabelA} {l : LabelA} :
    l ∈ usedSet S ↔ S.UsedLabel l := Iff.rfl

/-- **The relabelled law agrees with the source law on used-face tiles.**  This
is the `law_relabel` hypothesis of the contract layer, discharged for the
equal-labels glue physics from injectivity alone. -/
theorem bondStrength_relabelTile (S : System d LabelA) (G : GluePhysics LabelB)
    {f : LabelA → LabelB} (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → G.strength (f l) = S.glue.strength l)
    {t u : TileType d (GluePort LabelA)} (ht : S.FacesUsed t)
    (hu : S.FacesUsed u) (e : Direction d) :
    bondStrength G.interactionLaw (relabelTile f t) (relabelTile f u) e =
      bondStrength S.glue.interactionLaw t u e := by
  change G.bond ((t e).map f) ((u e.opposite).map f) =
    S.glue.bond (t e) (u e.opposite)
  cases hte : t e with
  | none => simp
  | some a =>
      cases hue : u e.opposite with
      | none => simp
      | some b =>
          have hua : S.UsedLabel a := ht e a hte
          have hub : S.UsedLabel b := hu e.opposite b hue
          change G.bond (some (f a)) (some (f b)) = S.glue.bond (some a) (some b)
          by_cases hab : a = b
          · subst hab
            rw [GluePhysics.bond_same, GluePhysics.bond_same]
            exact hstrength a hua
          · have hne : f a ≠ f b := fun hc => hab (hinj hua hub hc)
            rw [GluePhysics.bond_mismatch G hne,
              GluePhysics.bond_mismatch S.glue hab]

/-- **Disjoint label ranges form no bond.**  The equal-labels law is the whole
content: two ports either disagree or one of them is blank. -/
theorem bondStrength_eq_zero_of_labelsIn (G : GluePhysics LabelB)
    {R R' : Set LabelB} (hdisj : ∀ l ∈ R, l ∉ R')
    {u t : TileType d (GluePort LabelB)} (hu : LabelsIn R u)
    (ht : LabelsIn R' t) (e : Direction d) :
    bondStrength G.interactionLaw u t e = 0 := by
  change G.bond (u e) (t e.opposite) = 0
  cases hue : u e with
  | none => simp
  | some a =>
      cases hte : t e.opposite with
      | none => simp
      | some b =>
          refine GluePhysics.bond_mismatch G fun hab => ?_
          exact hdisj a (hu e a hue) (by rw [hab]; exact ht e.opposite b hte)

end Law

/-! ## 3. From an ambient injection to a system relabelling

`SystemRelabeling` renames the *used subtype* only, with checked defaults.  A
platform instead writes down a total map `f` and defines its target system by
the four equations below.  `ofInjOn` converts the second presentation into the
first, and `relabelTile_ofInjOn` says the two tile maps agree wherever a proof
can see them. -/

section Bridge

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
variable [DecidableEq LabelA] [DecidableEq LabelB]

/-- An ambient map injective on the used labels is a checked used-glue map. -/
def usedGlueMap (S : System d LabelA) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) : UsedGlueMap S LabelB where
  map := fun l _ => f l
  map_injective := by
    intro a ha b hb h
    exact hinj ha hb h

omit [DecidableEq LabelB] in
@[simp]
theorem usedGlueMap_map (S : System d LabelA) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) (l : LabelA) (h : S.UsedLabel l) :
    (usedGlueMap S hinj).map l h = f l := rfl

omit [DecidableEq LabelB] in
/-- On a used port the checked map is the ambient map. -/
theorem relabelPort_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) {port : GluePort LabelA}
    (hport : ∀ l, port = some l → S.UsedLabel l) :
    (usedGlueMap S hinj).relabelPort port = relabelPort f port := by
  cases port with
  | none => rfl
  | some l => exact UsedGlueMap.relabelPort_some_of_used _ (hport l rfl)

omit [DecidableEq LabelB] in
/-- On a used-face tile the checked map is the ambient map. -/
theorem relabelTile_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) {t : TileType d (GluePort LabelA)}
    (ht : S.FacesUsed t) :
    (usedGlueMap S hinj).relabelTile t = relabelTile f t :=
  funext fun e => relabelPort_usedGlueMap hinj fun _ h => ht e _ h

omit [DecidableEq LabelB] in
/-- On an inventory-legal assembly the checked map is the ambient map. -/
theorem relabelAssembly_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S))
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) :
    (usedGlueMap S hinj).relabelAssembly assembly = relabelAssembly f assembly := by
  funext p
  cases hcell : assembly p with
  | none =>
      rw [UsedGlueMap.relabelAssembly_apply_none _ hcell]
      change none = (assembly p).map _
      rw [hcell]; rfl
  | some t =>
      rw [UsedGlueMap.relabelAssembly_apply_some _ hcell,
        relabelTile_usedGlueMap hinj (S.facesUsed_of_usesOnly huses hcell)]
      change some (relabelTile f t) = (assembly p).map _
      rw [hcell]; rfl

/-- **The platform-facing constructor.**  A total label map, injective where
the inventory looks, with matching strengths, together with the four defining
equations of the target system, is exactly a `SystemRelabeling`. -/
def ofInjOn (S : System d LabelA) (T : System d LabelB) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → T.glue.strength (f l) = S.glue.strength l)
    (htiles : T.tileSet = S.tileSet.image (relabelTile f))
    (hseed : T.seed = relabelAssembly f S.seed)
    (htemperature : T.temperature = S.temperature) : SystemRelabeling S T where
  toUsedGlueMap := usedGlueMap S hinj
  strength_eq := hstrength
  tileSet_eq := by
    rw [htiles]
    exact Finset.image_congr fun t ht =>
      (relabelTile_usedGlueMap hinj (S.facesUsed_of_mem_tileSet ht)).symm
  seed_eq := by
    rw [hseed]
    exact (relabelAssembly_usedGlueMap hinj S.seed_usesOnly).symm
  temperature_eq := htemperature

/-- The derived tile map of `ofInjOn` is the ambient one on used-face tiles. -/
theorem relabelTile_ofInjOn (S : System d LabelA) (T : System d LabelB)
    {f : LabelA → LabelB} (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → T.glue.strength (f l) = S.glue.strength l)
    (htiles : T.tileSet = S.tileSet.image (relabelTile f))
    (hseed : T.seed = relabelAssembly f S.seed)
    (htemperature : T.temperature = S.temperature)
    {t : TileType d (GluePort LabelA)} (ht : S.FacesUsed t) :
    (ofInjOn S T hinj hstrength htiles hseed htemperature).relabelTile t =
      relabelTile f t :=
  relabelTile_usedGlueMap hinj ht

end Bridge

/-! ## 4. Elementary transport helpers

These are the surjectivity, injectivity and one-step facts every contract proof
below opens with.  All of them come from `SystemRelabeling`; they are named
here so that the contract proofs read as rewriting rather than bookkeeping.

The state equivalence itself is *not* new: `SystemRelabeling.stateEquiv` is
already an `Equiv`, with `relabelState` forwards and `symm.relabelState` back.
What section 4 adds is the pointwise reading of that equivalence that a
contract clause needs. -/

section Transport

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
variable [DecidableEq LabelA] [DecidableEq LabelB]
variable {S : System d LabelA} {T : System d LabelB}

/-- A relabelled inventory tile is a target inventory tile. -/
theorem relabelTile_mem (rho : SystemRelabeling S T)
    {t : TileType d (GluePort LabelA)} (ht : t ∈ S.tileSet) :
    rho.relabelTile t ∈ T.tileSet := by
  rw [rho.tileSet_eq]
  exact Finset.mem_image_of_mem _ ht

/-- **Every target inventory tile is a relabelled inventory tile.**  This is
what replaces `RotateContract`'s surjectivity on *all* tile types, which a
relabelling does not have. -/
theorem exists_relabelTile_mem (rho : SystemRelabeling S T)
    {t : TileType d (GluePort LabelB)} (ht : t ∈ T.tileSet) :
    ∃ t₀ ∈ S.tileSet, rho.relabelTile t₀ = t := by
  rw [rho.tileSet_eq] at ht
  exact Finset.mem_image.mp ht

/-- **Relabelling is injective at the used-face boundary.**  Off that boundary
it is not, which is why every clause reading a tile back carries a
`FacesUsed` hypothesis. -/
theorem relabelTile_injOn (rho : SystemRelabeling S T)
    {t u : TileType d (GluePort LabelA)} (ht : S.FacesUsed t)
    (hu : S.FacesUsed u) (h : rho.relabelTile t = rho.relabelTile u) : t = u := by
  rw [← rho.invGlueMap_relabelTile_relabelTile ht, h,
    rho.invGlueMap_relabelTile_relabelTile hu]

/-- **Every legal target state is a relabelled legal source state**, by the
inverse half of `SystemRelabeling.stateEquiv`. -/
theorem exists_relabelState (rho : SystemRelabeling S T) (st : T.State) :
    ∃ st₀ : S.State, rho.relabelState st₀ = st :=
  ⟨rho.symm.relabelState st, rho.relabelState_symm_relabelState st⟩

/-- A relabelled cell holds a relabelled tile exactly when the source cell
holds the source tile. -/
theorem apply_relabelState_eq_some (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d) {t : TileType d (GluePort LabelA)} (ht : S.FacesUsed t) :
    (rho.relabelState st).1 p = some (rho.relabelTile t) ↔ st.1 p = some t := by
  cases hcell : st.1 p with
  | none =>
      rw [rho.relabelState_val, rho.relabelAssembly_apply_none hcell]
      simp
  | some u =>
      rw [rho.relabelState_val, rho.relabelAssembly_apply_some hcell]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [relabelTile_injOn rho (S.facesUsed_of_usesOnly st.2.1 hcell) ht
          (Option.some.inj h)]
      · rw [Option.some.inj h]

/-- Vacancy transports and reflects, with no hypothesis. -/
theorem vacant_relabelState (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d) :
    Configuration.Vacant (rho.relabelState st).1 p ↔
      Configuration.Vacant st.1 p :=
  rho.vacant_relabelAssembly_iff st.1 p

/-- Directional contributions transport, in the legal-state phrasing. -/
theorem contribution_relabelState (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d) {t : TileType d (GluePort LabelA)} (ht : S.FacesUsed t)
    (e : Direction d) :
    contribution T.glue.interactionLaw (rho.relabelState st).1 p
        (rho.relabelTile t) e =
      contribution S.glue.interactionLaw st.1 p t e :=
  rho.contribution_relabelAssembly st.2.1 ht e

/-- **Attachability transports and reflects** for a used-face candidate.  The
forward direction needs inventory membership to travel back, which is exactly
`relabelTile_injOn` against the image inventory. -/
theorem canAttach_relabelState (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d) {t : TileType d (GluePort LabelA)} (ht : S.FacesUsed t) :
    T.CanAttach (rho.relabelState st) p (rho.relabelTile t) ↔ S.CanAttach st p t := by
  constructor
  · rintro ⟨hmem, hvac, hstrength⟩
    refine ⟨?_, (rho.vacant_relabelAssembly_iff st.1 p).mp hvac, ?_⟩
    · obtain ⟨t₀, ht₀, heq⟩ := exists_relabelTile_mem rho hmem
      rw [← relabelTile_injOn rho (S.facesUsed_of_mem_tileSet ht₀) ht heq]
      exact ht₀
    · rw [← rho.attachmentStrength_relabelAssembly st.2.1 ht, ← rho.temperature_eq]
      exact hstrength
  · intro h
    exact ⟨relabelTile_mem rho h.1, rho.enabledAt_relabelAssembly st.2.1 ht h.2⟩

/-- **A tile outside the image attaches nowhere**, so every clause forbidding
attachments need only be checked on relabelled inventory tiles. -/
theorem forall_not_canAttach (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d)
    (h : ∀ t ∈ S.tileSet, ¬T.CanAttach (rho.relabelState st) p (rho.relabelTile t)) :
    ∀ t, ¬T.CanAttach (rho.relabelState st) p t := by
  intro t hatt
  obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho hatt.1
  exact h t₀ ht₀ hatt

/-- **Taking a relabelled attachment is the relabelling of taking it.**  The
witness is irrelevant, so this holds for an arbitrary target-side proof. -/
theorem attachState_relabel (rho : SystemRelabeling S T) (st : S.State)
    (p : Position d) {t : TileType d (GluePort LabelA)}
    (h : S.CanAttach st p t)
    (h' : T.CanAttach (rho.relabelState st) p (rho.relabelTile t)) :
    T.attachState (rho.relabelState st) p (rho.relabelTile t) h' =
      rho.relabelState (S.attachState st p t h) := by
  refine Subtype.ext ?_
  rw [T.attachState_val]
  change (rho.relabelAssembly st.1).place p (rho.relabelTile t) =
    rho.relabelAssembly (S.attachState st p t h).1
  rw [S.attachState_val, rho.relabelAssembly_place]

/-! ## 5. Transport of the contract pieces

Positions are untouched by a relabelling, so every footprint, entry, exit, port
set and dead set below is literally the source one; only the tiles move.  The
side condition `UsedTiles` is what lets a chronology tile be recognized after
the rename, and it holds for every chronology that places inventory tiles. -/

/-- **Every tile the chronology places carries only used glues.**  Automatic
for a chronology of inventory tiles; see `usedTiles_of_mem_tileSet`. -/
def UsedTiles (S : System d LabelA) {N : ℕ} (C : RegionChronology S N) : Prop :=
  ∀ i, S.FacesUsed (C.tile i)

/-- A chronology placing inventory tiles satisfies the side condition. -/
theorem usedTiles_of_mem_tileSet {N : ℕ} {C : RegionChronology S N}
    (h : ∀ i, C.tile i ∈ S.tileSet) : UsedTiles S C :=
  fun i => S.facesUsed_of_mem_tileSet (h i)

/-- **The same chronology, relabelled.**  The footprint and the visited cells
are unchanged; only the payload tiles are renamed. -/
def RegionChronology.relabel {N : ℕ} (C : RegionChronology S N)
    (rho : SystemRelabeling S T) : RegionChronology T N where
  region := C.region
  pos := C.pos
  tile := fun i => rho.relabelTile (C.tile i)
  pos_mem := C.pos_mem
  pos_injective := C.pos_injective

@[simp]
theorem RegionChronology.relabel_region {N : ℕ} (C : RegionChronology S N)
    (rho : SystemRelabeling S T) :
    (RegionChronology.relabel C rho).region = C.region := rfl

@[simp]
theorem RegionChronology.relabel_pos {N : ℕ} (C : RegionChronology S N)
    (rho : SystemRelabeling S T) (i : Fin N) :
    (RegionChronology.relabel C rho).pos i = C.pos i := rfl

@[simp]
theorem RegionChronology.relabel_tile {N : ℕ} (C : RegionChronology S N)
    (rho : SystemRelabeling S T) (i : Fin N) :
    (RegionChronology.relabel C rho).tile i = rho.relabelTile (C.tile i) := rfl

/-- **A phase is a phase in any alphabet.** -/
theorem RegionChronology.phase_relabel {N : ℕ} (C : RegionChronology S N)
    (rho : SystemRelabeling S T) (hC : UsedTiles S C) (i : Fin (N + 1))
    (st : S.State) :
    (RegionChronology.relabel C rho).Phase i (rho.relabelState st) ↔ C.Phase i st :=
  and_congr (forall_congr' fun j => imp_congr_right fun _ =>
      apply_relabelState_eq_some rho st (C.pos j) (hC j))
    (forall_congr' fun j => imp_congr_right fun _ =>
      vacant_relabelState rho st (C.pos j))

/-- **A clean rim is clean in any alphabet.**  The backward direction consumes
the inventory surjectivity of section 4; a tile outside the image is not a
target inventory tile and never has to be considered. -/
theorem rimClean_relabel {N : ℕ} {C : RegionChronology S N}
    (rho : SystemRelabeling S T) (entry : Position d) (st : S.State) :
    RimClean T (RegionChronology.relabel C rho).region entry
        (rho.relabelState st) ↔
      RimClean S C.region entry st := by
  constructor
  · intro h p hp hvac e hout hent t ht
    rw [← contribution_relabelState rho st p (S.facesUsed_of_mem_tileSet ht) e]
    exact h p hp ((vacant_relabelState rho st p).mpr hvac) e hout hent
      (rho.relabelTile t) (relabelTile_mem rho ht)
  · intro h p hp hvac e hout hent t ht
    obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho ht
    rw [contribution_relabelState rho st p (S.facesUsed_of_mem_tileSet ht₀) e]
    exact h p hp ((vacant_relabelState rho st p).mp hvac) e hout hent t₀ ht₀

/-- **The local half of the contract is alphabet-parametric.** -/
theorem RegionLocal.relabel {N : ℕ} {C : RegionChronology S N} {entry : Position d}
    {Fed : S.State → Prop} (h : RegionLocal S C entry Fed)
    (rho : SystemRelabeling S T) (hC : UsedTiles S C) (Fed' : T.State → Prop)
    (hfed : ∀ st : S.State, Fed' (rho.relabelState st) ↔ Fed st) :
    RegionLocal T (RegionChronology.relabel C rho) entry Fed' := by
  refine ⟨h.entry_not_mem, ?_, ?_, ?_⟩
  · intro st hst
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [vacant_relabelState]
    exact h.fed_occupied st₀ ((hfed st₀).mp hst)
  · intro i st hphase hrim hfd p hp t
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [RegionChronology.phase_relabel C rho hC] at hphase
    rw [rimClean_relabel] at hrim
    constructor
    · intro hatt
      obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho hatt.1
      rw [canAttach_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀)] at hatt
      obtain ⟨hpos, htile⟩ :=
        (h.unique_inside i st₀ hphase hrim ((hfed st₀).mp hfd) p hp t₀).mp hatt
      exact ⟨hpos, congrArg rho.relabelTile htile⟩
    · rintro ⟨rfl, rfl⟩
      have hgoal : T.CanAttach (rho.relabelState st₀) (C.pos i)
          (rho.relabelTile (C.tile i)) :=
        (canAttach_relabelState rho st₀ (C.pos i) (hC i)).mpr
          ((h.unique_inside i st₀ hphase hrim ((hfed st₀).mp hfd) (C.pos i)
            (C.pos_mem i) (C.tile i)).mpr ⟨rfl, rfl⟩)
      exact hgoal
  · intro st hphase hrim hfd p hp
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [RegionChronology.phase_relabel C rho hC] at hphase
    rw [rimClean_relabel] at hrim
    refine forall_not_canAttach rho st₀ p fun t₀ ht₀ => ?_
    rw [canAttach_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀)]
    exact h.done_inside st₀ hphase hrim ((hfed st₀).mp hfd) p hp t₀

/-- Reading a port-closure clause as a bond, so that the relabelled law of
section 2 applies to it verbatim. -/
theorem strength_eq_bondStrength {PortState : Type*}
    (law : Model.InteractionLaw PortState) (t u : TileType d PortState)
    (e : Direction d) :
    law.strength (t e.opposite) (u e) = bondStrength law t u e.opposite := by
  unfold bondStrength
  rw [Direction.opposite_opposite]

/-- **Port closure is alphabet-parametric.**  It is a statement about the
alphabet alone, and the declared port set does not move. -/
theorem PortClosed.relabel {N : ℕ} {C : RegionChronology S N}
    {ports : Finset (Position d)} (h : PortClosed S C ports)
    (rho : SystemRelabeling S T) (hC : UsedTiles S C) :
    PortClosed T (RegionChronology.relabel C rho) ports := by
  intro i e hout hport t ht
  obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho ht
  rw [RegionChronology.relabel_tile, strength_eq_bondStrength,
    rho.bondStrength_relabelTile (S.facesUsed_of_mem_tileSet ht₀) (hC i),
    ← strength_eq_bondStrength]
  exact h i e hout hport t₀ ht₀

/-- **The environment hypothesis is alphabet-parametric.**  Both clauses are
statements about producible states, and producibility transports and reflects
along a relabelling. -/
theorem EnvBlank.relabel {N : ℕ} {C : RegionChronology S N} {entry : Position d}
    {dead : Finset (Position d)} (h : EnvBlank S C entry dead)
    (rho : SystemRelabeling S T) :
    EnvBlank T (RegionChronology.relabel C rho) entry dead := by
  refine ⟨?_, ?_⟩
  · intro st hprod
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [rimClean_relabel]
    exact h.rim st₀ ((rho.producible_relabelState_iff st₀).mp hprod)
  · intro st hprod q hq
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [vacant_relabelState]
    exact h.occupied st₀ ((rho.producible_relabelState_iff st₀).mp hprod) q hq

/-! ## 6. The contract itself -/

/-- The four state-quantified clauses of a full contract are a local
contract. -/
theorem RegionForced.toLocal {N : ℕ} {C : RegionChronology S N}
    {entry exit : Position d} {Fed : S.State → Prop}
    (h : RegionForced S C entry exit Fed) : RegionLocal S C entry Fed :=
  ⟨h.entry_not_mem, h.fed_occupied, h.unique_inside, h.done_inside⟩

/-- **A gadget contract relabels into a gadget contract.**  This is the theorem
the whole file exists for: a family certified in its private alphabet keeps its
contract inside the platform's union alphabet, at no proof cost.

The four state-quantified clauses come from `RegionLocal.relabel`.  The three
remaining clauses each mention `attachState`, and each is discharged by pushing
the relabelling through the placement with `attachState_relabel` and then
reading the source clause.  `outside_frozen` additionally splits on whether the
outside candidate is in the target inventory at all. -/
theorem RegionForced.relabel {N : ℕ} {C : RegionChronology S N}
    {entry exit : Position d} {Fed : S.State → Prop}
    (h : RegionForced S C entry exit Fed) (rho : SystemRelabeling S T)
    (hC : UsedTiles S C) (Fed' : T.State → Prop)
    (hfed : ∀ st : S.State, Fed' (rho.relabelState st) ↔ Fed st) :
    RegionForced T (RegionChronology.relabel C rho) entry exit Fed' := by
  have hloc := RegionLocal.relabel (RegionForced.toLocal h) rho hC Fed' hfed
  refine ⟨hloc.entry_not_mem, hloc.fed_occupied, hloc.unique_inside,
    hloc.done_inside, ?_, ?_, ?_⟩
  · intro i st hprod hatt hphase hfd p hp hx t
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    have hatt₀ : S.CanAttach st₀ (C.pos i) (C.tile i) :=
      (canAttach_relabelState rho st₀ (C.pos i) (hC i)).mp hatt
    have hkey : T.attachState (rho.relabelState st₀)
        ((RegionChronology.relabel C rho).pos i)
        ((RegionChronology.relabel C rho).tile i) hatt =
          rho.relabelState (S.attachState st₀ (C.pos i) (C.tile i) hatt₀) :=
      attachState_relabel rho st₀ (C.pos i) hatt₀ hatt
    rw [hkey]
    by_cases htmem : t ∈ T.tileSet
    · obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho htmem
      rw [canAttach_relabelState rho _ p (S.facesUsed_of_mem_tileSet ht₀),
        canAttach_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀)]
      exact h.outside_frozen i st₀ ((rho.producible_relabelState_iff st₀).mp hprod)
        hatt₀ ((RegionChronology.phase_relabel C rho hC i.castSucc st₀).mp hphase)
        ((hfed st₀).mp hfd) p hp hx t₀
    · exact ⟨fun hc => absurd hc.1 htmem, fun hc => absurd hc.1 htmem⟩
  · intro st hprod i hphase p t hatt hrim hp
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho hatt.1
    have hused : S.FacesUsed t₀ := S.facesUsed_of_mem_tileSet ht₀
    have hatt₀ : S.CanAttach st₀ p t₀ :=
      (canAttach_relabelState rho st₀ p hused).mp hatt
    rw [rimClean_relabel] at hrim
    rw [attachState_relabel rho st₀ p hatt₀ hatt, rimClean_relabel]
    exact h.rim_preserved st₀ ((rho.producible_relabelState_iff st₀).mp hprod) i
      ((RegionChronology.phase_relabel C rho hC i st₀).mp hphase) p t₀ hatt₀ hrim hp
  · intro st hprod p t hatt hfd hne
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho hatt.1
    have hused : S.FacesUsed t₀ := S.facesUsed_of_mem_tileSet ht₀
    have hatt₀ : S.CanAttach st₀ p t₀ :=
      (canAttach_relabelState rho st₀ p hused).mp hatt
    rw [attachState_relabel rho st₀ p hatt₀ hatt, hfed]
    exact h.fed_preserved st₀ ((rho.producible_relabelState_iff st₀).mp hprod) p t₀
      hatt₀ ((hfed st₀).mp hfd) hne

/-! ## 7. Links, seams and rows -/

/-- **One link of a row, relabelled.**  The feeding predicate travels by the
inverse state equivalence, which is the only way to phrase a predicate on the
target state space in terms of the source one. -/
noncomputable def Gadget.relabel (G : Gadget S) (rho : SystemRelabeling S T) :
    Gadget T where
  size := G.size
  chronology := RegionChronology.relabel G.chronology rho
  entry := G.entry
  exit := G.exit
  Fed := fun st => G.Fed (rho.symm.relabelState st)

@[simp]
theorem Gadget.relabel_size (G : Gadget S) (rho : SystemRelabeling S T) :
    (Gadget.relabel G rho).size = G.size := rfl

@[simp]
theorem Gadget.relabel_chronology (G : Gadget S) (rho : SystemRelabeling S T) :
    (Gadget.relabel G rho).chronology = RegionChronology.relabel G.chronology rho :=
  rfl

@[simp]
theorem Gadget.relabel_entry (G : Gadget S) (rho : SystemRelabeling S T) :
    (Gadget.relabel G rho).entry = G.entry := rfl

@[simp]
theorem Gadget.relabel_exit (G : Gadget S) (rho : SystemRelabeling S T) :
    (Gadget.relabel G rho).exit = G.exit := rfl

/-- The relabelled link is fed at a relabelled state exactly when the source
link is fed at the source state. -/
theorem Gadget.relabel_fed (G : Gadget S) (rho : SystemRelabeling S T)
    (st : S.State) :
    (Gadget.relabel G rho).Fed (rho.relabelState st) ↔ G.Fed st := by
  change G.Fed (rho.symm.relabelState (rho.relabelState st)) ↔ G.Fed st
  rw [rho.symm_relabelState_relabelState]

/-- **A forced link relabels into a forced link.** -/
theorem Gadget.Forced.relabel {G : Gadget S} (h : G.Forced)
    (rho : SystemRelabeling S T) (hC : UsedTiles S G.chronology) :
    (Gadget.relabel G rho).Forced :=
  RegionForced.relabel h rho hC _ (Gadget.relabel_fed G rho)

/-- **A seam relabels into a seam.**  Six of the ten clauses are footprint,
position or neighbour statements and are unmoved; the remaining four are a
contribution, a phase, a rim and an attachability, each discharged by the
corresponding transport of sections 4 and 5. -/
theorem Step.relabel {A B : Gadget S} (h : Gadget.Step A B)
    (rho : SystemRelabeling S T) (hA : UsedTiles S A.chronology)
    (hB : UsedTiles S B.chronology) :
    Gadget.Step (Gadget.relabel A rho) (Gadget.relabel B rho) := by
  refine ⟨h.disj, h.seam, h.exitCell, h.covered, h.entryMem, h.entryFar, ?_, ?_,
    ?_, ?_⟩
  · intro st p hp e hin hne t ht
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho ht
    rw [contribution_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀) e]
    exact h.back st₀ p hp e hin hne t₀ ht₀
  · intro st p hp e hin hne t ht
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    obtain ⟨t₀, ht₀, rfl⟩ := exists_relabelTile_mem rho ht
    rw [contribution_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀) e]
    exact h.fwd st₀ p hp e hin hne t₀ ht₀
  · intro st hphase
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    rw [Gadget.relabel_fed]
    exact h.fed st₀
      ((RegionChronology.phase_relabel A.chronology rho hA (Fin.last A.size) st₀).mp
        hphase)
  · intro j st hphase hrim hzero p hp
    obtain ⟨st₀, rfl⟩ := exists_relabelState rho st
    have hphaseA : A.chronology.Phase j.castSucc st₀ :=
      (RegionChronology.phase_relabel A.chronology rho hA j.castSucc st₀).mp hphase
    have hrimB : RimClean S B.chronology.region B.entry st₀ :=
      (rimClean_relabel rho B.entry st₀).mp hrim
    have hzeroB : B.chronology.Phase 0 st₀ :=
      (RegionChronology.phase_relabel B.chronology rho hB 0 st₀).mp hzero
    refine forall_not_canAttach rho st₀ p fun t₀ ht₀ => ?_
    rw [canAttach_relabelState rho st₀ p (S.facesUsed_of_mem_tileSet ht₀)]
    exact h.dormant j st₀ hphaseA hrimB hzeroB p hp t₀

/-- Concatenating two chronologies commutes with a relabelling. -/
theorem RegionChronology.append_relabel {N₁ N₂ : ℕ} (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    (rho : SystemRelabeling S T)
    (hdisj' : Disjoint (RegionChronology.relabel C₁ rho).region
      (RegionChronology.relabel C₂ rho).region) :
    RegionChronology.relabel (C₁.append C₂ hdisj) rho =
      (RegionChronology.relabel C₁ rho).append (RegionChronology.relabel C₂ rho)
        hdisj' := by
  refine RegionChronology.ext' rfl rfl ?_
  funext i
  induction i using Fin.addCases with
  | left j => simp
  | right j => simp

/-- The side condition of section 5 is stable under concatenation. -/
theorem usedTiles_append {N₁ N₂ : ℕ} {C₁ : RegionChronology S N₁}
    {C₂ : RegionChronology S N₂} (h₁ : UsedTiles S C₁) (h₂ : UsedTiles S C₂)
    (hdisj : Disjoint C₁.region C₂.region) : UsedTiles S (C₁.append C₂ hdisj) := by
  intro i
  induction i using Fin.addCases with
  | left j => rw [RegionChronology.append_tile_left]; exact h₁ j
  | right j => rw [RegionChronology.append_tile_right]; exact h₂ j

/-- Two chronologies with the same footprint, cells and tiles are equal. -/
theorem gadget_ext {G H : Gadget T} (hsize : G.size = H.size)
    (hchr : HEq G.chronology H.chronology) (hentry : G.entry = H.entry)
    (hexit : G.exit = H.exit) (hfed : G.Fed = H.Fed) : G = H := by
  obtain ⟨n, c, e, x, f⟩ := G
  obtain ⟨n', c', e', x', f'⟩ := H
  cases hsize
  cases hchr
  cases hentry
  cases hexit
  cases hfed
  rfl

/-- **Welding commutes with a relabelling**, which is what lets an induction
over a row commute with the rename. -/
theorem Gadget.seq_relabel (A B : Gadget S) (h : Gadget.Step A B)
    (rho : SystemRelabeling S T)
    (h' : Gadget.Step (Gadget.relabel A rho) (Gadget.relabel B rho)) :
    Gadget.relabel (A.seq B h) rho =
      (Gadget.relabel A rho).seq (Gadget.relabel B rho) h' :=
  gadget_ext rfl (heq_of_eq (RegionChronology.append_relabel A.chronology
    B.chronology h.disj rho h'.disj)) rfl rfl rfl

/-- **A whole row relabels into a whole row.**  Arbitrary width, one
induction. -/
theorem Row.relabel {A R : Gadget S} {l : List (Gadget S)} (hrow : Row S A l R)
    (rho : SystemRelabeling S T) :
    UsedTiles S A.chronology → (∀ B ∈ l, UsedTiles S B.chronology) →
      Row T (Gadget.relabel A rho) (l.map fun G => Gadget.relabel G rho)
        (Gadget.relabel R rho) := by
  induction hrow with
  | nil A => exact fun _ _ => Row.nil _
  | @cons A B rest R h tail ih =>
      intro hA hl
      have hB : UsedTiles S B.chronology := hl B (by simp)
      have h' : Gadget.Step (Gadget.relabel A rho) (Gadget.relabel B rho) :=
        Step.relabel h rho hA hB
      rw [List.map_cons]
      refine Row.cons h' ?_
      rw [← Gadget.seq_relabel A B h rho h']
      exact ih (usedTiles_append hA hB h.disj)
        fun G hG => hl G (List.mem_cons_of_mem _ hG)

end Transport

/-! ## 8. Alphabet extension, and the concrete injections

A platform stocks several relabelled families side by side.  Two facts survive
the rename: the extension relation, which is a statement about inventories and
temperatures only, and inertness, which is a statement about the disjointness
of the two label ranges. -/

section Platform

universe u v w

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v} {LabelC : Type w}
variable [DecidableEq LabelA] [DecidableEq LabelB]

/-- **Alphabet extension is relabelling-covariant.**  Two systems relabelled
along the *same* map into the same glue physics still extend each other; no
injectivity is needed, because both inventories move by the same image. -/
theorem Extends.relabel {S S' : System d LabelA} {T T' : System d LabelB}
    {f : LabelA → LabelB} (h : AlphabetExtension.Extends S S')
    (hglue : T'.glue = T.glue)
    (htiles : T.tileSet = S.tileSet.image (relabelTile f))
    (htiles' : T'.tileSet = S'.tileSet.image (relabelTile f))
    (htemperature : T.temperature = S.temperature)
    (htemperature' : T'.temperature = S'.temperature) :
    AlphabetExtension.Extends T T' where
  glue_eq := hglue
  tileSet_subset := by
    rw [htiles, htiles']
    exact Finset.image_subset_image h.tileSet_subset
  temperature_eq := by
    rw [htemperature', htemperature, h.temperature_eq]

/-- **Two families with disjoint label ranges are inert against each other.**
The hypothesis is exactly the alphabet separation a tagged union provides: the
private family being protected carries labels from `R`, everything the
extension adds carries labels from `R'`, and the two sets are disjoint. -/
theorem Inert.relabel {S S' : System d LabelB} {R R' : Set LabelB}
    (hdisj : ∀ l ∈ R, l ∉ R')
    {priv : Finset (TileType d (GluePort LabelB))}
    (hpriv : ∀ t ∈ priv, LabelsIn R t)
    (hnew : ∀ u ∈ S'.tileSet \ S.tileSet, LabelsIn R' u) :
    AlphabetExtension.Inert S S' priv := by
  intro u hu t ht e
  refine ⟨AlphabetExtension.not_mem_positiveBondTable_of_eq_zero ?_,
    AlphabetExtension.not_mem_positiveBondTable_of_eq_zero ?_⟩
  · exact bondStrength_eq_zero_of_labelsIn S'.glue
      (fun l hl hl' => hdisj l hl' hl) (hnew u hu) (hpriv t ht) e
  · exact bondStrength_eq_zero_of_labelsIn S'.glue hdisj (hpriv t ht)
      (hnew u hu) e

omit [DecidableEq LabelA] in
/-- **The platform-facing form.**  Two families relabelled by maps whose ranges
never meet stay inert, whatever their private alphabets were. -/
theorem inert_of_disjoint_range {S S' : System d LabelB} {f : LabelA → LabelB}
    {g : LabelC → LabelB} (hfg : ∀ a b, f a ≠ g b)
    {priv : Finset (TileType d (GluePort LabelB))}
    (hpriv : ∀ t ∈ priv, ∃ t₀ : TileType d (GluePort LabelA),
      relabelTile f t₀ = t)
    (hnew : ∀ u ∈ S'.tileSet \ S.tileSet, ∃ u₀ : TileType d (GluePort LabelC),
      relabelTile g u₀ = u) :
    AlphabetExtension.Inert S S' priv := by
  refine Inert.relabel (R := Set.range f) (R' := Set.range g) ?_ ?_ ?_
  · rintro l ⟨a, rfl⟩ ⟨b, hb⟩
    exact hfg a b hb.symm
  · intro t ht
    obtain ⟨t₀, rfl⟩ := hpriv t ht
    exact labelsIn_range f t₀
  · intro u hu
    obtain ⟨u₀, rfl⟩ := hnew u hu
    exact labelsIn_range g u₀

/-! ### The concrete injections

A union alphabet is reached by one of three maps: an outright injection, a
constructor of a tagged product such as `RotateContract`'s `Fin 4 × L`, or a
constructor of a sum such as `PlatformInventory.PGlue`.  Each is injective, and
in the tagged cases distinct tags give disjoint ranges — which is exactly the
hypothesis `inert_of_disjoint_range` consumes. -/

omit [DecidableEq LabelB] in
/-- An injective map is injective on the used labels. -/
theorem injOn_of_injective (S : System d LabelA) {f : LabelA → LabelB}
    (hf : Function.Injective f) : Set.InjOn f (usedSet S) :=
  fun _ _ _ _ h => hf h

omit [DecidableEq LabelA] in
/-- **The tag map is injective**, so a family pushed into `Tag × L` keeps its
certificates. -/
theorem injective_tag {Tag : Type*} (k : Tag) :
    Function.Injective (fun l : LabelA => (k, l)) :=
  fun _ _ h => congrArg Prod.snd h

/-- Tagging by `k` is injective on the used labels. -/
theorem injOn_tag {Tag : Type*} (S : System d LabelA) (k : Tag) :
    Set.InjOn (fun l : LabelA => (k, l)) (usedSet S) :=
  injOn_of_injective S (injective_tag k)

omit [DecidableEq LabelA] in
/-- **Distinct tags give disjoint ranges**, the hypothesis of
`inert_of_disjoint_range` at the tagged-product alphabet. -/
theorem tag_ne {Tag : Type*} {k k' : Tag} (hne : k ≠ k') (a b : LabelA) :
    (k, a) ≠ ((k', b) : Tag × LabelA) :=
  fun h => hne (congrArg Prod.fst h)

omit [DecidableEq LabelA] in
/-- **The left sum injection is injective.** -/
theorem injective_inl : Function.Injective (Sum.inl : LabelA → LabelA ⊕ LabelC) :=
  fun _ _ h => Sum.inl.inj h

omit [DecidableEq LabelA] in
/-- **The right sum injection is injective.** -/
theorem injective_inr : Function.Injective (Sum.inr : LabelC → LabelA ⊕ LabelC) :=
  fun _ _ h => Sum.inr.inj h

/-- The left injection is injective on the used labels. -/
theorem injOn_inl (S : System d LabelA) :
    Set.InjOn (Sum.inl : LabelA → LabelA ⊕ LabelC) (usedSet S) :=
  injOn_of_injective S injective_inl

omit [DecidableEq LabelA] in
/-- **The two sum injections have disjoint ranges**, the hypothesis of
`inert_of_disjoint_range` at an abstract sum alphabet. -/
theorem inl_ne_inr (a : LabelA) (b : LabelC) :
    (Sum.inl a : LabelA ⊕ LabelC) ≠ Sum.inr b := by simp

end Platform

/-! ## 9. Axiom audit -/

#print axioms RegionChronology.phase_relabel
#print axioms rimClean_relabel
#print axioms RegionLocal.relabel
#print axioms PortClosed.relabel
#print axioms EnvBlank.relabel
#print axioms RegionForced.relabel
#print axioms Gadget.Forced.relabel
#print axioms Step.relabel
#print axioms Row.relabel
#print axioms Extends.relabel
#print axioms Inert.relabel
#print axioms inert_of_disjoint_range
#print axioms bondStrength_relabelTile
#print axioms ofInjOn

end RelabelContract
end ATAM
end Tile
