/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalTarget
public import Tile.Simulation.RelabelTarget
public import Tile.Simulation.IntrinsicUniversality
public import Tile.ATAM.RelabelContract

@[expose] public section


/-!
# Every finite tile system is a relabeling of a canonical code

`CoversUpTo admissible targetClass` asks that every target in the class be
the `SystemRelabeling` image of the decoded system of an admissible valid
`CanonicalTargetCode`.  This file discharges it for every finite tile system:
`CanonicalTargetCode.ofSystem` serializes the used glue labels (enumerated
as a list), the inventory (faces in the canonical direction order, glue ids
by position in that list), the finite seed (coordinate vectors and tile
ids), and the temperature; `ofSystem_valid` checks well-formedness, and
`relabelingOfSystem` is the checked relabeling from the decoded system back
onto the original one.

The unused-label problem is solved by one dummy glue: the serialized
strength list carries a trailing `0`, and every label the inventory never
shows is sent to that last id.  Inventory faces never reach it, so the map
is injective where a relabeling looks.

The seed conditions of `Valid` are proved by *ambient* transport
(`stable_relabelAssembly_ambient`, `isAssembly_relabelAssembly_ambient`):
the decoded seed is literally the relabeled original seed, and the equal-
labels bond law is preserved by any map injective on the used labels with
matching strengths.  This avoids the circularity of needing the relabeling
before the decoded system exists.

`coversUpTo_singletonSeed` records the instance the endgame consumes: the
singleton-seed temperature-one class is covered by codes with temperature
`1` and exactly one seed entry.
-/

namespace Tile
namespace Simulation

open ATAM
open Tile.ATAM.RelabelContract

universe u v

/-! ## 1. Ambient transport of the seed conditions -/

section Ambient

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]

omit [DecidableEq LabelA] [DecidableEq LabelB] in
/-- Ambient relabeling preserves the support exactly. -/
theorem relabelAssembly_support_ambient (f : LabelA → LabelB)
    (assembly : RawAssembly d (GluePort LabelA)) :
    (relabelAssembly f assembly).support = assembly.support := by
  ext p
  simp [Configuration.mem_support, relabelAssembly]

omit [DecidableEq LabelA] [DecidableEq LabelB] in
/-- Assemblyhood transports along any ambient relabeling. -/
theorem isAssembly_relabelAssembly_ambient (f : LabelA → LabelB)
    {assembly : RawAssembly d (GluePort LabelA)} (h : IsAssembly assembly) :
    IsAssembly (relabelAssembly f assembly) := by
  refine ⟨?_, ?_⟩
  · rw [relabelAssembly_support_ambient]; exact h.1
  · rw [relabelAssembly_support_ambient]; exact h.2

/-- Oriented-face strength transports along a map injective on the used
labels with matching strengths, over inventory-legal assemblies. -/
theorem faceStrength_relabelAssembly_ambient (S : System d LabelA) (G : GluePhysics LabelB)
    {f : LabelA → LabelB} (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → G.strength (f l) = S.glue.strength l)
    {assembly : RawAssembly d (GluePort LabelA)} (huses : UsesOnly S.tileSet assembly)
    (fc : Geometry.Face d) :
    faceStrength G.interactionLaw (relabelAssembly f assembly) fc =
      faceStrength S.glue.interactionLaw assembly fc := by
  unfold faceStrength
  cases hcell : assembly fc.cell with
  | none =>
      cases hneighbor : assembly fc.neighbor <;> simp [relabelAssembly, hcell, hneighbor]
  | some tile =>
      cases hneighbor : assembly fc.neighbor with
      | none => simp [relabelAssembly, hcell, hneighbor]
      | some neighbor =>
          simp only [relabelAssembly, hcell, hneighbor, Option.map_some]
          exact bondStrength_relabelTile S G hinj hstrength
            (S.facesUsed_of_usesOnly huses hcell) (S.facesUsed_of_usesOnly huses hneighbor)
            fc.direction

/-- Weighted-cut stability transports along a map injective on the used
labels with matching strengths, over inventory-legal assemblies. -/
theorem stable_relabelAssembly_ambient (S : System d LabelA) (G : GluePhysics LabelB)
    {f : LabelA → LabelB} (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → G.strength (f l) = S.glue.strength l)
    {assembly : RawAssembly d (GluePort LabelA)} (huses : UsesOnly S.tileSet assembly)
    {temperature : ℕ} (hstable : Stable temperature S.glue.interactionLaw assembly) :
    Stable temperature G.interactionLaw (relabelAssembly f assembly) := by
  intro side hcut
  have hcutA : NontrivialCut assembly side := by
    rcases hcut with ⟨⟨p, hp, hpside⟩, ⟨q, hq, hqside⟩⟩
    rw [relabelAssembly_support_ambient] at hp hq
    exact ⟨⟨p, hp, hpside⟩, ⟨q, hq, hqside⟩⟩
  rcases hstable side hcutA with ⟨edges, hedges, hweight⟩
  refine ⟨edges, fun fc hf => ?_, ?_⟩
  · rcases hedges fc hf with ⟨hfalse, htrue, hpositive⟩
    refine ⟨hfalse, htrue, ?_⟩
    unfold PositiveBond
    rw [faceStrength_relabelAssembly_ambient S G hinj hstrength huses]
    exact hpositive
  · calc
      temperature ≤ ∑ fc ∈ edges, faceStrength S.glue.interactionLaw assembly fc := hweight
      _ = ∑ fc ∈ edges, faceStrength G.interactionLaw (relabelAssembly f assembly) fc :=
        Finset.sum_congr rfl fun fc _ =>
          (faceStrength_relabelAssembly_ambient S G hinj hstrength huses fc).symm

omit [DecidableEq LabelB] in
/-- A map injective on the used labels relabels used-face tiles injectively. -/
theorem relabelTile_injOn_ambient (S : System d LabelA) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) {t u : TileType d (GluePort LabelA)}
    (ht : S.FacesUsed t) (hu : S.FacesUsed u) (h : relabelTile f t = relabelTile f u) :
    t = u := by
  funext e
  have he := congrFun h e
  simp only [relabelTile_apply] at he
  cases hte : t e with
  | none =>
      cases hue : u e with
      | none => rfl
      | some b => rw [hte, hue] at he; exact absurd he (by simp)
  | some a =>
      cases hue : u e with
      | none => rw [hte, hue] at he; exact absurd he (by simp)
      | some b =>
          rw [hte, hue] at he
          simp only [Option.map_some, Option.some.injEq] at he
          rw [hinj (ht e a hte) (hu e b hue) he]

end Ambient

/-! ## 2. List helpers -/

section Lists

variable {α : Type u} [DecidableEq α]

/-- The first element equal to a member is that member. -/
theorem find?_eq_mem {p : α} : ∀ {l : List α}, p ∈ l →
    l.find? (fun x => decide (x = p)) = some p
  | [], h => absurd h (by simp)
  | a :: _, h => by
      by_cases hap : a = p
      · subst hap
        simp
      · rw [List.find?_cons_of_neg (by simp [hap])]
        exact find?_eq_mem (List.mem_of_ne_of_mem (Ne.symm hap) h)

/-- No element equals a nonmember. -/
theorem find?_eq_none_of_not_mem {p : α} {l : List α} (h : p ∉ l) :
    l.find? (fun x => decide (x = p)) = none := by
  rw [List.find?_eq_none]
  intro x hx hxp
  exact h (by rw [← of_decide_eq_true hxp]; exact hx)

end Lists

/-! ## 3. Serializing a finite tile system -/

namespace CanonicalTargetCode

variable {d : ℕ} {LabelA : Type u} [DecidableEq LabelA] (S : System d LabelA)

/-- The used glue labels, enumerated. -/
noncomputable def usedList : List LabelA := S.usedLabels.toList

theorem usedList_nodup : (usedList S).Nodup := Finset.nodup_toList _

theorem mem_usedList {l : LabelA} : l ∈ usedList S ↔ S.UsedLabel l := by
  rw [usedList, Finset.mem_toList, S.mem_usedLabels_iff]

/-- The glue id of a label: its position in the used list; a label the
inventory never shows gets the dummy id `(usedList S).length`. -/
noncomputable def glueId (l : LabelA) : ℕ := (usedList S).idxOf l

theorem glueId_lt {l : LabelA} (h : S.UsedLabel l) : glueId S l < (usedList S).length :=
  List.idxOf_lt_length_iff.mpr ((mem_usedList S).mpr h)

theorem glueId_le (l : LabelA) : glueId S l ≤ (usedList S).length := by
  by_cases h : l ∈ usedList S
  · exact (List.idxOf_lt_length_iff.mpr h).le
  · exact (List.idxOf_eq_length h).le

theorem usedList_glueId {l : LabelA} (h : S.UsedLabel l) :
    (usedList S)[glueId S l]'(glueId_lt S h) = l :=
  List.getElem_idxOf _

theorem glueId_injOn : Set.InjOn (glueId S) (usedSet S) := by
  intro a ha b hb h
  have ea := usedList_glueId S ha
  have eb := usedList_glueId S hb
  rw [← ea, ← eb]
  simp only [h]

/-- The canonical face entry at position `k`: the glue id of the face whose
canonical index is `k`. -/
noncomputable def faceEntry (t : TileType d (GluePort LabelA)) (k : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ e : Geometry.Direction d, directionIndex e = k then
    (t (Classical.choose h)).map (glueId S)
  else none

theorem faceEntry_directionIndex (t : TileType d (GluePort LabelA)) (e : Geometry.Direction d) :
    faceEntry S t (directionIndex e) = (t e).map (glueId S) := by
  unfold faceEntry
  rw [dif_pos ⟨e, rfl⟩]
  congr 2
  exact directionIndex_injective (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', directionIndex e' =
    directionIndex e))

/-- A tile serialized in the canonical direction order. -/
noncomputable def encodeTile (t : TileType d (GluePort LabelA)) : TileCode :=
  ⟨List.ofFn fun k : Fin (2 * d) => faceEntry S t k.val⟩

/-- A position serialized as its coordinate list. -/
def encodePosition (p : Geometry.Position d) : PositionCode :=
  ⟨List.ofFn fun i : Fin d => p i⟩

theorem decode_encodePosition (p : Geometry.Position d) :
    (encodePosition p).decode d = p := by
  funext i
  simp only [PositionCode.decode, encodePosition, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    i.isLt, dif_pos, Option.getD_some]

/-- The runtime id of an inventory tile. -/
noncomputable def tileId (t : TileType d (GluePort LabelA)) : ℕ := S.tileSet.toList.idxOf t

/-- The occupied seed cells, enumerated. -/
noncomputable def seedCells : List (Geometry.Position d) := S.seed_finite.toFinset.toList

theorem mem_seedCells {p : Geometry.Position d} : p ∈ seedCells S ↔ p ∈ S.seed.support := by
  rw [seedCells, Finset.mem_toList, Set.Finite.mem_toFinset]

/-- The seed entry at an occupied cell. -/
noncomputable def seedEntry (p : Geometry.Position d) : PositionCode × ℕ :=
  (encodePosition p, match S.seed p with | some t => tileId S t | none => 0)

/-- **The canonical code of a finite tile system.** -/
noncomputable def ofSystem : CanonicalTargetCode d where
  glueStrengths := (usedList S).map S.glue.strength ++ [0]
  tiles := S.tileSet.toList.map (encodeTile S)
  seed := (seedCells S).map (seedEntry S)
  temperature := S.temperature

theorem ofSystem_glueStrengths_length :
    (ofSystem S).glueStrengths.length = (usedList S).length + 1 := by
  simp [ofSystem]

/-- The total label map into the code alphabet. -/
noncomputable def labelMap (l : LabelA) : (ofSystem S).Label :=
  ⟨glueId S l, by rw [ofSystem_glueStrengths_length]; exact Nat.lt_succ_of_le (glueId_le S l)⟩

theorem labelMap_injOn : Set.InjOn (labelMap S) (usedSet S) := by
  intro a ha b hb h
  exact glueId_injOn S ha hb (congrArg Fin.val h)

theorem strength_labelMap {l : LabelA} (h : S.UsedLabel l) :
    (ofSystem S).gluePhysics.strength (labelMap S l) = S.glue.strength l := by
  change (ofSystem S).glueStrengths[glueId S l]'_ = _
  simp only [ofSystem]
  rw [List.getElem_append_left (by rw [List.length_map]; exact glueId_lt S h), List.getElem_map,
    usedList_glueId S h]

theorem decodeTile_encodeTile {t : TileType d (GluePort LabelA)} (ht : S.FacesUsed t) :
    (ofSystem S).decodeTile (encodeTile S t) = relabelTile (labelMap S) t := by
  funext e
  simp only [decodeTile, facePort, encodeTile, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    directionIndex_lt e, dif_pos, Option.getD_some, relabelTile_apply]
  rw [faceEntry_directionIndex]
  cases hte : t e with
  | none => rfl
  | some l =>
      have hl : glueId S l < (ofSystem S).glueStrengths.length := by
        rw [ofSystem_glueStrengths_length]
        exact Nat.lt_succ_of_lt (glueId_lt S (ht e l hte))
      simp only [Option.map_some, hl, dif_pos]
      rfl

theorem ofSystem_tileFinset :
    (ofSystem S).tileFinset = S.tileSet.image (relabelTile (labelMap S)) := by
  ext u
  rw [tileFinset, List.mem_toFinset, Finset.mem_image]
  simp only [ofSystem, List.map_map]
  constructor
  · intro hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ⟨t, Finset.mem_toList.mp ht,
      (decodeTile_encodeTile S (S.facesUsed_of_mem_tileSet (Finset.mem_toList.mp ht))).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht,
      decodeTile_encodeTile S (S.facesUsed_of_mem_tileSet ht)⟩

theorem tileId_lt {t : TileType d (GluePort LabelA)} (ht : t ∈ S.tileSet) :
    tileId S t < (ofSystem S).tiles.length := by
  simp only [ofSystem, List.length_map]
  exact List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr ht)

theorem tileOfId_tileId {t : TileType d (GluePort LabelA)} (ht : t ∈ S.tileSet) :
    (ofSystem S).tileOfId (tileId S t) = relabelTile (labelMap S) t := by
  have hlt : tileId S t < S.tileSet.toList.length :=
    List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr ht)
  rw [tileOfId, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (tileId_lt S ht), Option.getD_some]
  simp only [ofSystem, List.getElem_map]
  rw [show S.tileSet.toList[tileId S t]'hlt = t from List.getElem_idxOf hlt]
  exact decodeTile_encodeTile S (S.facesUsed_of_mem_tileSet ht)

theorem ofSystem_decodeSeed :
    (ofSystem S).decodeSeed = relabelAssembly (labelMap S) S.seed := by
  funext p
  have hfind : ((ofSystem S).seed.find? fun entry => decide (entry.1.decode d = p)) =
      ((seedCells S).find? fun q => decide (q = p)).map (seedEntry S) := by
    simp only [ofSystem, List.find?_map, Function.comp, seedEntry, decode_encodePosition]
  by_cases hp : p ∈ S.seed.support
  · rw [decodeSeed, hfind, find?_eq_mem ((mem_seedCells S).mpr hp)]
    rcases hcell : S.seed p with _ | t
    · exact absurd hcell hp
    · simp only [seedEntry, hcell, Option.map_some, relabelAssembly]
      rw [tileOfId_tileId S (S.seed_usesOnly p t hcell)]
  · have hcell : S.seed p = none := by
      by_contra hne
      exact hp hne
    rw [decodeSeed, hfind, find?_eq_none_of_not_mem (fun h => hp ((mem_seedCells S).mp h))]
    simp [relabelAssembly, hcell]

theorem ofSystem_seed_positions :
    (ofSystem S).seed.map (fun entry => entry.1.decode d) = seedCells S := by
  simp only [ofSystem, List.map_map]
  refine (List.map_congr_left fun p _ => ?_).trans (List.map_id _)
  simp [seedEntry, decode_encodePosition]

/-- **The serialized code is valid.** -/
theorem ofSystem_valid : (ofSystem S).Valid where
  faces_length := by
    intro tile htile
    simp only [ofSystem, List.mem_map] at htile
    obtain ⟨t, -, rfl⟩ := htile
    simp [encodeTile]
  glue_lt := by
    intro tile htile g hg
    simp only [ofSystem, List.mem_map] at htile
    obtain ⟨t, ht, rfl⟩ := htile
    simp only [encodeTile, List.mem_ofFn] at hg
    obtain ⟨k, hk⟩ := hg
    unfold faceEntry at hk
    split at hk
    · next h =>
        cases hte : t (Classical.choose h) with
        | none => rw [hte] at hk; exact absurd hk (by simp)
        | some l =>
            rw [hte] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            rw [← hk, ofSystem_glueStrengths_length]
            exact Nat.lt_succ_of_lt
              (glueId_lt S (S.facesUsed_of_mem_tileSet (Finset.mem_toList.mp ht) _ l hte))
    · exact absurd hk (by simp)
  coords_length := by
    intro entry hentry
    simp only [ofSystem, List.mem_map] at hentry
    obtain ⟨p, -, rfl⟩ := hentry
    simp [seedEntry, encodePosition]
  tileId_lt := by
    intro entry hentry
    simp only [ofSystem, List.mem_map] at hentry
    obtain ⟨p, hp, rfl⟩ := hentry
    have hmem := (mem_seedCells S).mp hp
    rcases hcell : S.seed p with _ | t
    · exact absurd hcell hmem
    · simp only [seedEntry, hcell]
      exact tileId_lt S (S.seed_usesOnly p t hcell)
  tiles_nodup := by
    have hrw : (ofSystem S).tiles.map (ofSystem S).decodeTile =
        S.tileSet.toList.map (relabelTile (labelMap S)) := by
      simp only [ofSystem, List.map_map]
      exact List.map_congr_left fun t ht =>
        decodeTile_encodeTile S (S.facesUsed_of_mem_tileSet (Finset.mem_toList.mp ht))
    rw [hrw]
    refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
    intro t ht u hu h
    exact relabelTile_injOn_ambient S (labelMap_injOn S)
      (S.facesUsed_of_mem_tileSet (Finset.mem_toList.mp ht))
      (S.facesUsed_of_mem_tileSet (Finset.mem_toList.mp hu)) h
  seed_positions_nodup := by
    rw [ofSystem_seed_positions]
    exact Finset.nodup_toList _
  temperature_pos := S.temperature_pos
  seed_isAssembly := by
    rw [ofSystem_decodeSeed]
    exact isAssembly_relabelAssembly_ambient _ S.seed_isAssembly
  seed_stable := by
    rw [ofSystem_decodeSeed]
    exact stable_relabelAssembly_ambient S (ofSystem S).gluePhysics (labelMap_injOn S)
      (fun _ hl => strength_labelMap S hl) S.seed_usesOnly S.seed_stable

/-- **The decoded canonical system relabels onto the original system.** -/
noncomputable def relabelingOfSystem :
    SystemRelabeling ((ofSystem S).system (ofSystem_valid S)) S :=
  (ofInjOn S ((ofSystem S).system (ofSystem_valid S)) (labelMap_injOn S)
    (fun _ hl => strength_labelMap S hl) (ofSystem_tileFinset S) (ofSystem_decodeSeed S)
    rfl).symm

theorem ofSystem_temperature : (ofSystem S).temperature = S.temperature := rfl

theorem ofSystem_seed_length : (ofSystem S).seed.length = (seedCells S).length := by
  simp [ofSystem]

/-- A singleton-support seed serializes to exactly one entry. -/
theorem ofSystem_seed_length_singleton {p : Geometry.Position d}
    (h : S.seed.support = {p}) : (ofSystem S).seed.length = 1 := by
  rw [ofSystem_seed_length, seedCells, Finset.length_toList]
  have : S.seed_finite.toFinset = {p} := by
    ext q
    rw [Set.Finite.mem_toFinset, h, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [this, Finset.card_singleton]

end CanonicalTargetCode

/-! ## 4. Coverage of the singleton-seed temperature-one class -/

/-- **Every finite tile system is covered**: the class of all packed targets
is covered up to relabeling by valid canonical codes of the same temperature
and seed size. -/
theorem coversUpTo_all {d : ℕ} :
    CoversUpTo (fun _ : CanonicalTargetCode d => True) (fun _ : PackedSystem.{u} d => True) := by
  intro target _
  exact ⟨CanonicalTargetCode.ofSystem target.system, CanonicalTargetCode.ofSystem_valid _,
    trivial, ⟨CanonicalTargetCode.relabelingOfSystem target.system⟩⟩

/-- **Coverage of the endgame class.**  Every singleton-seed temperature-one
target is a relabeling of the decoded system of a valid canonical code with
temperature `1` and exactly one seed entry. -/
theorem coversUpTo_singletonSeed {d : ℕ} :
    CoversUpTo (fun code : CanonicalTargetCode d => code.temperature = 1 ∧ code.seed.length = 1)
      (SingletonSeedTemperatureOneATAM.{u} (d := d)) := by
  rintro target ⟨htemp, p, hsupp⟩
  exact ⟨CanonicalTargetCode.ofSystem target.system, CanonicalTargetCode.ofSystem_valid _,
    ⟨htemp, CanonicalTargetCode.ofSystem_seed_length_singleton _ hsupp⟩,
    ⟨CanonicalTargetCode.relabelingOfSystem target.system⟩⟩

#print axioms relabelAssembly_support_ambient
#print axioms isAssembly_relabelAssembly_ambient
#print axioms faceStrength_relabelAssembly_ambient
#print axioms stable_relabelAssembly_ambient
#print axioms relabelTile_injOn_ambient
#print axioms find?_eq_mem
#print axioms find?_eq_none_of_not_mem
#print axioms CanonicalTargetCode.ofSystem
#print axioms CanonicalTargetCode.ofSystem_valid
#print axioms CanonicalTargetCode.relabelingOfSystem
#print axioms CanonicalTargetCode.ofSystem_seed_length_singleton
#print axioms coversUpTo_all
#print axioms coversUpTo_singletonSeed

end Simulation
end Tile
