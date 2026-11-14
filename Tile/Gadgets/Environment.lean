/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Footprint

/-!
# Immutable environment modes, as explicit finite data

A gadget runs inside an environment that is fixed for the whole run: cells the
primitive may read but never write. the source analysis requires those facts to be modeled
"explicitly and finitely", and this module takes that literally.

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).

## Why the representation is a `Finset`, not a function

An earlier draft stored the mode as an arbitrary
`Geometry.Position d → Option (TileType d …)`, with the fact set a `Set` and
agreement quantified over the whole infinite grid. That is not finite modeled
data — it is an oracle — and it also blocks any executable admissibility check.

Here a mode is a `Finset` of position/tile pairs with uniqueness proved as a
field, and the pointwise lookup `immutable` is *derived* from it. Agreement
then ranges over that `Finset`, so it is finite and decidable, while all the
downstream statements keep the familiar pointwise shape via
`immutable_eq_some_iff`.
-/

namespace Tile
namespace Gadgets

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- An immutable environment mode: an explicit finite table of facts, with
uniqueness of the tile at each listed position proved rather than assumed. -/
structure EnvironmentMode (d : ℕ) (Label : Type*) [DecidableEq Label] where
  /-- The finite table of immutable facts. -/
  factList : Finset (Geometry.Position d × TileType d (GluePort Label))
  /-- At most one tile is fixed at any one position. -/
  factUnique : ∀ pt ∈ factList, ∀ pt' ∈ factList, pt.1 = pt'.1 → pt.2 = pt'.2

namespace EnvironmentMode

variable (E : EnvironmentMode d Label)

/-- The cells carrying an immutable fact, as finite data. -/
def facts : Finset (Geometry.Position d) := E.factList.image Prod.fst

/-- Pointwise lookup, derived from the finite table.

`noncomputable` only because `Finset.toList` is; nothing executable depends on
it. Every finite check below ranges over `factList` directly. -/
noncomputable def immutable (E : EnvironmentMode d Label) (p : Geometry.Position d) :
    Option (TileType d (GluePort Label)) :=
  ((E.factList.filter fun pt => pt.1 = p).toList).head?.map Prod.snd

/-- The lookup agrees with the table. This is the bridge that lets every
downstream statement keep its pointwise form while the data stays finite. -/
theorem immutable_eq_some_iff (E : EnvironmentMode d Label)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)} :
    E.immutable p = some tile ↔ (p, tile) ∈ E.factList := by
  classical
  unfold immutable
  constructor
  · intro heq
    obtain ⟨pt, hhead, hsnd⟩ : ∃ pt, ((E.factList.filter fun q => q.1 = p).toList).head? = some pt
        ∧ pt.2 = tile := by
      cases hh : ((E.factList.filter fun q => q.1 = p).toList).head? with
      | none => rw [hh] at heq; exact absurd heq (by simp)
      | some pt => exact ⟨pt, rfl, by rw [hh] at heq; simpa using heq⟩
    have hmem : pt ∈ E.factList.filter fun q => q.1 = p := by
      have hmemList : pt ∈ (E.factList.filter fun q => q.1 = p).toList :=
        List.mem_of_mem_head? hhead
      simpa using hmemList
    obtain ⟨hmemF, hfst⟩ := Finset.mem_filter.mp hmem
    have : pt = (p, tile) := by
      refine Prod.ext ?_ ?_ <;> simp [hfst, hsnd]
    rwa [this] at hmemF
  · intro hmem
    have hmemF : (p, tile) ∈ E.factList.filter fun q => q.1 = p :=
      Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hne : (E.factList.filter fun q => q.1 = p).toList ≠ [] := by
      intro hnil
      have : (p, tile) ∈ (E.factList.filter fun q => q.1 = p).toList := by simpa using hmemF
      rw [hnil] at this
      exact absurd this (by simp)
    obtain ⟨pt, hhead⟩ : ∃ pt, ((E.factList.filter fun q => q.1 = p).toList).head? = some pt := by
      cases hh : ((E.factList.filter fun q => q.1 = p).toList).head? with
      | none => exact absurd (List.head?_eq_none_iff.mp hh) hne
      | some pt => exact ⟨pt, rfl⟩
    have hmemPt : pt ∈ E.factList.filter fun q => q.1 = p := by
      simpa using List.mem_of_mem_head? hhead
    obtain ⟨hptF, hptFst⟩ := Finset.mem_filter.mp hmemPt
    have hsame : pt.2 = tile := E.factUnique pt hptF (p, tile) hmem (by simpa using hptFst)
    rw [hhead]
    simpa using hsame

theorem mem_facts_iff {p : Geometry.Position d} :
    p ∈ E.facts ↔ ∃ tile, (p, tile) ∈ E.factList := by
  classical
  unfold facts
  constructor
  · intro hmem
    obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨pt.2, hpt⟩
  · rintro ⟨tile, hmem⟩
    exact Finset.mem_image.mpr ⟨(p, tile), hmem, rfl⟩

/-- The mode that fixes nothing. -/
def free : EnvironmentMode d Label :=
  ⟨∅, by intro pt hpt; exact absurd hpt (by simp)⟩

@[simp]
theorem free_factList : (free : EnvironmentMode d Label).factList = ∅ := rfl

/-- A raw configuration exhibits every immutable fact of the mode. Finite:
the quantifier ranges over the declared table. -/
def Agrees (c : RawAssembly d (GluePort Label)) : Prop :=
  ∀ pt ∈ E.factList, c pt.1 = some pt.2

/-- Pointwise form of agreement, for downstream convenience. -/
theorem Agrees.at_fact {E : EnvironmentMode d Label}
    {c : RawAssembly d (GluePort Label)} (hagree : E.Agrees c)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfact : E.immutable p = some tile) : c p = some tile :=
  hagree (p, tile) ((E.immutable_eq_some_iff).mp hfact)



theorem free_agrees (c : RawAssembly d (GluePort Label)) :
    (free : EnvironmentMode d Label).Agrees c := by
  intro pt hpt
  exact absurd hpt (by simp)

/-- Agreement survives any extension of the configuration. -/
theorem Agrees.mono {E : EnvironmentMode d Label}
    {small large : RawAssembly d (GluePort Label)} (hagree : E.Agrees small)
    (hsub : Configuration.IsSubconfiguration small large) :
    E.Agrees large := fun pt hpt => hsub pt.1 pt.2 (hagree pt hpt)

/-- Immutable facts occupy their cells. -/
theorem mem_support_of_immutable {E : EnvironmentMode d Label}
    {c : RawAssembly d (GluePort Label)} (hagree : E.Agrees c)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfact : E.immutable p = some tile) : p ∈ c.support := by
  have hvalue : c p = some tile := hagree.at_fact hfact
  simp [Configuration.support, hvalue]

/-- **Immutability is a theorem, not an assumption.** No semantic attachment
can target a cell carrying an immutable fact: the fact is already present and
`CanAttach` demands vacancy. -/
theorem not_canAttach_of_immutable (E : EnvironmentMode d Label)
    (S : System d Label) {before : S.State} {p : Geometry.Position d}
    {tile fact : TileType d (GluePort Label)} (hagree : E.Agrees before.1)
    (hfact : E.immutable p = some fact) : ¬ S.CanAttach before p tile := by
  rintro ⟨-, hvacant, -⟩
  have hvalue : (before.1 : RawAssembly d (GluePort Label)) p = some fact :=
    hagree.at_fact hfact
  unfold Configuration.Vacant at hvacant
  rw [hvalue] at hvacant
  exact absurd hvacant (by simp)

/-- Agreement is preserved by an attachment: attaching adds a cell and changes
no existing one. -/
theorem Agrees.attachState {E : EnvironmentMode d Label} {S : System d Label}
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (hagree : E.Agrees before.1)
    (hattach : S.CanAttach before p tile) :
    E.Agrees (S.attachState before p tile hattach).1 := by
  intro pt hpt
  rw [S.attachState_val]
  have hne : pt.1 ≠ p := by
    rintro rfl
    obtain ⟨-, hvacant, -⟩ := hattach
    have hv := hagree pt hpt
    unfold Configuration.Vacant at hvacant
    rw [hv] at hvacant
    exact absurd hvacant (by simp)
  simpa [Configuration.place, hne] using hagree pt hpt

end EnvironmentMode

/-! ## The mode-admissibility invariant -/

/-- A modeled state is admissible when it is confined to the owned region and
exhibits every immutable fact of the mode.

The historical name is retained for API stability, but this predicate is an
invariant and is deliberately preserved by `attach`.  It does **not** select
the starts of a universal certificate; `DeclaredInitial` in
`ExactPatchRefinementCertificate` supplies that separate modeling boundary. -/
structure AdmissibleInitial (S : System d Label) (F : Footprint d)
    (E : EnvironmentMode d Label) (init : S.State) : Prop where
  /-- Every occupied cell of `init` lies in the owned region. -/
  confined : ∀ q ∈ init.1.support, q ∈ F.owned
  /-- Every immutable environment fact is present with its declared tile. -/
  agrees : E.Agrees init.1

namespace AdmissibleInitial

variable {S : System d Label} {F : Footprint d} {E : EnvironmentMode d Label}

/-- Immutable facts of a realized mode live inside the owned region. Derived
from confinement and agreement, so it is not an extra field. -/
theorem immutable_mem_owned {init : S.State}
    (h : AdmissibleInitial S F E init) {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (hfact : E.immutable p = some tile) :
    p ∈ F.owned :=
  h.confined p (EnvironmentMode.mem_support_of_immutable h.agrees hfact)

/-- Preserved by an attachment inside the owned region. Downstream inductions
over `PlacementRun` use this as the step. -/
theorem attach {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (h : AdmissibleInitial S F E before)
    (hattach : S.CanAttach before p tile) (hp : p ∈ F.owned) :
    AdmissibleInitial S F E (S.attachState before p tile hattach) where
  confined := F.confined_attachState S hattach h.confined hp
  agrees := h.agrees.attachState hattach

/-- Any attachable cell of an admissible state is scanned. -/
theorem mem_scanned_of_canAttach {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (h : AdmissibleInitial S F E before)
    (hattach : S.CanAttach before p tile) : p ∈ F.scanned :=
  F.mem_scanned_of_canAttach S h.confined hattach

end AdmissibleInitial

/-! ## Realizability -/

/-- A mode is realizable for a footprint when some admissible state exhibits
it. Discharged by exhibiting a state, never postulated. -/
structure Realizable (S : System d Label) (F : Footprint d)
    (E : EnvironmentMode d Label) : Prop where
  /-- The witnessing admissible state. -/
  exists_admissible : ∃ init : S.State, AdmissibleInitial S F E init

namespace Realizable

variable {S : System d Label} {F : Footprint d} {E : EnvironmentMode d Label}

theorem of_admissibleInitial {init : S.State}
    (h : AdmissibleInitial S F E init) : Realizable S F E := ⟨⟨init, h⟩⟩

end Realizable

/-- The empty mode is realizable whenever the seed state is confined. -/
theorem realizable_free_of_seed_confined (S : System d Label) (F : Footprint d)
    (init : S.State) (hconfined : ∀ q ∈ init.1.support, q ∈ F.owned) :
    Realizable S F (EnvironmentMode.free : EnvironmentMode d Label) :=
  Realizable.of_admissibleInitial
    ⟨hconfined, EnvironmentMode.free_agrees init.1⟩

/-- A mode with a fact outside the owned region is **not** realizable. This is
what makes `Realizable` an interface with content rather than a formality. -/
theorem not_realizable_of_fact_outside_owned (S : System d Label)
    (F : Footprint d) (E : EnvironmentMode d Label)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfact : E.immutable p = some tile) (hout : p ∉ F.owned) :
    ¬ Realizable S F E := by
  rintro ⟨⟨init, hadm⟩⟩
  exact hout (hadm.immutable_mem_owned hfact)

end Gadgets
end Tile
