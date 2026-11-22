/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4CensusShear
public import Tile.Construction.Passes.Fup.G4CensusRoute
public import Tile.Construction.Passes.Fup.TypedFamily
import Tile.Construction.Passes.Fup.IdentityTiles
import all Tile.Construction.Passes.Fup.G4CensusShear
import all Tile.Construction.Passes.Fup.G4CensusRoute
import all Tile.Construction.Passes.Fup.TypedFamily
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4 census of the pass-`0` templates, on typed labels `FLab`

The station census (`Tile.Construction.Passes.Fup.G4CensusShear.census_all`, every label of
`stationL p b b`) and the route census (`Tile.Construction.Passes.Fup.G4CensusRoute.route_census`)
are lifted along the taggings `stL p b` and `rtL p` to the pass-`0` templates of
`Tile.Construction.Passes.Fup.TypedFamily`:

  `OccF x (templatesP p) ↔ x ∈ flabsP p`,

where `flabsP p` is written from the two censuses: station `0`'s labels tagged with bit `0`, station
`1`'s bit-dependent labels tagged with bit `1` (`templatesP` keeps only station `1`'s tiles with a
bit-dependent label, `tileBitDep`), and the route's labels.  Station `1`'s other labels are already
station `0`'s (`nonDep_sub`, from the label grammar and the identity state).

No template is evaluated: the proof unfolds `templatesP`, `stationTiles`, `routeTiles` (maps and a
filter) symbolically.  The only evaluations are the station and route censuses (their own pieces).
Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4LabCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Parity LL MoveL stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)
open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles faces
    bitDep
  tileBitDep)
open Tile.Construction.Passes.Fup.G4CensusReturn (Occ)
open Tile.Construction.Passes.Fup.G4CensusShear (stationAllLabs census_all)
open Tile.Construction.Passes.Fup.G4CensusRoute (OccR routeLabs routeMoves route_census)

/-! ## Occurrence in templates and tiles -/

/-- `x` is on some face of some template. -/
def OccF (x : FLab) (rs : List (List (Option FLab))) : Prop := ∃ r ∈ rs, some x ∈ r

theorem faces_mem {α : Type} (t : PhysicalTile 3 α) (e : Direction 3) : t e ∈ faces t :=
  Stock.dir_cases (fun e => t e ∈ faces t) (by simp [faces]) (by simp [faces]) (by simp [faces])
    (by simp [faces]) (by simp [faces]) (by simp [faces]) e

theorem mem_faces {α : Type} (t : PhysicalTile 3 α) (x : α) : some x ∈ faces t ↔ ∃ e, t e =
    some x := by
  constructor
  · intro h
    simp only [faces, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h
    all_goals first | exact ⟨_, h.symm⟩ | exact ⟨_, h⟩
  · rintro ⟨e, he⟩
    rw [← he]
    exact faces_mem t e

theorem occF_map_faces (x : FLab) (ts : List (PhysicalTile 3 FLab)) :
    OccF x (ts.map faces) ↔ ∃ t ∈ ts, ∃ e, t e = some x := by
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨t, ht, (mem_faces t x).mp hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨faces t, List.mem_map.mpr ⟨t, ht, rfl⟩, (mem_faces t x).mpr hx⟩

theorem occF_append (x : FLab) (A B : List (List (Option FLab))) :
    OccF x (A ++ B) ↔ OccF x A ∨ OccF x B := by
  constructor
  · rintro ⟨r, hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl ⟨r, hr, hx⟩
    · exact Or.inr ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | ⟨r, hr, hx⟩)
    · exact ⟨r, List.mem_append.mpr (Or.inl hr), hx⟩
    · exact ⟨r, List.mem_append.mpr (Or.inr hr), hx⟩

theorem relabel_some {α β : Type} (f : α → β) (t : PhysicalTile 3 α) (e : Direction 3) (x : β) :
    Tile.Construction.Passes.Lift.Lift1J.relabel f t e = some x ↔ ∃ l, t e = some l ∧ f l = x := by
  show Option.map f (t e) = some x ↔ _
  cases h : t e with
  | none => simp
  | some l => simp

/-- A label of a station tile is a tagged label of the station. -/
theorem occ_stationTiles (p : Parity) (b : Bool) (x : FLab) :
    (∃ t ∈ stationTiles p b, ∃ e, t e = some x) ↔ ∃ l, Occ l (stationL p b b) ∧ stL p b l = x := by
  unfold stationTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A label of a route tile is a tagged label of the route. -/
theorem occ_routeTiles (p : Parity) (x : FLab) :
    (∃ t ∈ routeTiles p, ∃ e, t e = some x) ↔ ∃ l, OccR l routeMoves ∧ rtL p l = x := by
  unfold routeTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A tile carrying a bit-dependent label is kept by the filter of `templatesP`. -/
theorem tileBitDep_of (t : PhysicalTile 3 FLab) (e : Direction 3) (x : FLab) (he : t e = some x)
    (hx : bitDep x = true) : tileBitDep t = true := by
  unfold tileBitDep
  rw [List.any_eq_true]
  refine ⟨t e, faces_mem t e, ?_⟩
  rw [he]
  exact hx

/-! ## Station `1`'s labels that do not depend on the bit are station `0`'s

A station label of shape `b` is tagged `tag' p idS b (step idS b)`, and the copy driver's
identity state is fixed by `step` on both bits
(`Tile.Construction.Passes.Fup.IdentityTiles.step_idS`).  So a label whose tag carries no bit (a
reader, LO, guide or fork label) is tagged alike in both shapes (`stL_nonDep`), and the label
grammar `Tile.Construction.Passes.Fup.G4CensusStation.stationLabs` lists the same such labels for
both shapes (`mem_false_of_nonDep`): the reader, LO, guide and fork parts do not depend on the
shape, and every other part is bit-dependent. -/

theorem stL_eq_tag (p : Parity) (b : Bool) (l : LL) :
    stL p b l = .inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
        Tile.Construction.Passes.Fup.TemplateTables.idS b
        Tile.Construction.Passes.Fup.TemplateTables.idS l) := by
  change Sum.inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
      Tile.Construction.Passes.Fup.TemplateTables.idS b
    (Tile.Construction.Passes.Lift.Lft1Control.step Tile.Construction.Passes.Fup.TemplateTables.idS
        b) l) = _
  rw [Tile.Construction.Passes.Fup.IdentityTiles.step_idS]

/-- A label whose shape-`1` tag is not bit-dependent has the same tag in shape `0`. -/
theorem stL_nonDep (p : Parity) (l : LL) (hb : bitDep (stL p true l) = false) :
    stL p false l = stL p true l := by
  rw [stL_eq_tag, stL_eq_tag]
  rw [stL_eq_tag] at hb
  cases l <;> first
    | rfl
    | exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

/-- A label of station `1` whose tag is not bit-dependent is a label of station `0`. -/
theorem mem_false_of_nonDep (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) : l ∈ stationAllLabs p false := by
  rw [stL_eq_tag] at hb
  cases l
  case lo nxt n =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case ln e =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case bi =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case cp =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case branch c =>
    cases c <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case guide g =>
    cases g <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs]
  case reset =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.forkLabs]
  all_goals exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

theorem nonDep_sub (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) :
    ∃ l' ∈ stationAllLabs p false, stL p false l' = stL p true l :=
  ⟨l, mem_false_of_nonDep p l hl hb, stL_nonDep p l hb⟩

/-! ## The census of the templates -/

/-- **The labels of the pass-`0` templates of parity `p`**, from the station and route censuses. -/
def flabsP (p : Parity) : List FLab :=
  (stationAllLabs p false).map (stL p false) ++
    ((stationAllLabs p true).map (stL p true)).filter bitDep ++
    routeLabs.map (rtL p)

theorem mem_flabsP_A (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p false) :
    stL p false l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

theorem mem_flabsP_B (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = true) : stL p true l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, hb⟩))

theorem mem_flabsP_C (p : Parity) (l : LR) (hl : l ∈ routeLabs) : rtL p l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- **The census of the pass-`0` templates of parity `p`.** -/
theorem templates_census (p : Parity) (x : FLab) : OccF x (templatesP p) ↔ x ∈ flabsP p := by
  unfold templatesP
  rw [occF_map_faces]
  constructor
  · rintro ⟨t, ht, e, he⟩
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p false x).mp ⟨t, ht, e, he⟩
        exact mem_flabsP_A p l ((census_all p false l).mp hl)
      · obtain ⟨ht, -⟩ := List.mem_filter.mp ht
        obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p true x).mp ⟨t, ht, e, he⟩
        have hl' := (census_all p true l).mp hl
        cases hb : bitDep (stL p true l)
        · obtain ⟨l', hl'', heq⟩ := nonDep_sub p l hl' hb
          rw [← heq]
          exact mem_flabsP_A p l' hl''
        · exact mem_flabsP_B p l hl' hb
    · obtain ⟨l, hl, rfl⟩ := (occ_routeTiles p x).mp ⟨t, ht, e, he⟩
      exact mem_flabsP_C p l ((route_census l).mp hl)
  · intro hx
    unfold flabsP at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p false _).mpr ⟨l, (census_all p false l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), e, he⟩
      · obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p true _).mpr ⟨l, (census_all p true l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _
          (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, tileBitDep_of t e _ he hb⟩)), e, he⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, e, he⟩ := (occ_routeTiles p _).mpr ⟨l, (route_census l).mpr hl, rfl⟩
      exact ⟨t, List.mem_append_right _ ht, e, he⟩

/-- **The census of all pass-`0` templates.** -/
theorem templates0_census (x : FLab) : OccF x templates0 ↔ x ∈ flabsP .even ++ flabsP .odd := by
  unfold templates0
  rw [occF_append, templates_census, templates_census, List.mem_append]

/-! ## Diagnostics: the number of distinct pass-`0` labels (878 on the data) -/


end Tile.Construction.Passes.Fup.G4LabCensus
