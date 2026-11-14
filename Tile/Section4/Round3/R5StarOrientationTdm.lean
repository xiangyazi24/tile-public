/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteRegistration
import Tile.Section4.Round3.R5StarTdnRouteReceiving
import Tile.Section4.Round3.R5StarOrientationResidueGate

/-!
# Orientation cone: the entire installed TDM component

Source pin: b9ee7e6bb1e2ff7643827f4322d5941d0f6856c1.

The station-entry grammar includes the sheared stations and their bridges,
all guide roles, and the decision fork. The route-entry grammar includes
every actual keyed return role. Every pass, mode, parity and frame is retained.

The proof uses the original station receiver's structural ownership
reduction and the functional TDM receiving directions. Route handoffs use
the whole-star route, first-station and first-DELAY receivers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationTdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)
open R5StarOrientationProjection (positive_faces)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The TDM sources. The two raw `_ ∈ starInventory.stock` fields make every theorem
whose type mentions a partially applied constructor `Src.station … hen` or
`Src.route … hen` expensive for Lean 4.33's `LibrarySuggestions.SymbolFrequency`
module export: it folds the type of every indexed theorem, computes `getFunInfo` of
such partial applications and so `whnf`s the remaining field type, which overflows
the default `maxRecDepth` while the `.olean` is written (the same finding as
`EnOk`/`StarOk` in `R5StarOrientationTrv`). The constructor-equation lemmas
(`injEq`, `inj`, `sizeOf_spec`) are unused and are therefore not generated; the
constructor types are unchanged. -/
inductive Src where
  | station (f : Fin 4) (j : TdmStructuralCore.Pass) (mu p b : Bool)
      (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
      (hmem : FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en) ∈
        starInventory.stock)
  | route (f : Fin 4) (j : TdmStructuralCore.Pass) (mu p : Bool)
      (en : R5TdnRouteJ.EntR) (hen : en ∈ R5StarTdmRouteRegistration.actualE)
      (hmem : FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en) ∈
        starInventory.stock)

def tileRaw : Src → PhysicalTile 3 String
  | .station f j mu p b en _ _ =>
      FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en)
  | .route f j mu p en _ _ =>
      FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en)

def input : Src → Direction 3
  | .station f _ _ _ _ en _ _ => R5StarTrvStationOrient.rot f en.ind
  | .route f _ _ _ en _ _ => R5StarTrvStationOrient.rot f en.ind

theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    FrozenFrames.tile f T (R5StarTrvStationOrient.rot f d) =
      (T d).map (FrozenFrames.label f) := by
  change FrozenFrames.tile f T (FrameAction.dirPerm (QT.rhoPow f.val) d) = _
  rw [FrozenFrames.tile_apply, Equiv.symm_apply_apply]

theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (FrozenFrames.tile f T (R5StarTrvStationOrient.rot f d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem rot_opp (f : Fin 4) : ∀ d : Direction 3,
    (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f d.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem rot_zm (f : Fin 4) : R5StarTrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j mu p b en hen _ => by
      change (FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en)
        (R5StarTrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact R5StarTdmLabelDir.in_some j mu p b en hen
  | .route f j mu p en hen _ => by
      change (FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en)
        (R5StarTrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact R5StarTdmRouteRef.in_some j mu p en
        (R5StarTdmRouteRegistration.actual_all en hen)

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ _ _ _ _ _ _ hmem => hmem
  | .route _ _ _ _ _ _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

private theorem framed_not_port (f : Fin 4) (L : String) (d : Direction 3)
    (recv : R5StarTdmComponentOrient.RecvTdm L d) :
    ¬ R5SeedRootedNative.portP (FrozenFrames.label f L) := by
  rintro ⟨k, hk⟩
  have htilde : '~' ∈ (FrozenFrames.label f L).toList := by
    unfold FrozenFrames.label
    rw [String.toList_append]
    exact List.mem_append_left _ (R5StarTdmCrossOrient.tdm_has_tilde recv)
  have hno : '~' ∉ (FrozenFrames.label k DRPString.portLabel).toList := by
    fin_cases k <;> decide
  rw [R5StarOrientationResidueGate.port_eq k] at hk
  rw [hk] at htilde
  exact hno htilde

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .station f j mu p b en hen _ => by
      rintro ⟨hz, L, hL, hport⟩
      rw [← hz] at hL
      change FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en)
        (R5StarTrvStationOrient.rot f en.ind) = some L at hL
      rw [frozen_face] at hL
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact framed_not_port f l en.ind
        (Or.inl ((R5StarTdmLabelDir.station_oriented j mu p b en hen).1 l hl)) hport
  | .route f j mu p en hen _ => by
      rintro ⟨hz, L, hL, hport⟩
      rw [← hz] at hL
      change FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en)
        (R5StarTrvStationOrient.rot f en.ind) = some L at hL
      rw [frozen_face] at hL
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact framed_not_port f l en.ind
        (Or.inr ((R5StarTdmRouteRef.route_oriented j mu p en
          (R5StarTdmRouteRegistration.actual_all en hen)).1 l hl)) hport

theorem component_mem_star (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    FrozenFrames.tile f t ∈ starInventory.stock := by
  simpa only [R5StarOutgoingSource.plainTile_eq] using
    R5StarDeliveryPrefixStock.tdm_mem_star f t ht

/-- Every original component tile, in every frame, has a source and its actual orientation. -/
theorem component_source (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    ∃ (s : Src) (i : Direction 3),
      tileRaw s = FrozenFrames.tile f t ∧
      input s = R5StarTrvStationOrient.rot f i ∧
      R5StarFOrientCore.OrientedBy R5StarTdmComponentOrient.RecvTdm t i := by
  have hs := component_mem_star f t ht
  rw [TdmStructuralPassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hstation | hguide) | hfork) | hroute
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inl hstation)
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inl hguide))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inr hfork))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, en, hen, rfl⟩ :=
      R5StarTdmRouteRegistration.route_actual t hroute
    exact ⟨.route f j mu p en hen hs, en.ind, rfl, rfl,
      R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdmRouteRef.route_oriented j mu p en
          (R5StarTdmRouteRegistration.actual_all en hen))⟩

theorem component_coverage (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    ∃ s : Src, tileRaw s = FrozenFrames.tile f t := by
  obtain ⟨s, i, ht', _, _⟩ := component_source f t ht
  exact ⟨s, ht'⟩

/-- The exact first DELAY tile, with its actual receiving face. -/
def DelayChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity),
    u = DelayDepositFBoundary.dlyRenderedTile f
      (DelayStructuralPassDriver.luTile mu p DelayStructuralControl.initial) ∧
    e.opposite = zm

/-- The exact first TDN tile. The pinned TDM component does not use this alternative. -/
def TdnChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (p : Bool),
    u = FrozenFrames.tile f (R5StarTdnRouteReceiving.firstLO3 0 p) ∧
    e.opposite = zm


theorem delayChild_mem (u : PhysicalTile 3 String) (e : Direction 3)
    (h : DelayChild u e) : u ∈ starInventory.stock := by
  rcases h with ⟨f, mu, p, rfl, _⟩
  have member :
      DelayDepositFBoundary.dlyRenderedTile f
        (DelayStructuralPassDriver.luTile mu p DelayStructuralControl.initial) ∈
      starInventory.fibre zm
        (some (DelayDepositRepairLabels.boundaryRendered
          (.north mu (.lo p DelayStructuralControl.initial 3)) f)) := by
    rw [R5StarDelayTailRegistration.star_lo3_fibre]
    exact Finset.mem_singleton_self _
  exact (Inventory.mem_fibre.mp member).1

theorem tdnChild_mem (u : PhysicalTile 3 String) (e : Direction 3)
    (h : TdnChild u e) : u ∈ starInventory.stock := by
  rcases h with ⟨f, p, rfl, _⟩
  exact R5StarTdnRouteReceiving.firstLO3_mem_star 0 p f

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      DelayChild u e ∨ TdnChild u e

namespace StationOwner

open OwnedCore
open R5StarTdmStationRegistration.NativeReceiver
open R5Lift1J (LL Ent relabel inLab inFace_some)
open R5TdnStructJ (GLab tag entsN allShapesN recv_in)
open R5StarTdmLabelDir (spellGM setP)
open R5StarTdmStationRef (strTileM)
open R5SpellFaithful3 (CanonN NSN shearN_form)
open R5StarTdmSpellInj (castP)

attribute [local irreducible] DelayDepositRepairLabels.oldStock

private abbrev heads := R5StarTdmStationRegistration.StationNamespace.heads
private abbrev Ns (s : String) : Prop := HeadIn heads s

private theorem station_head (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true) :
    StemIn heads (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  cases gamma with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
    all_goals try contradiction
    all_goals try (simp only [R5SpellFaithful3.CanonN, R5SpellFaithful2.privBase,
      R5Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [R5StarTdmLabelDir.spellGM,R5StarTdmStationRef.spellM,
          R5StarTdmStationRef.spellBaseM,TdmStructuralNorth.lo,TdmStructuralNorth.localLab,
          TdmStructuralNorth.transitionLab,TdmStructuralNorth.transitionFields,
          TdmStructuralNorth.baseLab,TdmStructuralNorth.rawLab,TdmStructuralNorth.stateName,
          TdmStructuralNorth.bridgeLab,TdmStructuralNorth.sa,TdmStructuralCore.modeSpell,
          TdmStructuralCore.parityName,TdmStructuralCore.passName,TdmStructuralCore.guidePortSpell,
          TdmStructuralForkFamily.resetStartForkSpelling,FamilyF0TdmStructural.shearSpelling]
      all_goals
        try simp only [List.cons_append,List.nil_append,R5SpellFaithful.intercalate1,
          R5SpellFaithful.intercalate2,R5SpellFaithful.intercalate3,R5SpellFaithful.intercalate4,
          R5SpellFaithful3.intercalate5,R5SpellFaithful3.intercalate6,R5SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc,String.reduceAppend]
        tdm_station_stem

/-- Installed frame suffixes preserve the exact native source field. -/
private theorem framed_head (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (j : Fin 4) : Ns (FrozenFrames.label j (R5StarTdmLabelDir.spellGM jm mu gamma)) :=
  HeadIn.append (HeadIn.of_stemIn (station_head jm mu gamma canonical)) _

private theorem base_mode (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (l : R5Lift1J.LL) (ordinary : R5StarTdmSpellInj.NS l) :
    ∃ base, R5StarTdmStationRef.spellM jm mu p b l = base ++ R5StarTdmSpellInj.modeStr mu := by
  cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
  all_goals try exact ordinary.elim
  all_goals
    dsimp only [R5StarTdmStationRef.spellM,R5StarTdmStationRef.spellBaseM,
      TdmStructuralNorth.lo,TdmStructuralNorth.localLab,TdmStructuralNorth.transitionLab,
      TdmStructuralNorth.baseLab,TdmStructuralNorth.bridgeLab,TdmStructuralNorth.sa,
      TdmStructuralCore.modeSpell,TdmStructuralForkFamily.resetStartForkSpelling,
      R5StarTdmSpellInj.modeStr]
    exact ⟨_,rfl⟩

private theorem ordinary_mode (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (ordinary : R5SpellFaithful3.NSN gamma = true) :
    ∃ base, R5StarTdmLabelDir.spellGM jm mu gamma = base ++ R5StarTdmSpellInj.modeStr mu := by
  obtain ⟨j,p,b,l,hl,rfl | rfl⟩ := R5StarTdmLabelDir.ns_of_canon gamma canonical ordinary
  · exact base_mode jm mu p false l hl
  · exact base_mode jm mu p b l hl

private theorem q6e_face_ne (j : Fin 4) (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e ≠
      some (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma)) := by
  intro equal
  cases normal : R5SpellFaithful3.NSN gamma with
  | false =>
    obtain ⟨jN,p,b,l,n,rfl⟩ := R5SpellFaithful3.shearN_form normal
    have incoming : HeadIn ["c43-r1-shear[tdm,"]
        (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu (.prv jN p b (.shear l n)))) := by
      apply HeadIn.append
      apply HeadIn.of_stemIn
      change StemIn ["c43-r1-shear[tdm,"]
        (FamilyF0TdmStructural.shearSpelling (R5StarTdmStationRef.spellM jm mu p b l) n)
      dsimp only [FamilyF0TdmStructural.shearSpelling]
      repeat (first | apply StemIn.append | exact StemIn.lit (by simp))
    obtain ⟨head,member,tail,shape⟩ := Q6ESourceLabels.family_stem j i e _ equal
    have sep : OwnedCore.Sep (String.ofList head) ["c43-r1-shear[tdm,"] := by
      have all : ∀ h ∈ Q6ESourceLabels.stemsC,
          OwnedCore.Sep (String.ofList h) ["c43-r1-shear[tdm,"] := by decide
      exact all head member
    exact not_headIn_of_sep sep (by rw [← shape]; exact incoming)
  | true =>
    obtain ⟨t,owned,d,l,face,render⟩ := Q6ESourceLabels.family_face j i e _ equal
    have closed := Q6ESourceLabels.base_closed t owned d l face
    have safe : R5StarTrvComponentOrient.FrameSafe l := by
      rcases closed with h | ⟨a,rfl⟩
      · exact Or.inl h
      · exact R5StarTrvComponentOrient.fs_append a "#side0" (by decide) (by decide)
    have frames := R5StarTrvComponentOrient.frame_eq safe
      (R5StarTdmComponentOrient.spellGM_fs jm mu gamma canonical) render.symm
    obtain ⟨base,modeEq⟩ := ordinary_mode jm mu gamma canonical normal
    have last := congrArg (fun x : String => x.toList.getLast?) (frames.2.trans modeEq)
    rcases closed with hc | ⟨a,rfl⟩
    · rw [hc,String.toList_append,List.getLast?_append] at last
      cases mu <;> simp [R5StarTdmSpellInj.modeStr] at last
    · cases mu <;> simp [String.toList_append,List.getLast?_append,
        R5StarTdmSpellInj.modeStr] at last

/-- The full non-F catalogue branch is excluded by its installed source
grammars; the Q6E branch uses its proved closing character, not an opaque
codebook or a coarse shared north-role head. -/
private theorem nonF_face_ne (fam : R5Inventory.Fam) (nonF : ∀ j, fam ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    t e ≠ some (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma)) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Family.mem_stock.mp owned
    exact q6e_face_ne j i e jm mu gamma canonical k equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j,rfl⟩ := z
    exact R5StarTdmStationRegistration.StationNamespace.Z10B.installed j t owned e _ equal (framed_head jm mu gamma canonical k)
  exact R5StarTdmStationRegistration.StationNamespace.regular_free fam nonF
    (by intro j same; exact even ⟨j,same⟩)
    (by intro j same; exact z ⟨j,same⟩) t owned e _ equal (framed_head jm mu gamma canonical k)

private theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) ≠
      some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  obtain ⟨i,oriented,clean⟩ := trv_input_clean t ht
  have source : R5StarTdmComponentOrient.RecvTdm (spellGM jm mu g) (R5TdnStructJ.dirG g) :=
    Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩
  have forced := input_from_query recvMP_functional recvMP_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) oriented)
    (spellGM jm mu g) (R5TdnStructJ.dirG g) (Or.inl source) f f' face
  exact clean _ forced.2.2 (R5StarTdmCrossOrient.tdm_has_tilde source)

private theorem tdn_apart (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTdnComponentOrient.recvTdn_safe a d receiving)
    (R5StarTdmComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact R5StarTdmCrossOrient.tdn_no_tilde receiving
    (R5StarTdmCrossOrient.tdm_has_tilde (Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩))

private theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarLftCopyGrammar.recvLft_safe a d receiving)
    (R5StarTdmComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact R5StarTdmCrossOrient.LftClean.receiving 'M' (Or.inl rfl) receiving
    (R5StarTdmCrossOrient.tdm_station_M jm mu g hg)


private theorem probe_sep : ∀ p ∈ P5TOwnClass.HP5, Sep p heads := by
  tdm_sep_chars P5TOwnClass.HP5

private def Away (l : String) : Prop := ∃ p rest, Sep p heads ∧ l = p ++ rest

private theorem Away.outside {l : String} (h : Away l) : ¬ Ns l := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact not_headIn_of_sep hp
private theorem Away.of_head {H : List String} {l : String}
    (sep : ∀ p ∈ H, Sep p heads) (h : HeadIn H l) : Away l := by
  obtain ⟨p,hp,hpre⟩ := h
  obtain ⟨tail,htail⟩ := hpre
  exact ⟨p,String.ofList tail,sep p hp,
    by apply String.toList_injective; simpa using htail.symm⟩

private theorem f_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilyF0Structural.family j).stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ u ∈ TdmStructuralPassFamily.componentFamily.stock, t = FrozenFrames.tile j u := by
  rw [DelayDepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart u hu jm mu _ hg f j face).elim
  · exact (R5StarTdmStationRegistration.DelayFields.component_ne j t ht _ jm mu _ hg f face).elim
  · change t ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart u hu jm mu _ hg f j _ face).elim
  · change t ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u,hu,rfl⟩
  · change t ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_apart u hu jm mu _ hg f j _ face).elim

private theorem u0_component (t : PhysicalTile 3 String)
    (ht : t ∈ R5Inventory.r5Inventory.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  obtain ⟨fam,owned⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mp ht
  rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨j,rfl⟩
  · exact (nonF_face_ne fam (by intro j equal; cases equal; exact nonF)
      t owned _ jm mu g hg f face).elim
  · obtain ⟨u,hu,equal⟩ := f_component j t owned jm mu g hg f face
    exact ⟨j,u,hu,equal⟩

private theorem seam_station_ne (j : Fin 4) (q : Bool) (e : Direction 3)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4) :
    P5SeamRepair.seamFork j q e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  by_cases output : e = P5ForkReplacementDesign.outputDir j
  · subst e
    rw [P5SeamRepair.seamFork_output,Option.some.injEq] at face
    have separated := Away.of_head probe_sep
      (P5TOwnClass.seam_headIn (j+2) q)
    exact separated.outside (face.symm ▸ framed_head jm mu g hg f)
  · rw [P5SeamRepair.seamFork_off_output j q e output] at face
    have old : P5ForkReplacementDesign.oldFork j q ∈
        (R5Inventory.r5Inventory.family (R5Inventory.Fam.z10b j)).stock := by
      change P5ForkReplacementDesign.oldFork j q ∈ (FrozenFrames.family j Z10BStructural.base).stock
      exact P5SeamRepair.oldFork_mem_framed_base j q
    exact R5StarTdmStationRegistration.StationNamespace.Z10B.installed j _ old e _ face
      (framed_head jm mu g hg f)

private theorem u5_component (t : PhysicalTile 3 String)
    (ht : t ∈ P5SeamRepair.r5InventorySeam.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
    ⟨old,_⟩ | ⟨j,q,_,rfl⟩
  · exact u0_component t old jm mu g hg f face
  · exact (seam_station_ne j q _ jm mu g hg f face).elim

private theorem new_port_ne (a : DelayDepositRepairStock.Params) (j : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length) (e : Direction 3)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4)
    (old : PhysicalTile 3 String) (hold : old ∈ DelayDepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (FrozenFrames.label f (spellGM jm mu g))) :
    DelayDepositRepairStock.newTile a j i e ≠
      some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i e _ face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact R5StarTdmStationRegistration.DelayFields.boundary_ne _ jm mu g hg j f reset.2.2.symm
  · exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) j old hold d _ oldFace fresh.symm
  · exact R5StarTdmStationRegistration.DelayFields.boundary_ne l jm mu g hg j f boundary.symm

/-- Exact native ownership of a directed station-port query in the entire
installed stock. The source-face witness is consumed only for fresh-label
exclusion and is supplied internally by each actual station or fork. -/
theorem star_component (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4)
    (old : PhysicalTile 3 String) (hold : old ∈ DelayDepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (FrozenFrames.label f (spellGM jm mu g)))
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  rcases (DelayDepositRepairStock.mem_star_iff t).mp ht with ⟨prior,_⟩ | new
  · exact u5_component t prior jm mu g hg f face
  · obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff t).mp new
    exact (new_port_ne a j i _ jm mu g hg f old hold d oldFace face).elim

end StationOwner


private theorem station_parent_spell (j : TdmStructuralCore.Pass) (mu p b : Bool) :
    R5StarTdmStationParents.tdmSpell j mu p b =
      R5StarTdmStationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l n ih =>
      simp only [R5StarTdmStationParents.tdmSpell, R5StarTdmStationRef.spellM, ih]
  | _ => rfl

theorem station_component (j : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b) :
    R5StarTdmStationRef.strTileM j mu p b en ∈
      TdmStructuralPassFamily.componentFamily.stock := by
  apply R5StarDeliveryPrefixStock.tdmStation_src_mem j mu p b
    (R5OutBtermLiftJ.P en.c, R5StarTdmStationRef.strTileM j mu p b en)
  rw [R5StarTdmStationParents.actual_tdmStation_eq, station_parent_spell]
  have entry : (R5OutBtermLiftJ.P en.c, en.t) ∈ R5TdnStructJ.stationN p b := by
    rw [← R5TdnStructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

/-! The two per-constructor cases below are `private` for the export reason
recorded at `Src`: their types mention `Src.station … hen` and `Src.route … hen`.
Private names are not indexed; the public interface is `case` below. -/

/-- Every station, bridge, guide and fork contact closes inside TDM. -/
private theorem station_case (f : Fin 4) (j : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (hmem : FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en) ∈
      starInventory.stock) : Case (.station f j mu p b en hen hmem) := by
  intro u e hu hpos
  by_cases hi : e = input (.station f j mu p b en hen hmem)
  · exact Or.inl hi
  obtain ⟨d, rfl⟩ : ∃ d, R5StarTrvStationOrient.rot f d = e :=
    ⟨(FrameAction.dirPerm (QT.rhoPow f.val)).symm e, Equiv.apply_symm_apply _ _⟩
  have hdi : d ≠ en.ind := by
    intro hd
    apply hi
    rw [hd]
    rfl
  obtain ⟨L, hX, hY⟩ := positive_faces
    (FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en)) u
    (R5StarTrvStationOrient.rot f d) hpos
  have hSource := hX
  rw [frozen_face] at hX
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hX
  rw [R5StarTdmLabelDir.strTileM_eq] at ha
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hcanon := R5StarTdnStationOrient.face_canon 0 p b en hen d g hg
  have hout := R5StarTdnStationOrient.face_out 0 p b en hen d g hg hdi
  have query : u (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (R5StarTdmLabelDir.spellGM j mu g)) := by
    simpa only [rot_opp, hout, Direction.opposite_opposite] using hY
  have hold := R5StarTdmStationRegistration.NativeReceiver.component_old
    (R5StarTdmStationRef.strTileM j mu p b en)
    (station_component j mu p b en hen) f
  obtain ⟨f', t, ht, rfl⟩ := StationOwner.star_component u hu j mu g hcanon f
    (FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en)) hold
    (R5StarTrvStationOrient.rot f d) hSource query
  obtain ⟨s, i, hs, hsi, horiented⟩ := component_source f' t ht
  have hinput := (R5StarTdmComponentOrient.tdm_framed
    (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
      (R5StarTdmLabelDir.station_oriented j mu p b en hen))
    horiented f f' (R5StarTrvStationOrient.rot f d)
    (FrozenFrames.label f (R5StarTdmLabelDir.spellGM j mu g))
    hSource hY hi).2
  exact Or.inr (Or.inl ⟨s, hs, hinput.trans hsi.symm⟩)


private theorem route_all_iff (en : R5TdnRouteJ.EntR) :
    en ∈ R5TdnRouteJ.allE ↔
      en ∈ R5StarTdmRouteRegistration.actualE ∨ en = R5TdnRouteJ.luE := by
  simp only [R5TdnRouteJ.allE, R5StarTdmRouteRegistration.actualE,
    List.mem_append, List.mem_singleton]

private theorem first_station_entry (p b : Bool) :
    ∃ en : R5Lift1J.Ent, en ∈ R5TdnStructJ.entsN p b ∧
      en.ind = zm ∧ en.t = R5Lift1J.readerTileL false .lu := by
  obtain ⟨en, hh, hc, ht⟩ := (R5TdnStructJ.allShapesN p b).head
  have member : en ∈ R5TdnStructJ.entsN p b := by
    have hhead := hh
    rw [List.head?_eq_getElem?] at hhead
    obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp hhead
    exact chosen ▸ List.getElem_mem bound
  refine ⟨en, member, ?_, ht⟩
  cases station : R5TdnStructJ.stationN p b with
  | nil => simp [R5TdnStructJ.entsN, station, R5Lift1J.annotate] at hh
  | cons m rest =>
    simp only [R5TdnStructJ.entsN, station, R5Lift1J.annotate,
      List.head?_cons, Option.some.injEq] at hh
    subst en
    change R5Lift1J.dirTo (R5Lift1J.P3 m.1) R5Lift1J.parentC = zm
    change R5Lift1J.P3 m.1 = (-1, 1, 1) at hc
    rw [hc]
    rfl

private theorem first_station_receiver
    (j : TdmStructuralCore.Pass) (mu p b : Bool) (en : R5Lift1J.Ent)
    (member : en ∈ R5TdnStructJ.entsN p b) (hin : en.ind = zm)
    (entry : R5StarTdmStationRef.strTileM j mu p b en zm =
      some (TdmStructuralNorth.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u zm = some (FrozenFrames.label f (TdmStructuralNorth.lo j mu p 3))) :
    u = FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en) := by
  have atInput : R5StarTdmStationRef.strTileM j mu p b en en.ind =
      some (R5StarTdmStationRef.spellM j mu p b (R5Lift1J.inLab en)) := by
    change (en.t en.ind).map (R5StarTdmStationRef.spellM j mu p b) = _
    rw [R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : R5StarTdmStationRef.strTileM j mu p b en en.ind =
      some (TdmStructuralNorth.lo j mu p 3) := by
    rw [hin]
    exact entry
  have query : R5StarTdmLabelDir.spellGM j mu
      (R5TdnStructJ.tag 0 p b (R5Lift1J.inLab en)) = TdmStructuralNorth.lo j mu p 3 := by
    rw [R5StarTdmLabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : R5StarTrvStationOrient.rot f en.ind = zm := by
    rw [hin, rot_zm]
  apply R5StarTdmStationRegistration.NativeReceiver.star_station
    u hu j mu p b en member f
  rw [direction, query]
  exact face

private theorem boundary_lo3_frame (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (state : DelayStructuralControl.DState)
    (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered (.north mu (.lo p state 3)) f =
      FrozenFrames.label f (DelayStructuralNorthSpelling.spell mu (.lo p state 3)) := by
  simp only [DelayDepositRepairLabels.boundaryRendered, FrameAction.standard_rotLabel,
    FamilyF0DelayTagged.taggedSpell]
  change FamilyF0DelayTagged.render (_, (0 : Fin 4) + f) = _
  rw [zero_add]
  exact DelayDepositP5Boundary.render_eq_frame _ f

private theorem route_case (f : Fin 4) (j : TdmStructuralCore.Pass) (mu p : Bool)
    (en : R5TdnRouteJ.EntR) (hen : en ∈ R5StarTdmRouteRegistration.actualE)
    (hmem : FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en) ∈
      starInventory.stock) : Case (.route f j mu p en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, R5StarTrvStationOrient.rot f d = e :=
    ⟨(FrameAction.dirPerm (QT.rhoPow f.val)).symm e, Equiv.apply_symm_apply _ _⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces
    (FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en)) u
    (R5StarTrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  have ha' : (en.t d).map (R5StarTdmRouteRef.spellTM j mu p) = some a := ha
  rcases (R5TdnRouteJ.faces_all en
    (R5StarTdmRouteRegistration.actual_all en hen)).2 d with
    hnone | hdind | ⟨n, hn, hdir, hlab⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hdind hdi
  · have han : a = R5StarTdmRouteRef.spellTM j mu p (R5TdnRouteJ.inLabR n) := by
      rw [hlab] at ha'
      exact (Option.some.inj ha').symm
    rw [hdir, Direction.opposite_opposite, han] at hY
    rcases (route_all_iff n).mp hn with hnA | hnL
    · have htile := R5StarTdmRouteRegistration.star_route n hnA j mu p f u hu hY
      have hmemA : FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p n) ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.route f j mu p n hnA hmemA, ?_, ?_⟩)
      · show FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p n) = u
        exact htile.symm
      · show (R5StarTrvStationOrient.rot f d).opposite =
          R5StarTrvStationOrient.rot f n.ind
        rw [rot_opp, hdir, Direction.opposite_opposite]
    · have hind : n.ind = zm := by rw [hnL]; rfl
      have hinl : R5TdnRouteJ.inLabR n = R5Lift1RouteJ.LR.launch := by
        rw [hnL]
        rfl
      rw [hind, rot_zm, hinl] at hY
      change u zm = some (FrozenFrames.label f
        (TdmStructuralRouteFamily.nextLaunch j mu p)) at hY
      by_cases hj : j.val < 2
      · rw [TdmStructuralRouteFamily.nextLaunch, dif_pos hj] at hY
        let j' : TdmStructuralCore.Pass := ⟨j.val + 1, by omega⟩
        obtain ⟨enLU, henLU, hindLU, htileLU⟩ := first_station_entry (!p) false
        have entry : R5StarTdmStationRef.strTileM j' mu (!p) false enLU zm =
            some (TdmStructuralNorth.lo j' mu (!p) 3) := by
          change (enLU.t zm).map (R5StarTdmStationRef.spellM j' mu (!p) false) = _
          rw [htileLU]
          rfl
        have htile := first_station_receiver j' mu (!p) false enLU henLU
          hindLU entry f u hu hY
        have hmemLU : FrozenFrames.tile f
            (R5StarTdmStationRef.strTileM j' mu (!p) false enLU) ∈ starInventory.stock := by
          rw [← htile]
          exact hu
        refine Or.inr (Or.inl ⟨.station f j' mu (!p) false enLU henLU hmemLU, ?_, ?_⟩)
        · show FrozenFrames.tile f
            (R5StarTdmStationRef.strTileM j' mu (!p) false enLU) = u
          exact htile.symm
        · show (R5StarTrvStationOrient.rot f d).opposite =
            R5StarTrvStationOrient.rot f enLU.ind
          rw [rot_opp, hdir, Direction.opposite_opposite, hind, hindLU]
      · rw [TdmStructuralRouteFamily.nextLaunch, dif_neg hj] at hY
        have member : u ∈ starInventory.fibre zm
            (some (DelayDepositRepairLabels.boundaryRendered
              (.north (TdmStructuralRouteFamily.delayMode mu)
                (.lo (TdmStructuralRouteFamily.delayParity (!p))
                  DelayStructuralControl.initial 3)) f)) := by
          apply Inventory.mem_fibre.mpr
          refine ⟨hu, ?_⟩
          rw [boundary_lo3_frame]
          exact hY
        rw [R5StarDelayTailRegistration.star_lo3_fibre] at member
        refine Or.inr (Or.inr (Or.inl ⟨f,
          TdmStructuralRouteFamily.delayMode mu,
          TdmStructuralRouteFamily.delayParity (!p),
          Finset.mem_singleton.mp member, ?_⟩))
        rw [rot_opp, hdir, Direction.opposite_opposite, hind, rot_zm]

theorem case : ∀ s : Src, Case s
  | .station f j mu p b en hen hmem =>
      station_case f j mu p b en hen hmem
  | .route f j mu p en hen hmem =>
      route_case f j mu p en hen hmem

end Tile.Section4.Round3.R5StarOrientationTdm

#print axioms Tile.Section4.Round3.R5StarOrientationTdm.case
#print axioms Tile.Section4.Round3.R5StarOrientationTdm.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationTdm.tile_mem
