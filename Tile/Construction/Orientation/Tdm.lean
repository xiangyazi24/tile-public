/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.RouteRegistration
import Tile.Construction.Passes.Tdn.RouteReceiving
import Tile.Construction.Orientation.ResidueGate
import Tile.Construction.Passes.Delay.StemClash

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

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)
open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The TDM sources. The two raw `_ ∈ starInventory.stock` fields make every theorem
whose type mentions a partially applied constructor `Src.station … hen` or
`Src.route … hen` expensive for Lean 4.33's `LibrarySuggestions.SymbolFrequency`
module export: it folds the type of every indexed theorem, computes `getFunInfo` of
such partial applications and so `whnf`s the remaining field type, which overflows
the default `maxRecDepth` while the `.olean` is written (the same finding as
`EnOk`/`StarOk` in `Tile.Construction.Orientation.Trv`). The constructor-equation lemmas
(`injEq`, `inj`, `sizeOf_spec`) are unused and are therefore not generated; the
constructor types are unchanged. -/
inductive Src where
  | station (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
      (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
          Tile.Construction.Passes.Tdn.StructJ.entsN p b)
      (hmem :
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
          mu p b en) ∈
        starInventory.stock)
  | route (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
      (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
          Tile.Construction.Passes.Tdm.RouteRegistration.actualE)
      (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p en) ∈
        starInventory.stock)

def tileRaw : Src → PhysicalTile 3 String
  | .station f j mu p b en _ _ =>
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu
          p b en)
  | .route f j mu p en _ _ =>
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p
          en)

def input : Src → Direction 3
  | .station f _ _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  | .route f _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind

theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem rot_opp (f : Fin 4) : ∀ d : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f d.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem rot_zm (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j mu p b en hen _ => by
      change
          (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM
          j mu p b en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact Tile.Construction.Passes.Tdm.LabelDir.in_some j mu p b en hen
  | .route f j mu p en hen _ => by
      change (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact Tile.Construction.Passes.Tdm.RouteRef.in_some j mu p en
        (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen)

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ _ _ _ _ _ _ hmem => hmem
  | .route _ _ _ _ _ _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

private theorem framed_not_port (f : Fin 4) (L : String) (d : Direction 3)
    (recv : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L d) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label f L) := by
  rintro ⟨k, hk⟩
  have htilde : '~' ∈ (Tile.Construction.Frames.Frozen.label f L).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde recv)
  have hno : '~' ∉ (Tile.Construction.Frames.Frozen.label k
      Tile.Construction.Labels.DRPString.portLabel).toList := by
    fin_cases k <;> decide
  rw [Tile.Construction.Orientation.ResidueGate.port_eq k] at hk
  rw [hk] at htilde
  exact hno htilde

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .station f j mu p b en hen _ => by
      rintro ⟨hz, L, hL, hport⟩
      rw [← hz] at hL
      change Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) = some L at hL
      rw [frozen_face] at hL
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact framed_not_port f l en.ind
        (Or.inl ((Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen).1 l hl))
            hport
  | .route f j mu p en hen _ => by
      rintro ⟨hz, L, hL, hport⟩
      rw [← hz] at hL
      change Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) = some L at hL
      rw [frozen_face] at hL
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact framed_not_port f l en.ind
        (Or.inr ((Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
          (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen)).1 l hl)) hport

theorem component_mem_star (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    Tile.Construction.Frames.Frozen.tile f t ∈ starInventory.stock := by
  simpa only [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq] using
    Tile.Construction.Intake.DeliveryPrefixStock.tdm_mem_star f t ht

/-- Every original component tile, in every frame, has a source and its actual orientation. -/
theorem component_source (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∃ (s : Src) (i : Direction 3),
      tileRaw s = Tile.Construction.Frames.Frozen.tile f t ∧
      input s = Tile.Construction.Travel.TrvStationOrient.rot f i ∧
      Tile.Construction.Family.FOrientCore.OrientedBy
          Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm t i := by
  have hs := component_mem_star f t ht
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hstation | hguide) | hfork) | hroute
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inl hstation)
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inl hguide))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inr hfork))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.route_actual t hroute
    exact ⟨.route f j mu p en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
          (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen))⟩

/-- The exact first DELAY tile, with its actual receiving face. -/
def DelayChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (mu : Tile.Construction.Passes.Delay.Control.Mode)
      (p : Tile.Construction.Passes.Delay.Control.Parity),
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) ∧
    e.opposite = zm

/-- The exact first TDN tile. The pinned TDM component does not use this alternative. -/
def TdnChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (p : Bool),
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3
        0 p) ∧
    e.opposite = zm


theorem delayChild_mem (u : PhysicalTile 3 String) (e : Direction 3)
    (h : DelayChild u e) : u ∈ starInventory.stock := by
  rcases h with ⟨f, mu, p, rfl, _⟩
  have member :
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
        (Tile.Construction.Passes.Delay.Driver.luTile mu p
            Tile.Construction.Passes.Delay.Control.initial) ∈
      starInventory.fibre zm
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p Tile.Construction.Passes.Delay.Control.initial 3)) f)) := by
    rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Inventory.mem_fibre.mp member).1

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      DelayChild u e ∨ TdnChild u e

namespace StationOwner

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in)
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)
open Tile.Construction.Passes.Tdm.StationRef (strTileM)
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN shearN_form)
open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

private abbrev heads := Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.heads
private abbrev Ns (s : String) : Prop := HeadIn heads s

/-- Every TDM station label begins with a grammar head
(`Tile.Construction.Passes.Tdm.StationHeadGrammar.heads`). -/
private theorem station_headL (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) :
    Tile.Construction.Passes.Tdm.StationHeadGrammar.StemInL
        Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.headsL
      (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma) := by
  cases gamma with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
    all_goals try contradiction
    all_goals try (simp only [Tile.Construction.Probe.SpellFaithful3.CanonN,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
      Tile.Construction.Passes.Lift.Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [Tile.Construction.Passes.Tdm.LabelDir.spellGM,
            Tile.Construction.Passes.Tdm.StationRef.spellM,
          Tile.Construction.Passes.Tdm.StationRef.spellBaseM,Tile.Construction.Passes.Tdm.North.lo,
              Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
              Tile.Construction.Passes.Tdm.North.transitionFields,
          Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
              Tile.Construction.Passes.Tdm.North.stateName,
          Tile.Construction.Passes.Tdm.North.bridgeLab,Tile.Construction.Passes.Tdm.North.sa,
              Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Tdm.Core.parityName,Tile.Construction.Passes.Tdm.Core.passName,
              Tile.Construction.Passes.Tdm.Core.guidePortSpell,
          Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
              Tile.Construction.Family.F0Tdm.shearSpelling]
      all_goals
        try simp only
                [List.cons_append,List.nil_append,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
              Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
              Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
          Tile.Construction.Probe.SpellFaithful3.intercalate5,
              Tile.Construction.Probe.SpellFaithful3.intercalate6,
              Tile.Construction.Probe.SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc,String.reduceAppend]
        repeat (first
          | exact Tile.Construction.Passes.Tdm.StationHeadGrammar.StemInL.lit (by decide)
          | apply Tile.Construction.Passes.Tdm.StationHeadGrammar.StemInL.append)

private theorem station_head (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) :
    StemIn heads (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma) :=
  Tile.Construction.Passes.Tdm.StationHeadGrammar.stemIn_of_stemInL
      Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.heads_toList
    (station_headL jm mu gamma canonical)

/-- Installed frame suffixes preserve the exact native source field. -/
private theorem framed_head (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true)
    (j : Fin 4) : Ns (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma)) :=
  HeadIn.append (HeadIn.of_stemIn (station_head jm mu gamma canonical)) _

private theorem base_mode (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (ordinary :
        Tile.Construction.Passes.Tdm.SpellInj.NS l) :
    ∃ base, Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l = base ++
        Tile.Construction.Passes.Tdm.SpellInj.modeStr mu := by
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
  all_goals try exact ordinary.elim
  all_goals
    dsimp only [Tile.Construction.Passes.Tdm.StationRef.spellM,
        Tile.Construction.Passes.Tdm.StationRef.spellBaseM,
      Tile.Construction.Passes.Tdm.North.lo,Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
      Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.bridgeLab,
          Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
      Tile.Construction.Passes.Tdm.SpellInj.modeStr]
    exact ⟨_,rfl⟩

private theorem ordinary_mode (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true)
    (ordinary : Tile.Construction.Probe.SpellFaithful3.NSN gamma = true) :
    ∃ base, Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma = base ++
        Tile.Construction.Passes.Tdm.SpellInj.modeStr mu := by
  obtain ⟨j,p,b,l,hl,rfl | rfl⟩ := Tile.Construction.Passes.Tdm.LabelDir.ns_of_canon gamma canonical
      ordinary
  · exact base_mode jm mu p false l hl
  · exact base_mode jm mu p b l hl

private theorem q6e_face_ne (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily
    j).Index)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM
          jm mu gamma)) := by
  intro equal
  cases normal : Tile.Construction.Probe.SpellFaithful3.NSN gamma with
  | false =>
    obtain ⟨jN,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form normal
    have incoming : HeadIn ["c43-r1-shear[tdm,"]
        (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm
            mu (.prv jN p b (.shear l n)))) := by
      apply HeadIn.append
      apply HeadIn.of_stemIn
      change StemIn ["c43-r1-shear[tdm,"]
        (Tile.Construction.Family.F0Tdm.shearSpelling
            (Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l) n)
      dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
      repeat (first | apply StemIn.append | exact StemIn.lit (by simp))
    obtain ⟨head,member,tail,shape⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e _
        equal
    have sep : Tile.Construction.Family.OwnedCore.Sep (String.ofList head)
        ["c43-r1-shear[tdm,"] := by
      have all : ∀ h ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
          Tile.Construction.Family.OwnedCore.Sep (String.ofList h) ["c43-r1-shear[tdm,"] := by
              decide
      exact all head member
    exact not_headIn_of_sep sep (by rw [← shape]; exact incoming)
  | true =>
    obtain ⟨t,owned,d,l,face,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i e
        _ equal
    have closed := Tile.Construction.Prefix.EvenSourceLabels.base_closed t owned d l face
    have safe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe l := by
      rcases closed with h | ⟨a,rfl⟩
      · exact Or.inl h
      · exact Tile.Construction.Travel.TrvComponentOrient.fs_append a "#side0" (by decide)
          (by decide)
    have frames := Tile.Construction.Travel.TrvComponentOrient.frame_eq safe
      (Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_fs jm mu gamma canonical) render.symm
    obtain ⟨base,modeEq⟩ := ordinary_mode jm mu gamma canonical normal
    have last := congrArg (fun x : String => x.toList.getLast?) (frames.2.trans modeEq)
    rcases closed with hc | ⟨a,rfl⟩
    · rw [hc,String.toList_append,List.getLast?_append] at last
      cases mu <;> simp [Tile.Construction.Passes.Tdm.SpellInj.modeStr] at last
    · cases mu <;> simp [String.toList_append,List.getLast?_append,
        Tile.Construction.Passes.Tdm.SpellInj.modeStr] at last

/-- The full non-F catalogue branch is excluded by its installed source
grammars; the Q6E branch uses its proved closing character, not an opaque
codebook or a coarse shared north-role head. -/
private theorem nonF_face_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, fam ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma)) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
    exact q6e_face_ne j i e jm mu gamma canonical k equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j,rfl⟩ := z
    exact Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.Z10B.installed j t owned
        e _ equal (framed_head jm mu gamma canonical k)
  exact Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.regular_free fam nonF
    (by intro j same; exact even ⟨j,same⟩)
    (by intro j same; exact z ⟨j,same⟩) t owned e _ equal (framed_head jm mu gamma canonical k)

private theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g)) := by
  intro face
  obtain ⟨i,oriented,clean⟩ := trv_input_clean t ht
  have source : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm (spellGM jm mu g)
      (Tile.Construction.Passes.Tdn.StructJ.dirG g) :=
    Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩
  have forced := input_from_query recvMP_functional recvMP_safe
    (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h) oriented)
    (spellGM jm mu g) (Tile.Construction.Passes.Tdn.StructJ.dirG g) (Or.inl source) f f' face
  exact clean _ forced.2.2 (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde source)

private theorem tdn_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f' t e ≠ some
        (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g)) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe a d receiving)
    (Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde receiving
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩))

private theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f' t e ≠ some
        (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g)) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe a d receiving)
    (Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'M' (Or.inl rfl) receiving
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M jm mu g hg)


private theorem probe_sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5,
    Sep p heads := by
  stem_sep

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
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g))) :
    ∃ u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock, t =
        Tile.Construction.Frames.Frozen.tile j u := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart u hu jm mu _ hg f j face).elim
  · exact (Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.component_ne j t ht _ jm mu
      _ hg f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart u hu jm mu _ hg f j _ face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u,hu,rfl⟩
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_apart u hu jm mu _ hg f j _ face).elim

private theorem u0_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧ t =
        Tile.Construction.Frames.Frozen.tile j u := by
  obtain ⟨fam,owned⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
  rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨j,rfl⟩
  · exact (nonF_face_ne fam (by intro j equal; cases equal; exact nonF)
      t owned _ jm mu g hg f face).elim
  · obtain ⟨u,hu,equal⟩ := f_component j t owned jm mu g hg f face
    exact ⟨j,u,hu,equal⟩

private theorem seam_station_ne (j : Fin 4) (q : Bool) (e : Direction 3)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
        (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q e ≠
        some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g)) := by
  intro face
  by_cases output : e = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · subst e
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq] at face
    have separated := Away.of_head probe_sep
      (Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn (j+2) q)
    exact separated.outside (face.symm ▸ framed_head jm mu g hg f)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q e output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family
            (Tile.Construction.Labels.Inventory.Fam.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
          (Tile.Construction.Frames.Frozen.family j
          Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.Z10B.installed j _ old e
        _ face
      (framed_head jm mu g hg f)

private theorem u5_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧ t =
        Tile.Construction.Frames.Frozen.tile j u := by
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
    ⟨old,_⟩ | ⟨j,q,_,rfl⟩
  · exact u0_component t old jm mu g hg f face
  · exact (seam_station_ne j q _ jm mu g hg f face).elim

private theorem new_port_ne (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
        (e : Direction 3)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
        (f : Fin 4)
    (old : PhysicalTile 3 String)
        (hold : old ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (Tile.Construction.Frames.Frozen.label f
        (spellGM jm mu g))) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g)) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i e _
      face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne _ jm mu g hg j f
      reset.2.2.symm
  · exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j old hold d _ oldFace
          fresh.symm
  · exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne l jm mu g hg j f
      boundary.symm

/-- Exact native ownership of a directed station-port query in the entire
installed stock. The source-face witness is consumed only for fresh-label
exclusion and is supplied internally by each actual station or fork. -/
theorem star_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
        (f : Fin 4)
    (old : PhysicalTile 3 String)
        (hold : old ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (Tile.Construction.Frames.Frozen.label f
        (spellGM jm mu g)))
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧ t =
        Tile.Construction.Frames.Frozen.tile j u := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp ht with
      ⟨prior,_⟩ | new
  · exact u5_component t prior jm mu g hg f face
  · obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp new
    exact (new_port_ne a j i _ jm mu g hg f old hold d oldFace face).elim

end StationOwner


private theorem station_parent_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p b =
      Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l n ih =>
      simp only [Tile.Construction.Passes.Tdm.StationParents.tdmSpell,
          Tile.Construction.Passes.Tdm.StationRef.spellM, ih]
  | _ => rfl

theorem station_component (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b) :
    Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  apply Tile.Construction.Intake.DeliveryPrefixStock.tdmStation_src_mem j mu p b
    (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
        Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en)
  rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq, station_parent_spell]
  have entry : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, en.t) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

/-! The two per-constructor cases below are `private` for the export reason
recorded at `Src`: their types mention `Src.station … hen` and `Src.route … hen`.
Private names are not indexed; the public interface is `case` below. -/

/-- Every station, bridge, guide and fork contact closes inside TDM. -/
private theorem station_case (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM
        j mu p b en) ∈
      starInventory.stock) : Case (.station f j mu p b en hen hmem) := by
  intro u e hu hpos
  by_cases hi : e = input (.station f j mu p b en hen hmem)
  · exact Or.inl hi
  obtain ⟨d, rfl⟩ : ∃ d, Tile.Construction.Travel.TrvStationOrient.rot f d = e :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, Equiv.apply_symm_apply _ _⟩
  have hdi : d ≠ en.ind := by
    intro hd
    apply hi
    rw [hd]
    rfl
  obtain ⟨L, hX, hY⟩ := positive_faces
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
        b en)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  have hSource := hX
  rw [frozen_face] at hX
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hX
  rw [Tile.Construction.Passes.Tdm.LabelDir.strTileM_eq] at ha
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hcanon := Tile.Construction.Passes.Tdn.StationOrient.face_canon 0 p b en hen d g hg
  have hout := Tile.Construction.Passes.Tdn.StationOrient.face_out 0 p b en hen d g hg hdi
  have query : u (Tile.Construction.Travel.TrvStationOrient.rot f
      (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdm.LabelDir.spellGM j
          mu g)) := by
    simpa only [rot_opp, hout, Direction.opposite_opposite] using hY
  have hold := Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.component_old
    (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en)
    (station_component j mu p b en hen) f
  obtain ⟨f', t, ht, rfl⟩ := StationOwner.star_component u hu j mu g hcanon f
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
        b en)) hold
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hSource query
  obtain ⟨s, i, hs, hsi, horiented⟩ := component_source f' t ht
  have hinput := (Tile.Construction.Passes.Tdm.ComponentOrient.tdm_framed
    (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen))
    horiented f f' (Tile.Construction.Travel.TrvStationOrient.rot f d)
    (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu g))
    hSource hY hi).2
  exact Or.inr (Or.inl ⟨s, hs, hinput.trans hsi.symm⟩)


private theorem route_all_iff (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE ↔
      en ∈ Tile.Construction.Passes.Tdm.RouteRegistration.actualE ∨ en =
          Tile.Construction.Passes.Tdn.RouteJ.luE := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.allE,
      Tile.Construction.Passes.Tdm.RouteRegistration.actualE,
    List.mem_append, List.mem_singleton]

private theorem first_station_entry (p b : Bool) :
    ∃ en : Tile.Construction.Passes.Lift.Lift1J.Ent, en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b ∧
      en.ind = zm ∧ en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu := by
  obtain ⟨en, hh, hc, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  have member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b := by
    have hhead := hh
    rw [List.head?_eq_getElem?] at hhead
    obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp hhead
    exact chosen ▸ List.getElem_mem bound
  refine ⟨en, member, ?_, ht⟩
  cases station : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
  | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,
      List.head?_cons, Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1, 1, 1) at hc
    rw [hc]
    rfl

private theorem first_station_receiver
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
        (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hin : en.ind = zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
        mu p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    rw [hin]
    exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en)) = Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [hin, rot_zm]
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station
    u hu j mu p b en member f
  rw [direction, query]
  exact face

private theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f =
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4) + f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

private theorem route_case (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
        Tile.Construction.Passes.Tdm.RouteRegistration.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
        mu p en) ∈
      starInventory.stock) : Case (.route f j mu p en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, Tile.Construction.Travel.TrvStationOrient.rot f d = e :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, Equiv.apply_symm_apply _ _⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p
        en)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  have ha' : (en.t d).map (Tile.Construction.Passes.Tdm.RouteRef.spellTM j mu p) = some a := ha
  rcases (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
    (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen)).2 d with
    hnone | hdind | ⟨n, hn, hdir, hlab⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hdind hdi
  · have han : a = Tile.Construction.Passes.Tdm.RouteRef.spellTM j mu p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR n) := by
      rw [hlab] at ha'
      exact (Option.some.inj ha').symm
    rw [hdir, Direction.opposite_opposite, han] at hY
    rcases (route_all_iff n).mp hn with hnA | hnL
    · have htile := Tile.Construction.Passes.Tdm.RouteRegistration.star_route n hnA j mu p f u hu hY
      have hmemA : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p n) ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.route f j mu p n hnA hmemA, ?_, ?_⟩)
      · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p n) = u
        exact htile.symm
      · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f n.ind
        rw [rot_opp, hdir, Direction.opposite_opposite]
    · have hind : n.ind = zm := by rw [hnL]; rfl
      have hinl : Tile.Construction.Passes.Tdn.RouteJ.inLabR n =
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch := by
        rw [hnL]
        rfl
      rw [hind, rot_zm, hinl] at hY
      change u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p)) at hY
      by_cases hj : j.val < 2
      · rw [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, dif_pos hj] at hY
        let j' : Tile.Construction.Passes.Tdm.Core.Pass := ⟨j.val + 1, by omega⟩
        obtain ⟨enLU, henLU, hindLU, htileLU⟩ := first_station_entry (!p) false
        have entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU zm =
            some (Tile.Construction.Passes.Tdm.North.lo j' mu (!p) 3) := by
          change (enLU.t zm).map (Tile.Construction.Passes.Tdm.StationRef.spellM j' mu (!p) false) =
              _
          rw [htileLU]
          rfl
        have htile := first_station_receiver j' mu (!p) false enLU henLU
          hindLU entry f u hu hY
        have hmemLU : Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU) ∈
                starInventory.stock := by
          rw [← htile]
          exact hu
        refine Or.inr (Or.inl ⟨.station f j' mu (!p) false enLU henLU hmemLU, ?_, ?_⟩)
        · show Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU) = u
          exact htile.symm
        · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
            Tile.Construction.Travel.TrvStationOrient.rot f enLU.ind
          rw [rot_opp, hdir, Direction.opposite_opposite, hind, hindLU]
      · rw [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, dif_neg hj] at hY
        have member : u ∈ starInventory.fibre zm
            (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.north (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
                (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
                  Tile.Construction.Passes.Delay.Control.initial 3)) f)) := by
          apply Tile.Construction.Family.Inventory.mem_fibre.mpr
          refine ⟨hu, ?_⟩
          rw [boundary_lo3_frame]
          exact hY
        rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at member
        refine Or.inr (Or.inr (Or.inl ⟨f,
          Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu,
          Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),
          Finset.mem_singleton.mp member, ?_⟩))
        rw [rot_opp, hdir, Direction.opposite_opposite, hind, rot_zm]

theorem case : ∀ s : Src, Case s
  | .station f j mu p b en hen hmem =>
      station_case f j mu p b en hen hmem
  | .route f j mu p en hen hmem =>
      route_case f j mu p en hen hmem

end Tile.Construction.Orientation.Tdm

#print axioms Tile.Construction.Orientation.Tdm.case
#print axioms Tile.Construction.Orientation.Tdm.hinOK
#print axioms Tile.Construction.Orientation.Tdm.tile_mem
