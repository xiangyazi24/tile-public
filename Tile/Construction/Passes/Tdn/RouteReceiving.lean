/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.RouteRegistration
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Passes.Tdn.Lo3NonF
import Tile.Construction.Prefix.EvenTdnReset
import Tile.Construction.Passes.Delay.StemClash

/-!
the source analysis: original TDN receiving/source helpers.
Source pin: 2e03d6067f6f31638651478071a1ea5a0f982d3c.

Requires the three visibility-only exports specified in the answer:
shared_input_shape, route_ordinary_heads and regular_route_free.
Their original statements, definitions and proof bodies are unchanged.

The original whole-star targets are not declared here: the non-F
catalogue receiving exclusions identified in the answer remain open.
-/

set_option autoImplicit false
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)
open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)
open Tile.Construction.Passes.Tdn.RouteOrient (rTile)
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver (input_from_query)


/-- Exactly the five original emitted blocks; no prospective LU. -/
def actualE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en ∈ allE :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen

/-- The recursive original support excludes shear-launch as well as launch. -/
theorem actual_receiving_domain (en : EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow (inLabR en) ∧
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch (inLabR en) :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_receiving_domain en hen

theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) :
    inLabR en ≠ LR.launch :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_not_launch en hen

theorem role_actual (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r :=
  Tile.Construction.Passes.Tdm.RouteRegistration.role_actual r

theorem actual_role (en : EntR) (hen : en ∈ actualE) :
    ∃ r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole, en.t = roleTileL r :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_role en hen

/-- Open the actual TDN generator, retaining actualE and all source fields. -/
theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Route.shearedRouteFamily.stock) :
    ∃ j p en, en ∈ actualE ∧ t = rTile j p en := by
  obtain ⟨⟨⟨j, p⟩, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨en, hen, source⟩ := role_actual r
  refine ⟨j, p, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdn.Route.shearedRoleTile j p r = _
  rw [← Tile.Construction.Passes.Tdn.RouteJ.roleTileL_spell, rTile, source]

theorem route_family_owned (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ actualE) :
    rTile j p en ∈ Tile.Construction.Passes.Tdn.Route.shearedRouteFamily.stock := by
  obtain ⟨r, source⟩ := actual_role en hen
  rw [rTile, source, Tile.Construction.Passes.Tdn.RouteJ.roleTileL_spell]
  exact Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Tdn.Route.shearedRouteFamily ((j, p), r)

theorem route_owned (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) :
    rTile j p en ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_right _ (route_family_owned j p en hen)

/-- Install this original tile through the actual F-family constructor.
This uses the checked renderer identity, not arbitrary framing closure. -/
theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f t ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f, ?_⟩
  change Tile.Construction.Frames.Frozen.tile f t ∈ (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_right
  exact Tile.Construction.Passes.Tdn.ComponentOrient.tdn_mem_component f t ht

theorem route_native_input (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ actualE) :
    rTile j p en en.ind = some (spellT j p (inLabR en)) := by
  simp only [rTile, relabel,
    Tile.Construction.Passes.Tdn.RouteJ.inFaceR en (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
        (actual_all en hen)).1,
    Option.map_some]

/-- Recover pass, parity and the entry using the checked twelve-pass parser. -/
theorem route_same (j j' : Pass) (p p' : Bool) (en en' : EntR)
    (hen : en ∈ actualE) (hen' : en' ∈ actualE)
    (labels : spellT j p (inLabR en) = spellT j' p' (inLabR en')) :
    rTile j p en = rTile j' p' en' := by
  obtain ⟨pass, parity, label⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_inj j j' p p'
    (inLabR en) (inLabR en')
    (actual_receiving_domain en hen).1
    (actual_receiving_domain en' hen').1 labels
  have entry : en = en' :=
    Tile.Construction.Passes.Tdn.RouteOrient.inLabR_inj (actual_all en hen) (actual_all en' hen')
        label
  cases pass
  cases parity
  cases entry
  rfl

private theorem station_input_canon (j : Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    Tile.Construction.Probe.SpellFaithful3.CanonN (tag j p b (inLab en)) = true := by
  apply Tile.Construction.Passes.Tdn.StationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

private theorem station_input_not_reset (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) : inLab en ≠ LL.reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [Tile.Construction.Passes.Lift.Lift1J.inOK, reset,
      Tile.Construction.Passes.Lift.Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at admissible
  cases admissible

/-- Stations produce reset but never receive it. The only other shared
constructor is launch, excluded on actual route inputs. -/
theorem route_not_station_input (j jr : Pass) (p b pr : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (er : EntR) (her : er ∈ actualE) :
    spellN j p b (inLab en) ≠ spellT jr pr (inLabR er) := by
  intro equal
  have tagged : spellG (tag j p b (inLab en)) = spellT jr pr (inLabR er) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]
    exact equal
  rcases Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.shared_input_shape
      _ (station_input_canon j p b en hen) jr pr (inLabR er)
      (actual_receiving_domain er her).1 tagged with
      ⟨j', p', reset, _⟩ | ⟨j', p', n, _, launch⟩
  · have notReset := station_input_not_reset p b en hen
    cases label : inLab en <;> simp_all [tag]
  · exact actual_not_launch er her launch

/-- Full inverse in the original TDN component, with independently framed
candidate. The queried face derives both frame and assigned input. -/
theorem component_route (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot
        f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en)))) :
    Tile.Construction.Frames.Frozen.tile f' t = Tile.Construction.Frames.Frozen.tile f
        (rTile j p en) := by
  have source : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (spellT j p (inLabR en)) en.ind :=
    Or.inr ⟨j, p, en, actual_all en hen, rfl, rfl⟩
  have alternatives :
      (∃ k q b e, e ∈ entsN q b ∧ t = Tile.Construction.Passes.Tdn.StationOrient.strTile k q b e) ∨
      (∃ k q e, e ∈ actualE ∧ t = rTile k q e) := by
    rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inl hg)))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with ⟨k, q, b, e, he, rfl⟩ | ⟨k, q, e, he, rfl⟩
  · obtain ⟨_, _, actual⟩ := input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdn.StationOrient.station_oriented k q b e he))
      _ _ source f f' face
    change (e.t e.ind).map (spellN k q b) = _ at actual
    rw [inFace_some ((allShapesN q b).ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact (route_not_station_input k j q b p e he en hen actual).elim
  · obtain ⟨frames, _, actual⟩ := input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdn.RouteOrient.route_oriented k q e (actual_all e he)))
      _ _ source f f' face
    subst f'
    change (e.t e.ind).map (spellT k q) = _ at actual
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR e (Tile.Construction.Passes.Tdn.RouteJ.faces_all
        e (actual_all e he)).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (Tile.Construction.Frames.Frozen.tile f) (route_same k j q p e en he hen actual)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm xp)
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in spellG)
open Tile.Construction.Passes.Tdn.StationOrient (strTile)
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver (input_from_query)

/-- The literal original first-station tile, including all six faces. -/
def firstLO3 (j : Pass) (p : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Tdm.North.tile2 zm (Tile.Construction.Passes.Tdn.Core.lo j p 3) xp
    (Tile.Construction.Passes.Tdn.Station.localLab j p "ln" [toString 0])

private theorem firstLO3_spell (j : Pass) (p : Bool) :
    relabel spellG (relabel (tag j p false) (readerTileL false .lu)) =
      firstLO3 j p := by
  rw [Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,
      Tile.Construction.Passes.Tdn.StructJ.spellG_comp_tag]
  funext e
  simp only [relabel, readerTileL, firstLO3, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem lo3_receiving (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
        (Tile.Construction.Passes.Tdn.Core.lo j p 3) zm :=
  Or.inl ⟨GLab.rdr j p (.lo false 3), rfl, rfl, rfl⟩

private theorem lo3_rot_zm (f : Fin 4) :
    Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

/-- The canonical input and original recv_in equation recover the full
tile. No source bit equality or future station choice is needed. -/
theorem station_lo3_same (jr : Pass) (pr b : Bool) (en : Ent)
    (hen : en ∈ entsN pr b) (j : Pass) (p : Bool)
    (face : strTile jr pr b en en.ind = some (Tile.Construction.Passes.Tdn.Core.lo j p 3)) :
    strTile jr pr b en = firstLO3 j p := by
  have hin := inFace_some ((allShapesN pr b).ent en hen).1
  have canonical : Tile.Construction.Probe.SpellFaithful3.CanonN (tag jr pr b (inLab en)) =
      true := by
    apply Tile.Construction.Passes.Tdn.StationOrient.face_canon jr pr b en hen en.ind
    simp only [relabel, hin, Option.map_some]
  change (en.t en.ind).map (Tile.Construction.Passes.Tdn.StructJ.spellN jr pr b) =
    some (Tile.Construction.Passes.Tdn.Core.lo j p 3) at face
  rw [hin, Option.map_some, Option.some.injEq] at face
  have labels : spellG (tag jr pr b (inLab en)) =
      spellG (GLab.rdr j p (.lo false 3)) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]
    exact face
  have same := Tile.Construction.Probe.SpellFaithful3.spellN_inj
    (tag jr pr b (inLab en)) (GLab.rdr j p (.lo false 3))
    canonical rfl labels
  have receiver := (recv_in jr pr b (allShapesN pr b) en hen).1
  rw [same] at receiver
  change some (relabel (tag j p false) (readerTileL false .lu)) =
    some (relabel (tag jr pr b) en.t) at receiver
  rw [Tile.Construction.Passes.Tdn.StationOrient.strTile_eq]
  exact (congrArg (relabel spellG) (Option.some.inj receiver).symm).trans
    (firstLO3_spell j p)

/-- Reuse the checked constructor-head parser; no new head table.
A shallow route spelling has the LO3 head only at launch. -/
theorem route_spell_eq_lo_launch (jr : Pass) (pr : Bool) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) (j : Pass) (p : Bool)
    (equal : Tile.Construction.Passes.Tdn.RouteJ.spellT jr pr l =
        Tile.Construction.Passes.Tdn.Core.lo j p 3) :
    l = .launch := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag jr pr l hl
  obtain ⟨s, hs⟩ := Tile.Construction.Probe.SpellFaithful3.spellG_head (GLab.rdr j p (.lo false 3))
  have target : (Tile.Construction.Passes.Tdn.Core.lo j p 3).toList =
      Tile.Construction.Passes.Delay.SpellFaithful2.tagsT[10]'(by decide) ++
        ("north17[base,lo[".toList ++ s) := by
    change (Tile.Construction.Passes.Tdn.Core.lo j p 3).toList =
      "c43-r1-north[north17[base,lo[".toList ++ s at hs
    have headSplit : "c43-r1-north[north17[base,lo[".toList =
        Tile.Construction.Passes.Delay.SpellFaithful2.tagsT[10]'(by decide) ++
          "north17[base,lo[".toList := by decide
    rw [headSplit, List.append_assoc] at hs
    exact hs
  have code : Tile.Construction.Passes.Delay.SpellFaithful2.codeT l = 10 :=
    Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
        Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
      (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hl) (by decide)
      (hr.symm.trans ((congrArg String.toList equal).trans target))
  cases l <;> first | rfl | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeT]
                              at code; omega)

/-- Independent source and query frames are reconciled by the actual face. -/
theorem component_lo3 (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (j : Pass) (p : Bool) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t zm =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    Tile.Construction.Frames.Frozen.tile f' t = Tile.Construction.Frames.Frozen.tile f
        (firstLO3 j p) := by
  have query := lo3_receiving j p
  have actualFace : Tile.Construction.Frames.Frozen.tile f' t
      (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p
          3)) := by
    simpa only [lo3_rot_zm] using face
  have alternatives :
      (∃ jr pr b en, en ∈ entsN pr b ∧ t = strTile jr pr b en) ∨
      (∃ jr pr en, en ∈ actualE ∧ t = Tile.Construction.Passes.Tdn.RouteOrient.rTile jr pr en) := by
    rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inl hg)))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with ⟨jr, pr, b, en, hen, rfl⟩ | ⟨jr, pr, en, hen, rfl⟩
  · obtain ⟨frames, _, incoming⟩ := input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdn.StationOrient.station_oriented jr pr b en hen))
      _ _ query f f' actualFace
    subst f'
    exact congrArg (Tile.Construction.Frames.Frozen.tile f)
      (station_lo3_same jr pr b en hen j p incoming)
  · obtain ⟨_, _, incoming⟩ := input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdn.RouteOrient.route_oriented jr pr en (actual_all en hen)))
      _ _ query f f' actualFace
    change (en.t en.ind).map (Tile.Construction.Passes.Tdn.RouteJ.spellT jr pr) =
      some (Tile.Construction.Passes.Tdn.Core.lo j p 3) at incoming
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en (actual_all en hen)).1,
      Option.map_some, Option.some.injEq] at incoming
    exact (actual_not_launch en hen
      (route_spell_eq_lo_launch jr pr (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)
        (actual_receiving_domain en hen).1 j p incoming)).elim

theorem firstLO3_owned (j : Pass) (p : Bool) :
    firstLO3 j p ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨en, head, _, tile⟩ := (allShapesN p false).head
  rw [List.head?_eq_getElem?] at head
  obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp head
  have hen : en ∈ entsN p false := chosen ▸ List.getElem_mem bound
  have own := Tile.Construction.Family.InstalledTdn.tdn_context_mem j p false en hen
  rw [tile, firstLO3_spell] at own
  exact own

theorem firstLO3_mem_star (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  simpa only [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq] using
    Tile.Construction.Intake.DeliveryPrefixStock.tdn_mem_star f _ (firstLO3_owned j p)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

private theorem inOK_not_reset (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b : Bool)
    (en : Ent)
    (ok : Tile.Construction.Passes.Lift.Lift1J.inOK p b en = true) : inLab en ≠ LL.reset := by
  intro reset
  simp only [Tile.Construction.Passes.Lift.Lift1J.inOK, reset,
      Tile.Construction.Passes.Lift.Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at ok
  cases ok

/-- Markers are established on actual assigned inputs. Real station
reset and route launch outputs remain in the original source. -/
theorem trv_input_hasV (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    ∃ i, Tile.Construction.Travel.TrvComponentOrient.Oriented t i ∧
      ∀ L, t i = some L → 'V' ∈ L.toList := by
  rcases Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases t ht with
      ⟨p, s, b, en, hen, rfl⟩ | ⟨p, k, r, rfl⟩ | ⟨p, k, rfl⟩
  · refine ⟨en.ind, Tile.Construction.Travel.TrvComponentOrient.station_oriented p s b en hen, ?_⟩
    intro L face
    have shape := (Tile.Construction.Travel.J.allShapesT p b
        (Tile.Construction.Travel.TrvControl.written s b)).ent en hen
    have input := Tile.Construction.Travel.J.inFace_some shape.1
    have canonical := Tile.Construction.Travel.TrvStationOrient.face_canon p s b en hen en.ind
      (Tile.Construction.Travel.J.tag p s b (inLab en))
      (by simp only [relabel, input, Option.map_some])
    rw [Tile.Construction.Travel.TrvStationOrient.strTile_eq] at face
    simp only [relabel, input, Option.map_some, Option.some.injEq] at face
    subst L
    rcases Tile.Construction.Travel.TrvLabelDir.station_class _ canonical with
        ⟨g, label⟩ | ⟨p', s', g, label⟩ | ⟨_, p', s', label⟩
    · rw [label]
      exact Tile.Construction.Family.FReceivingCompat.trv_north_hasV g
    · rw [label]
      exact Tile.Construction.Family.FReceivingCompat.trv_guide_hasV p' s' g
    · have tagged : Tile.Construction.Travel.J.tag p s b (inLab en) =
          Tile.Construction.Travel.J.GLab.rdr p' s' LL.reset :=
        Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
            Tile.Construction.Family.FStationCodebook.trvName
          Tile.Construction.Family.FStationCodebook.trvFinal _ _ canonical rfl label
      have notReset := inOK_not_reset p b en shape.1
      cases port : inLab en <;> simp_all [Tile.Construction.Travel.J.tag,
          Tile.Construction.Travel.J.tag']
  · refine ⟨Tile.Construction.Travel.TrvComponentOrient.inR r,
      Tile.Construction.Travel.TrvComponentOrient.role_oriented p k r, ?_⟩
    intro L face
    rw [Tile.Construction.Travel.TrvComponentOrient.role_in, Option.some.injEq] at face
    subst L
    have notLaunch : Tile.Construction.Travel.TrvComponentOrient.inPort r ≠
        Tile.Construction.Family.SelectKeyedRoute.Port.launch := by
      intro launch
      have original := Tile.Construction.Travel.TrvComponentOrient.recvR_of_inPort r
      rw [launch] at original
      cases original
    obtain ⟨base, keyed⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k _ notLaunch
    rw [keyed]
    exact Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k base
  · refine ⟨ym, Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k, ?_⟩
    intro L face
    rw [Tile.Construction.Travel.TrvComponentOrient.tail0_ym, Option.some.injEq] at face
    subst L
    dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
    simp only [String.toList_append, List.mem_append,
      Tile.Construction.Family.FReceivingCompat.trv_key_hasV, or_true, true_or]

theorem lift1_input_hasL (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    ∃ i, Tile.Construction.Family.FOrientCore.OrientedBy
        Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL t i ∧
      ∀ L, t i = some L → 'L' ∈ L.toList := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with station | route
  · obtain ⟨p, s, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases t station
    refine ⟨en.ind, Tile.Construction.Passes.Lift.Lft1ComponentOrient.station_oriented p s b en hen,
        ?_⟩
    intro L face
    have shape := (Tile.Construction.Passes.Lift.Lift1J.allShapes p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b)).ent en hen
    have input := Tile.Construction.Passes.Lift.Lift1J.inFace_some shape.1
    have canonical := Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen en.ind
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b (inLab en))
      (by simp only [relabel, input, Option.map_some])
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at face
    simp only [relabel, input, Option.map_some, Option.some.injEq] at face
    subst L
    rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker _ canonical with
        marker | ⟨_, p', s', label⟩
    · exact marker
    · have tagged : Tile.Construction.Passes.Lift.Lift1J.tag p s b (inLab en) =
          Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p' s' LL.reset :=
        Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
            Tile.Construction.Family.FStationCodebook.liftName
          Tile.Construction.Family.FStationCodebook.liftFinal _ _ canonical rfl label
      have notReset := inOK_not_reset p b en shape.1
      cases port : inLab en <;> simp_all [Tile.Construction.Passes.Lift.Lift1J.tag,
          Tile.Construction.Passes.Lift.Lift1J.tag']
  · obtain ⟨p, k, en, hen, rfl⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.mem_route_cases t
      route
    refine ⟨en.ind, Tile.Construction.Passes.Lift.Lft1ComponentOrient.route_oriented p k en hen, ?_⟩
    intro L face
    change (en.t en.ind).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) = some L at face
    obtain ⟨l, input, rfl⟩ := Option.map_eq_some_iff.mp face
    exact Tile.Construction.Family.FReceivingCompat.lft_route_hasL p k l
      (Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen en.ind l input)

/-- The route and LO3 specializations construct their RecvTdn witness
internally; this source-level helper retains the receiving direction. -/
theorem trv_tdn_query_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (L : String) (d : Direction 3)
    (source : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f d) ≠
      some (Tile.Construction.Frames.Frozen.label f L) := by
  intro face
  obtain ⟨i, oriented, marker⟩ := trv_input_hasV t ht
  obtain ⟨_, _, actual⟩ :=
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.input_from_query
      Tile.Construction.Family.FReceivingCompat.functional
          Tile.Construction.Family.FReceivingCompat.safe
      (Tile.Construction.Family.FReceivingCompat.trv_mono oriented)
      L d (Or.inr (Or.inr source)) f f' face
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids source).2 (marker L actual)

theorem lift1_tdn_query_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock)
    (L : String) (d : Direction 3)
    (source : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f d) ≠
      some (Tile.Construction.Frames.Frozen.label f L) := by
  intro face
  obtain ⟨i, oriented, marker⟩ := lift1_input_hasL t ht
  obtain ⟨_, _, actual⟩ :=
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.input_from_query
      Tile.Construction.Family.FReceivingCompat.functional
          Tile.Construction.Family.FReceivingCompat.safe
      (Tile.Construction.Family.FReceivingCompat.lft_mono oriented)
      L d (Or.inr (Or.inr source)) f f' face
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids source).1 (marker L actual)


/-- The copy serializer adds its original mode marker after replacement. -/
private theorem copySpell_tilde (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (s : String) :
    '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s).toList := by
  have marker : '~' ∈ ("~" : String).toList := by decide
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr marker)

private theorem shear_preserves_char (c : Char) (s : String) (k : Nat)
    (h : c ∈ s.toList) :
    c ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem private_copy_tilde (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
        (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
        (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (valid : Tile.Construction.Passes.Delay.SpellFaithful2.privBase l = true) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellW
      (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
          Tile.Construction.Passes.Lift.Lift1J.baseL p s b) l).toList := by
  cases l <;>
    simp only [Tile.Construction.Passes.Delay.SpellFaithful2.privBase, Bool.false_eq_true]
        at valid <;>
    exact copySpell_tilde j mu _

private theorem copy_station_tilde (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
        (g : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (canonical : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu g).toList := by
  cases g with
  | rdr p s l => exact copySpell_tilde j mu _
  | prv p s b l =>
      cases l with
      | shear inner k =>
          apply shear_preserves_char
          exact private_copy_tilde j mu p s b inner canonical
      | _ =>
          first
          | exact copySpell_tilde j mu _
          | exact False.elim (by
              simpa only [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
                Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
                    Bool.false_eq_true] using canonical)

private theorem copy_launch_marker (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu).toList ∨
      'V' ∈ (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu).toList := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split_ifs
  · left
    have marker : '~' ∈ ("~" : String).toList := by decide
    dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    simp only [String.toList_append, List.mem_append]
    exact Or.inl (Or.inr marker)
  all_goals
    exact Or.inr (Tile.Construction.Family.FReceivingCompat.trv_north_hasV _)

private theorem copy_route_base_marker (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (ordinary : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList ∨
      'V' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  cases l with
  | launch => exact copy_launch_marker p j mu
  | shear inner k => exact ordinary.elim
  | missing => exact ordinary.elim
  | _ => exact Or.inl (copySpell_tilde j mu _)

private theorem copy_route_marker (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList ∨
      'V' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  cases l with
  | shear inner k =>
      rcases copy_route_base_marker p j mu inner shallow with ht | hv
      · exact Or.inl (shear_preserves_char '~' _ k ht)
      · exact Or.inr (shear_preserves_char 'V' _ k hv)
  | missing => exact shallow.elim
  | _ => exact copy_route_base_marker p j mu _ trivial

private theorem recvCopy_marker {l : String} {d : Direction 3}
    (source : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvCopy l d) :
    '~' ∈ l.toList ∨ 'V' ∈ l.toList := by
  rcases source with ⟨p, j, mu, b, g, hg, rfl, _⟩ |
      ⟨p, j, mu, a, ha, rfl, _⟩
  · exact Or.inl (copy_station_tilde j mu g
      (Tile.Construction.Passes.Lift.LftCopyGrammar.StationFace_canon hg))
  · exact copy_route_marker p j mu a
      (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow ha)

/-- Actual COPY faces remain disjoint from TDN. The real final TRAVEL
launch is retained by the second marker alternative. -/
theorem copy_ne_tdn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock)
    (l : String) (d : Direction 3)
    (query : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d)
    (f f' : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f' t e ≠ some
        (Tile.Construction.Frames.Frozen.label f l) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.copyFamily_oriented t ht
  obtain ⟨input, received⟩ :=
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.received_face oriented _ a ha
  obtain ⟨_, equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_safe a input received)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe l d query) labels
  subst a
  rcases recvCopy_marker received with tilde | markerV
  · exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde query tilde
  · exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids query).2 markerV

/-- Every actual TDM face carries its checked marker, including nextLaunch. -/
theorem tdm_ne_tdn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock)
    (l : String) (d : Direction 3)
    (query : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d)
    (f f' : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f' t e ≠ some
        (Tile.Construction.Frames.Frozen.label f l) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  obtain ⟨input, received⟩ :=
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.received_face oriented _ a ha
  obtain ⟨_, equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe a input received)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe l d query) labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde query
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde received)


private theorem native_face_receiving (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) :
    ∃ d, Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d := by
  obtain ⟨d, oriented, _⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  by_cases same : e = d
  · subst e
    exact ⟨_, oriented.1 l hl⟩
  · exact ⟨_, oriented.2 e l hl same⟩

private theorem avoid_frame (c : Char) (hat : c ≠ '@') (hF : c ≠ 'F')
    (hdigit : c.isDigit ≠ true) (s : String) (hs : c ∉ s.toList) (f : Fin 4) :
    c ∉ (Tile.Construction.Frames.Frozen.label f s).toList := by
  have digits : c ∉ (toString f.val).toList := by
    intro h
    exact hdigit (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val c
        (by simpa using h))
  have tag : c ∉ ("@F" : String).toList := by
    intro h
    have chars : ("@F" : String).toList = ['@', 'F'] := rfl
    rw [chars] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim hat hF
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨hs, tag, digits⟩

private theorem boundary_plain (g : Tile.Construction.Passes.Delay.Core.Label)
    (hg : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4))) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g f =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          f := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered, hg,
    Tile.Construction.Family.FrameAction.standard_rotLabel]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4) + f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

/-- Normalize every actual DELAY boundary constructor. The genuine gate
keeps its intrinsic frame-one tag; no nongate premise is introduced. -/
theorem dly_boundary_ne_native (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (g : Tile.Construction.Passes.Delay.Core.Label) (j f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
        Tile.Construction.Frames.Frozen.label f l := by
  obtain ⟨d, hd⟩ := native_face_receiving t ht e l hl
  have noTilde := avoid_frame '~' (by decide) (by decide) (by decide)
    l (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde hd) f
  have noL := avoid_frame 'L' (by decide) (by decide) (by decide)
    l (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids hd).1 f
  have tilde : '~' ∈ ("~" : String).toList := by decide
  have bracketTilde : '~' ∈ ("]~" : String).toList := by decide
  have withTilde (a : Tile.Construction.Passes.Delay.Core.Label)
      (plain : Tile.Construction.Family.F0DelayTagged.taggedSpell a =
        (Tile.Construction.Passes.Delay.Spelling.spell a, (0 : Fin 4)))
      (present : '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell a).toList) :
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j ≠
          Tile.Construction.Frames.Frozen.label f l := by
    intro equal
    apply noTilde
    rw [← equal, boundary_plain a plain j, Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append]
    exact List.mem_append_left _ present
  cases g with
  | route mu p key port =>
      simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
        Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart t ht e l hl
          (.route mu p key port) (by trivial) j f
  | west w =>
      simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
        Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart t ht e l hl
          (.west w) (by trivial) j f
  | gate mu p =>
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
      simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
        (Tile.Construction.Passes.Delay.DepositCatalogSources.head_separated l
          (Tile.Construction.Passes.Delay.DepositTdnBoundary.component_stock_TS t ht e l hl)).2
            mu p ((1 : Fin 4) + j) f
  | excursion mu p state b =>
      intro equal
      apply noL
      rw [← equal, boundary_plain _ rfl j, Tile.Construction.Labels.SourceSpell.frame,
          Tile.Construction.Labels.SourceSpell.suffix,
        String.toList_append]
      exact List.mem_append_left _ (by
        change 'L' ∈ ("UNUSED-EXCURSION-LABEL" : String).toList
        decide)
  | north mu port =>
      apply withTilde _ rfl
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell]
      simp only [String.toList_append, List.mem_append]
      tauto
  | guide mu p state port =>
      apply withTilde _ rfl
      cases port <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
      all_goals simp only [String.toList_append, List.mem_append]
      all_goals tauto
  | resetStart mu p token =>
      apply withTilde _ rfl
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
      simp only [String.toList_append, List.mem_append]
      tauto

theorem dly_component_ne_native (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    u d ≠ some (Tile.Construction.Frames.Frozen.label f l) := by
  obtain ⟨source, owned, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j
      u).mp hu
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g, sourceFace, render⟩ := Option.map_eq_some_iff.mp equal
  exact dly_boundary_ne_native t ht e l hl g j f render

theorem native_input_frame (t : PhysicalTile 3 String) (e : Direction 3)
    (l : String) (hl : t e = some l) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f t (Tile.Construction.Travel.TrvStationOrient.rot f e) =
      some (Tile.Construction.Frames.Frozen.label f l) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply, hl,
      Option.map_some]

/-- An independently produced original source face discharges freshness. -/
theorem newTile_ne_native (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i d ≠
        some (Tile.Construction.Frames.Frozen.label f l) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i d _
      face with
    reset | ⟨n, fresh⟩ | ⟨out, boundaryLabel, finalPort, direction, boundary⟩
  · exact dly_boundary_ne_native t ht e l hl _ j f reset.2.2.symm
  · exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j
      (Tile.Construction.Frames.Frozen.tile f t) (component_old t ht f)
      (Tile.Construction.Travel.TrvStationOrient.rot f e)
          (Tile.Construction.Frames.Frozen.label f l)
      (native_input_frame t e l hl f) fresh.symm
  · exact dly_boundary_ne_native t ht e l hl boundaryLabel j f boundary.symm

theorem N_ne_native (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    u d ≠ some (Tile.Construction.Frames.Frozen.label f l) := by
  obtain ⟨a, j, i, rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp hu
  exact newTile_ne_native a j i t ht e l hl d f



/-- Fold the five actual F summands while retaining the same physical u.
Both receiving-query evidence and the old-face factory are instantiated
by the two concrete specializations below. -/
private theorem f_tdn_source (frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Family.F0.family frame).stock)
    (l : String) (d : Direction 3)
    (query : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d)
    (source : PhysicalTile 3 String)
    (owned : source ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (sourceFace : source d = some l) (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      some (Tile.Construction.Frames.Frozen.label f l)) :
    ∃ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock,
      u = Tile.Construction.Frames.Frozen.tile frame t := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at hu
  simp only [Finset.mem_union] at hu
  rcases hu with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact (trv_tdn_query_ne t nativeMember l d query f frame face).elim
  · exact (dly_component_ne_native frame u ht source owned d l sourceFace
      (Tile.Construction.Travel.TrvStationOrient.rot f d) f face).elim
  · change u ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) frame).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union, Finset.mem_union] at nativeMember
    rcases nativeMember with lift1 | copy
    · exact (lift1_tdn_query_ne t lift1 l d query f frame face).elim
    · exact (copy_ne_tdn t copy l d query f frame
        (Tile.Construction.Travel.TrvStationOrient.rot f d) face).elim
  · change u ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) frame).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne_tdn t nativeMember l d query f frame
      (Tile.Construction.Travel.TrvStationOrient.rot f d) face).elim
  · change u ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) frame).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨t, nativeMember, rfl⟩

/-- Full receiving inverse for any original F-family generator.
This is an internal fold result, not the requested whole-star endpoint. -/
theorem f_route (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE)
    (f frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Family.F0.family frame).stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
        en) := by
  have query : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR
          en)) en.ind :=
    Or.inr ⟨j, p, en, actual_all en hen, rfl, rfl⟩
  obtain ⟨t, ht, rfl⟩ := f_tdn_source frame u hu _ en.ind query
    (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) (route_owned j p en hen)
    (route_native_input j p en hen) f face
  exact component_route t ht j p en hen f frame face

theorem f_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Family.F0.family frame).stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdm.North.tile2 zm (Tile.Construction.Passes.Tdn.Core.lo j p 3) xp
        (Tile.Construction.Passes.Tdn.Station.localLab j p "ln" [toString 0])) := by
  have actualFace : u (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p
          3)) := by
    simpa only [lo3_rot_zm] using face
  obtain ⟨t, ht, rfl⟩ := f_tdn_source frame u hu _ zm (lo3_receiving j p)
    (firstLO3 j p) (firstLO3_owned j p) rfl f actualFace
  exact component_lo3 t ht j p f frame face

/-- The concrete route factory supplies every internal source witness. -/
theorem N_route_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) :
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) :=
  N_ne_native u hu (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) (route_owned j p en hen)
    en.ind _ (route_native_input j p en hen) (Tile.Construction.Travel.TrvStationOrient.rot f
        en.ind) f

theorem N_lo3_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) :
    u zm ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3)) :=
  N_ne_native u hu (firstLO3 j p) (firstLO3_owned j p) zm _ rfl zm f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

private theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

/-- The actual last key Q6SER-land is retained. Earlier keys begin TDN;
neither key is the original P5 terminal token. -/
private theorem seam_reset_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (spellT j p LR.resetStart) := by
  by_cases ordinary : j.val < 11
  · have apart := seam_ne_prefixed side q
      ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Tdn.Core.parityName p ++ "," ++ "TDN")
      (toString (j.val + 1) ++ "]") f (by
          cases
              p <;> simp only [Tile.Construction.Passes.Tdn.Core.parityName,
                      ↓reduceIte] <;> decide +kernel)
    change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
        Tile.Construction.Frames.Frozen.label f
      ((("c43-r1-reset-start[" ++ Tile.Construction.Passes.Tdn.Core.parityName p ++ ",") ++
        Tile.Construction.Passes.Tdn.Core.keyName j) ++ "]")
    rw [Tile.Construction.Passes.Tdn.Core.keyName, if_pos ordinary]
    rw [← @String.append_assoc ("c43-r1-reset-start[" ++
        Tile.Construction.Passes.Tdn.Core.parityName p ++ ",")
      "TDN" (toString (j.val+1))]
    rw [@String.append_assoc ("c43-r1-reset-start[" ++
        Tile.Construction.Passes.Tdn.Core.parityName p ++ "," ++ "TDN")
      (toString (j.val+1)) "]"]
    exact apart
  · have apart := seam_ne_prefixed side q
      ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Tdn.Core.parityName p ++ "," ++
          "Q6SER-land")
      "]" f (by cases p <;> simp only [Tile.Construction.Passes.Tdn.Core.parityName,
                              ↓reduceIte] <;> decide +kernel)
    change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
        Tile.Construction.Frames.Frozen.label f
      ((("c43-r1-reset-start[" ++ Tile.Construction.Passes.Tdn.Core.parityName p ++ ",") ++
        Tile.Construction.Passes.Tdn.Core.keyName j) ++ "]")
    rw [Tile.Construction.Passes.Tdn.Core.keyName, if_neg ordinary]
    exact apart

private theorem seam_nonreset_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (l : LR) (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (notReset : l ≠ LR.resetStart) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (spellT j p l) := by
  intro equal
  let head : String := String.ofList
    (Tile.Construction.Passes.Delay.SpellFaithful2.tagsT[Tile.Construction.Passes.Delay.SpellFaithful2.codeT l]'(Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt shallow))
  have apart : ∀ s ∈ seamStems, Sep s [head] := by
    dsimp only [head]
    cases l <;> first
      | exact (notReset rfl).elim
      | exact (shallow : False).elim
      | (simp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeT,
          Tile.Construction.Passes.Delay.SpellFaithful2.tagsT,
          List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  obtain ⟨tail, spelling⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p l shallow
  have start : HeadIn [head] (spellT j p l) := by
    refine ⟨head, by simp, ?_⟩
    dsimp only [head]
    rw [String.toList_ofList, spelling]
    exact List.prefix_append _ _
  have incoming := start.append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (spellT j p l)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_route_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en)) := by
  by_cases reset : inLabR en = LR.resetStart
  · rw [reset]
    exact seam_reset_label_ne side q j p f
  · exact seam_nonreset_label_ne side q j p (inLabR en)
      (actual_receiving_domain en hen).1 reset f

private theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase
          raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3) := by
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)
open Tile.Construction.Family.OwnedCore

/-- Only original ordinary constructors are inspected. All pass, parity,
index and source-key fields remain symbolic. -/
private theorem route_ordinary_stem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    StemIn Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    simp only [← String.append_assoc, String.reduceAppend]
    repeat (first
      | exact StemIn.lit (by decide)
      | apply StemIn.append)

theorem route_ordinary_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    HeadIn Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          l)) :=
  (HeadIn.of_stemIn
    (route_ordinary_stem j p l ordinary notReset notLaunch)).append _

/-- Reuse the accepted catalogue fold. Q6E and Z10B stay separate. -/
theorem regular_nonF_ordinary_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l)) := by
  intro face
  exact Tile.Construction.Passes.Tdm.RouteRegistration.regular_route_free fam nonF notEven notZ
    u hu e _ face (route_ordinary_head j p l ordinary notReset notLaunch f)

end Tile.Construction.Passes.Tdn.RouteReceiving

#check @Tile.Construction.Passes.Tdn.RouteReceiving.actual_receiving_domain
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.actual_receiving_domain
#check @Tile.Construction.Passes.Tdn.RouteReceiving.route_actual
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.route_actual
#check @Tile.Construction.Passes.Tdn.RouteReceiving.route_owned
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.route_owned
#check @Tile.Construction.Passes.Tdn.RouteReceiving.route_same
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.route_same
#check @Tile.Construction.Passes.Tdn.RouteReceiving.component_route
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.component_route
#check @Tile.Construction.Passes.Tdn.RouteReceiving.station_lo3_same
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.station_lo3_same
#check @Tile.Construction.Passes.Tdn.RouteReceiving.component_lo3
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.component_lo3
#check @Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3_owned
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3_owned
#check Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3_mem_star
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3_mem_star
#check @Tile.Construction.Passes.Tdn.RouteReceiving.trv_tdn_query_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.trv_tdn_query_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.lift1_tdn_query_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.lift1_tdn_query_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.copy_ne_tdn
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.copy_ne_tdn
#check @Tile.Construction.Passes.Tdn.RouteReceiving.tdm_ne_tdn
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.tdm_ne_tdn
#check @Tile.Construction.Passes.Tdn.RouteReceiving.dly_boundary_ne_native
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.dly_boundary_ne_native
#check @Tile.Construction.Passes.Tdn.RouteReceiving.N_ne_native
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.N_ne_native
#check @Tile.Construction.Passes.Tdn.RouteReceiving.f_route
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.f_route
#check @Tile.Construction.Passes.Tdn.RouteReceiving.f_lo3
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.f_lo3
#check @Tile.Construction.Passes.Tdn.RouteReceiving.N_route_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.N_route_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.N_lo3_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.N_lo3_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.seam_route_label_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.seam_route_label_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.seam_lo3_label_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.seam_lo3_label_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.regular_nonF_ordinary_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.regular_nonF_ordinary_ne

namespace Tile.Construction.Passes.Tdn.RouteReceiving
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u zm = some (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
      u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q zm output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim
end Tile.Construction.Passes.Tdn.RouteReceiving
#check @Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3


/-!
CP62 complementary non-F route branches. Source-only extension of the exact
the source analysis candidate above, at the same 2e03d6067f6f31638651478071a1ea5a0f982d3c pin.
LEAN_UNCOMPILED. The Q6E reset receiving exclusion is intentionally NOT assumed
or declared. The last theorem reduces the original face to its exact source
generator equation. No whole-star/raw registration theorem is added.
-/
namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)


private def extraHeads : List String :=
  ["c43-r1-reset-start[e,TDN", "c43-r1-reset-start[o,TDN",
   "c43-r1-reset-start[e,Q6SER-land]", "c43-r1-reset-start[o,Q6SER-land]",
   "c43-r1-shear[tdn,"]

private def SepChars (P H : List (List Char)) : Prop :=
  ∀ p ∈ P, ∀ h ∈ H, ¬ p <+: h ∧ ¬ h <+: p
private instance (P H : List (List Char)) : Decidable (SepChars P H) := by
  unfold SepChars
  infer_instance
private theorem sep_chars_sound {P H : List String} {PC HC : List (List Char)}
    (hp : P.map String.toList = PC) (hh : H.map String.toList = HC)
    (sep : SepChars PC HC) : ∀ p ∈ P, Sep p H := by
  intro p hpm h hhm
  apply sep p.toList _ h.toList _
  · rw [← hp]; exact List.mem_map_of_mem hpm
  · rw [← hh]; exact List.mem_map_of_mem hhm

/-- Literal serializer-head comparison only; no stock/state enumeration. -/
elab "tdn_route_sep " p:term " against " h:term : tactic => do
  let listString := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``String)
  let ps ← Lean.Elab.Term.elabTerm p (some listString)
  let hs ← Lean.Elab.Term.elabTerm h (some listString)
  let rec chars (fuel : Nat) (xs : Lean.Expr) : Lean.Meta.MetaM (List (List Char)) := do
    match fuel with
    | 0 => throwError "literal source-head traversal bound"
    | fuel+1 =>
      let xs ← Lean.Meta.whnf xs
      if xs.isAppOf ``List.nil then return []
      unless xs.isAppOfArity ``List.cons 3 do throwError "expected literal head list"
      let args := xs.getAppArgs
      let lit ← Lean.Meta.whnf args[1]!
      let some value := Lean.Meta.getStringValue? lit
        | throwError "expected original literal head, got {lit}"
      return value.toList :: (← chars fuel args[2]!)
  let pc := Lean.toExpr (← chars 128 ps)
  let hc := Lean.toExpr (← chars 128 hs)
  let proof ← Lean.Meta.mkDecideProof (Lean.mkApp2 (Lean.mkConst ``SepChars) pc hc)
  let bound := Lean.mkApp7 (Lean.mkConst ``sep_chars_sound) ps hs pc hc
    (← Lean.Meta.mkEqRefl pc) (← Lean.Meta.mkEqRefl hc) proof
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign bound
  Lean.Elab.Tactic.replaceMainGoal []

private theorem reset_head (j : Pass) (p : Bool) (f : Fin 4) :
    HeadIn extraHeads (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  unfold Tile.Construction.Passes.Tdn.Core.resetStart Tile.Construction.Passes.Tdn.Core.keyName
  split <;> cases p <;>
    simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
  all_goals repeat (first | exact StemIn.lit (by decide) | apply StemIn.append)

private theorem shear_head (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn extraHeads (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  repeat (first | exact StemIn.lit (by decide) | apply StemIn.append)

private def Away (a : String) : Prop := ∃ pre rest, Sep pre extraHeads ∧ a = pre ++ rest
private theorem Away.literal {a : String} (h : Sep a extraHeads) : Away a :=
  ⟨a,"",h,(String.append_empty).symm⟩
private theorem Away.append {a : String} (h : Away a) (x : String) : Away (a ++ x) := by
  obtain ⟨pre,rest,hp,rfl⟩ := h
  exact ⟨pre,rest ++ x,hp,String.append_assoc⟩
private theorem Away.outside {a : String} (h : Away a) : ¬ HeadIn extraHeads a := by
  obtain ⟨pre,rest,hp,rfl⟩ := h
  exact not_headIn_of_sep hp
private theorem Away.of_head {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h extraHeads) (source : HeadIn H a) : Away a := by
  obtain ⟨pre,hp,tail,htail⟩ := source
  exact ⟨pre,String.ofList tail,sep pre hp,
    by apply String.toList_injective; simpa using htail.symm⟩
private theorem Away.of_stem {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h extraHeads) (source : StemIn H a) : Away a :=
  Away.of_head sep (HeadIn.of_stemIn source)

macro "tdn_route_away" : tactic =>
  `(tactic| repeat (first | exact Away.literal (by decide) | apply Away.append))

private theorem z10_core_extra (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a) : Away a := by
  rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,source,hs,rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact Away.of_head
      (by tdn_route_sep Tile.Construction.Family.OwnedFrameZero.oddHeads against extraHeads)
      (Tile.Construction.Family.OwnedPresent.oddPresents s b q source hs e g hg)
  · obtain ⟨r,rfl,_⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,face⟩)
    rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e a face with
      ⟨m,rfl⟩ | rfl | rfl
    · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; tdn_route_away
    · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]; tdn_route_away
    · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]; tdn_route_away
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    cases port <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                    Tile.Construction.Prefix.Return.lab] <;>
      tdn_route_away
  · obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    cases port with
    | launch =>
      exact Away.of_head
        (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against extraHeads)
        (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn _)
    | _ =>
      dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
        Tile.Construction.Prefix.WorkingReset.resetEntry,
            Tile.Construction.Prefix.WorkingReset.returnExit]
      tdn_route_away
  · exact Away.of_head (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against
                              extraHeads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn t ht e a face)
  · exact Away.of_head (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against
                              extraHeads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn t ht e a face)

private theorem z10_extra_free (jf : Fin 4) :
    Free (HeadIn extraHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.z10b jf)) := by
  intro t ht e a face incoming
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨base,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound
      jf i e a face
  have away : Away base := by
    rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Away.of_stem (by tdn_route_sep Tile.Construction.Prefix.EvenStationForeign.SDe against
                                extraHeads)
        (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
            (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact Away.of_stem (by tdn_route_sep Tile.Construction.Prefix.EvenStationForeign.SDe against
                                extraHeads)
        (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
            (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact z10_core_extra _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi
  have framed : HeadIn extraHeads (Tile.Construction.Frames.Frozen.label jf base) := by
    rw [render]
    exact incoming
  exact (away.append (Tile.Construction.Frames.Frozen.suffix jf)).outside framed

private theorem regular_extra_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k) (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k) :
    Free (HeadIn extraHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by decide)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by decide)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by decide)
  | seed =>
    exact free_of_stemGrammar seed_grammar
      (by tdn_route_sep seedStems against extraHeads)

theorem z10b_reset_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  intro face
  exact z10_extra_free jf u hu e _ face (reset_head j p f)

theorem z10b_shear_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  intro face
  exact z10_extra_free jf u hu e _ face (shear_head j p l k f)

private theorem key_avoids (c : Char) (hc : c = ']' ∨ c = 'e') (j : Pass) :
    c ∉ (Tile.Construction.Passes.Tdn.Core.keyName j).toList := by
  have literalTDN : c ∉ ("TDN" : String).toList := by rcases hc with rfl | rfl <;> decide
  have literalLand : c ∉ ("Q6SER-land" : String).toList := by rcases hc with rfl | rfl <;> decide
  have nondigit : c.isDigit ≠ true := by rcases hc with rfl | rfl <;> decide
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · rw [String.toList_append]
    intro member
    rcases List.mem_append.mp member with member | member
    · exact literalTDN member
    · exact nondigit (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit (j.val+1) c
        (by simpa using member))
  · exact literalLand

private theorem key_length (j : Pass) : 2 ≤ (Tile.Construction.Passes.Tdn.Core.keyName
    j).toList.length := by
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · rw [String.toList_append,List.length_append]
    have h : ("TDN" : String).toList.length = 3 := by decide
    rw [h]
    omega
  · decide

private theorem ordinary_keyed (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    ∃ base, spellT j p l = base ++ Tile.Construction.Passes.Tdn.Core.keyName j := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellT,Tile.Construction.Passes.Tdn.Route.tailEdge,
        Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart,Tile.Construction.Passes.Tdn.Route.lowerEdge,
          Tile.Construction.Passes.Tdn.Route.westIn,
      Tile.Construction.Passes.Tdn.Route.westEdge,Tile.Construction.Passes.Tdn.Route.westArrive,
          Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge,Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed]
    exact ⟨_,rfl⟩

private theorem ordinary_closed_ne {a : String} (closed :
    Tile.Construction.Prefix.EvenSourceLabels.Closed a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  intro equal
  have sourceSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe a := Or.inl closed
  have querySafe := Tile.Construction.Passes.Tdn.ComponentOrient.route_fs j p l
    (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear ordinary)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  have nonempty : (Tile.Construction.Passes.Tdn.Core.keyName j).toList ≠ [] := by
    intro empty
    have length := key_length j
    rw [empty] at length
    simp only [List.length_nil] at length
    omega
  unfold Tile.Construction.Prefix.EvenSourceLabels.Closed at closed
  rw [same,form,String.toList_append,List.getLast?_append_of_ne_nil _ nonempty] at closed
  exact key_avoids ']' (Or.inl rfl) j (List.mem_of_getLast? closed)

private theorem ordinary_side0_ne (a : String)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf (a ++ "#side0") ≠
        Tile.Construction.Frames.Frozen.label f (spellT j p l) := by
  intro equal
  have sourceSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe (a ++ "#side0") :=
    Tile.Construction.Travel.TrvComponentOrient.fs_append a "#side0" (by decide) (by decide)
  have querySafe := Tile.Construction.Passes.Tdn.ComponentOrient.route_fs j p l
    (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear ordinary)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  rw [form] at same
  have sourceSecond : (a ++ "#side0").toList.reverse[1]? = some 'e' := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by decide : 1 < ("#side0" : String).toList.reverse.length)] <;>
      decide
  have querySecond : (base ++ Tile.Construction.Passes.Tdn.Core.keyName j).toList.reverse[1]? =
      (Tile.Construction.Passes.Tdn.Core.keyName j).toList.reverse[1]? := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by rw [List.length_reverse]; have := key_length j; omega)]
  have second := congrArg (fun s : String => s.toList.reverse[1]?) same
  rw [sourceSecond,querySecond] at second
  exact key_avoids 'e' (Or.inr rfl) j
    (List.mem_reverse.mp (List.mem_of_getElem? second.symm))

theorem q6e_ordinary_ne (jf : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index) (e : Direction 3)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  intro equal
  obtain ⟨t,ht,d,a,face,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face jf i e _
      equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed t ht d a face with closed | ⟨b,rfl⟩
  · exact ordinary_closed_ne closed j p l ordinary notReset notLaunch jf f render.symm
  · exact ordinary_side0_ne b j p l ordinary notReset notLaunch jf f render.symm

private theorem ordinary_stem_ne {P : List String} {a : String}
    (sep : ∀ h ∈ P, Sep h Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads)
    (source : StemIn P a) (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch)
    (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  intro equal
  have incoming := route_ordinary_head j p l ordinary notReset notLaunch f
  rw [← equal] at incoming
  exact not_headIn_of_stemIn sep (source.append (Tile.Construction.Frames.Frozen.suffix jf))
      incoming

open Tile.Construction.Prefix.EvenSourceLabels in
private theorem q6_closed (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

open Tile.Construction.Prefix.EvenSourceLabels in
private theorem seal_closed (port : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.SealLN.spell
        port) := by
  cases port with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

private theorem z10_core_ordinary_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,source,hs,rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (q6_closed g) j p l ordinary notReset notLaunch jf f
  · obtain ⟨r,rfl,_⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,face⟩)
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.wr_stem r e a face) j p l ordinary notReset
          notLaunch jf f
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.return_stem port) j p l ordinary notReset
          notLaunch jf f
  · obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (seal_closed port) j p l ordinary notReset notLaunch jf f
  · rcases Tile.Construction.Prefix.EvenSourceLabels.probeStation_shape t ht e a face with shaped | ⟨base,_,rfl⟩
    · exact ordinary_closed_ne shaped.2 j p l ordinary notReset notLaunch jf f
    · exact ordinary_side0_ne base j p l ordinary notReset notLaunch jf f
  · exact ordinary_closed_ne (Tile.Construction.Prefix.EvenSourceLabels.reset_shaped t ht e a
      face).2
      j p l ordinary notReset notLaunch jf f

theorem z10b_ordinary_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  obtain ⟨a,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound jf
      i e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by stem_sep)
      (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by stem_sep)
      (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact z10_core_ordinary_ne _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi
      j p l ordinary notReset notLaunch jf f render

theorem nonF_ordinary_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ k, fam ≠ .f k)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact q6e_ordinary_ne jf i e j p l ordinary notReset notLaunch f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_ordinary_ne jf u hu e j p l ordinary notReset notLaunch f
  exact regular_nonF_ordinary_ne fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e j p l ordinary notReset notLaunch f

theorem q6e_shear_ne (jf : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  intro equal
  obtain ⟨head,member,tail,shape⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem jf i e _
      equal
  have all : ∀ h ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
      Sep (String.ofList h) ["c43-r1-shear[tdn,"] := by decide
  have incoming : HeadIn ["c43-r1-shear[tdn,"]
      (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
    apply HeadIn.append
    apply HeadIn.of_stemIn
    dsimp only [spellT,Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat (first | (closed_goal; exact StemIn.lit (by decide)) | apply StemIn.append)
  exact not_headIn_of_sep (all head member) (by rw [← shape]; exact incoming)

theorem nonF_shear_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact q6e_shear_ne jf i e j p l k f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_shear_ne jf u hu e j p l k f
  intro face
  exact regular_extra_free fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (shear_head j p l k f)

private theorem nonQ6E_reset_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ jf, fam ≠ .f jf) (notEven : ∀ jf, fam ≠ .q6e jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_reset_ne jf u hu e j p f
  intro face
  exact regular_extra_free fam nonF notEven (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (reset_head j p f)

/-- Actual original receiving entry, all nonreset branches. -/
theorem nonF_nonreset_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en))) := by
  by_cases ordinary : NotShear (inLabR en)
  · exact nonF_ordinary_ne fam nonF u hu _ j p (inLabR en)
      ordinary notReset (actual_not_launch en hen) f
  cases label : inLabR en with
  | shear l k =>
    simpa only [label] using nonF_shear_ne fam nonF u hu
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) j p l k f
  | missing =>
    have impossible : False := by
      simpa only [label,Shallow] using (actual_receiving_domain en hen).1
    exact impossible.elim
  | _ => exact (ordinary (by simp only [label,NotShear])).elim

/-- Complete complementary reduction. The surviving equation is literally the
DS-owned sourceFamily reset query, with its original same-u generator witness.
No missing result is assumed and no whole-stock exclusion is claimed. -/
theorem nonF_route_residual (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en)))) :
    ∃ jf : Fin 4, fam = .q6e jf ∧ inLabR en = .resetStart ∧ en.ind = ym ∧
      ∃ i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index,
        u = (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i ∧
        (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i
            (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
          some
              (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.resetStart
              j p)) := by
  by_cases reset : inLabR en = .resetStart
  · have entry := Tile.Construction.Passes.Tdm.RouteRegistration.reset_entry_eq en hen reset
    have direction : en.ind = ym := by rw [entry] <;> rfl
    have resetFace : u (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
        some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.resetStart
            j p)) := by
      simpa only [direction,reset,spellT] using face
    by_cases even : ∃ jf, fam = .q6e jf
    · obtain ⟨jf,rfl⟩ := even
      change u ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).stock at hu
      obtain ⟨i,source⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
      refine ⟨jf,rfl,reset,direction,i,source.symm,?_⟩
      rw [source]
      exact resetFace
    · exact (nonQ6E_reset_ne fam nonF (by intro jf h; exact even ⟨jf,h⟩)
        u hu (Tile.Construction.Travel.TrvStationOrient.rot f ym) j p f resetFace).elim
  · exact (nonF_nonreset_ne fam nonF u hu j p en hen reset f face).elim

#check z10b_reset_ne
#check z10b_shear_ne
#check q6e_ordinary_ne
#check z10b_ordinary_ne
#check nonF_ordinary_ne
#check q6e_shear_ne
#check nonF_shear_ne
#check nonF_nonreset_ne
#check nonF_route_residual
#print axioms z10b_reset_ne
#print axioms z10b_shear_ne
#print axioms q6e_ordinary_ne
#print axioms z10b_ordinary_ne
#print axioms nonF_ordinary_ne
#print axioms q6e_shear_ne
#print axioms nonF_shear_ne
#print axioms nonF_nonreset_ne
#print axioms nonF_route_residual

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- The remaining catalogue reset equation is exactly the checked original
Q6E source-generator receiving exclusion. No caller residual is required. -/
theorem nonF_route_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
        (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) (f : Fin 4) :
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
  intro face
  obtain ⟨jf,_,_,_,i,_,reset⟩ :=
    CatalogueComplement.nonF_route_residual fam nonF u hu j p en hen f face
  exact Tile.Construction.Prefix.EvenTdnReset.q6e_tdn_reset_ne jf f j p i reset

/-- An actual original route receiving entry identifies the entire physical
receiver in the repaired stock, with its original pass/parity and frame. -/
theorem star_route (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
        en) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
        some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j
            p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)))) :
      u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
          en) := by
    obtain ⟨fam,member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (nonF_route_ne fam (by intro jf same; cases same; exact nonF)
        u member j p en hen f face).elim
    · exact f_route j p en hen f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : Tile.Construction.Travel.TrvStationOrient.rot f en.ind =
          Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_route_label_ne (side+2) q j p en hen f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q _ output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (nonF_route_ne (.z10b side) (by intro jf same; cases same)
          _ owned j p en hen f face).elim
  · exact (N_route_ne j p en hen f u fresh face).elim
end Tile.Construction.Passes.Tdn.RouteReceiving
#check @Tile.Construction.Passes.Tdn.RouteReceiving.nonF_route_ne
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.nonF_route_ne
#check @Tile.Construction.Passes.Tdn.RouteReceiving.star_route
#print axioms Tile.Construction.Passes.Tdn.RouteReceiving.star_route
