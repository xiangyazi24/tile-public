/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteRegistration
import Tile.Section4.Round3.R5StarFReceivingCompat
import Tile.Section4.Round3.R5StarTdnLo3NonF
import Tile.Section4.Round3.R5StarQ6ETdnReset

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
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.U4.P5SeamRepair.r5InventorySeam
  Tile.Section4.U4.DelayDepositRepairStock.starInventory
  Tile.Section4.U4.DelayDepositRepairStock.N Tile.Section4.U4.DelayDepositRepairStock.E
  Tile.Section4.U4.DelayDepositRepairLabels.oldStock

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open TdnStructuralCore (Pass)
open R5Lift1J (Ent LL inLab inFace_some relabel)
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)
open R5TdnStructJ (tag entsN allShapesN spellN spellG)
open R5StarTdnRouteOrient (rTile)
open R5StarTdmStationRegistration.NativeReceiver (input_from_query)


/-- Exactly the five original emitted blocks; no prospective LU. -/
def actualE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en ∈ allE :=
  R5StarTdmRouteRegistration.actual_all en hen

/-- The recursive original support excludes shear-launch as well as launch. -/
theorem actual_receiving_domain (en : EntR) (hen : en ∈ actualE) :
    R5SpellFaithful.Shallow (inLabR en) ∧
      R5StarLftCopyGrammar.SourceWord.NoLaunch (inLabR en) :=
  R5StarTdmRouteRegistration.actual_receiving_domain en hen

theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) :
    inLabR en ≠ LR.launch :=
  R5StarTdmRouteRegistration.actual_not_launch en hen

theorem actual_no_shear_launch (en : EntR) (hen : en ∈ actualE) (k : Nat) :
    inLabR en ≠ LR.shear LR.launch k :=
  R5StarTdmRouteRegistration.actual_no_shear_launch en hen k

theorem role_actual (r : TdmStructuralRouteShear.ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r :=
  R5StarTdmRouteRegistration.role_actual r

theorem actual_role (en : EntR) (hen : en ∈ actualE) :
    ∃ r : TdmStructuralRouteShear.ShearedRole, en.t = roleTileL r :=
  R5StarTdmRouteRegistration.actual_role en hen

/-- Open the actual TDN generator, retaining actualE and all source fields. -/
theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ TdnStructuralRoute.shearedRouteFamily.stock) :
    ∃ j p en, en ∈ actualE ∧ t = rTile j p en := by
  obtain ⟨⟨⟨j, p⟩, r⟩, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨en, hen, source⟩ := role_actual r
  refine ⟨j, p, en, hen, ?_⟩
  change TdnStructuralRoute.shearedRoleTile j p r = _
  rw [← R5TdnRouteJ.roleTileL_spell, rTile, source]

theorem route_family_owned (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ actualE) :
    rTile j p en ∈ TdnStructuralRoute.shearedRouteFamily.stock := by
  obtain ⟨r, source⟩ := actual_role en hen
  rw [rTile, source, R5TdnRouteJ.roleTileL_spell]
  exact Family.gen_mem_stock TdnStructuralRoute.shearedRouteFamily ((j, p), r)

theorem route_owned (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) :
    rTile j p en ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_right _ (route_family_owned j p en hen)

/-- Install this original tile through the actual F-family constructor.
This uses the checked renderer identity, not arbitrary framing closure. -/
theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) (f : Fin 4) :
    FrozenFrames.tile f t ∈ DelayDepositRepairLabels.oldStock := by
  rw [DelayDepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mpr
  refine ⟨R5Inventory.Fam.f f, ?_⟩
  change FrozenFrames.tile f t ∈ (FamilyF0Structural.family f).stock
  rw [DelayDepositOldBoundary.F_stock]
  apply Finset.mem_union_right
  exact R5StarTdnComponentOrient.tdn_mem_component f t ht

theorem route_old (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (f : Fin 4) :
    FrozenFrames.tile f (rTile j p en) ∈ DelayDepositRepairLabels.oldStock :=
  component_old _ (route_owned j p en hen) f

theorem route_native_input (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ actualE) :
    rTile j p en en.ind = some (spellT j p (inLabR en)) := by
  simp only [rTile, relabel,
    R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en (actual_all en hen)).1,
    Option.map_some]

theorem route_input (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (f : Fin 4) :
    FrozenFrames.tile f (rTile j p en) (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellT j p (inLabR en))) := by
  rw [FrozenFrames.tile_apply]
  simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply,
    route_native_input j p en hen, Option.map_some]

theorem route_mem_star (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ actualE) (f : Fin 4) :
    FrozenFrames.tile f (rTile j p en) ∈
      DelayDepositRepairStock.starInventory.stock := by
  simpa only [R5StarOutgoingSource.plainTile_eq] using
    R5StarDeliveryPrefixStock.tdn_mem_star f _ (route_owned j p en hen)

/-- Project the literal original emitted list. The entire word object,
all position arithmetic and the original full tile are retained. -/
theorem source_entry (word : R5StarOutgoingSource.WordVersion) (j : Pass) (p : Bool)
    (f : Fin 4) (move : R5StarOutgoingSource.StringMove)
    (member : move ∈ (R5StarOutgoingSource.SourcePiece.tdnRoute word j p).moves f) :
    ∃ en ∈ actualE,
      move.2 = FrozenFrames.tile f (rTile j p en) ∧
      R5SpellFaithful.Shallow (inLabR en) ∧
      R5StarLftCopyGrammar.SourceWord.NoLaunch (inLabR en) := by
  simp only [R5StarOutgoingSource.SourcePiece.moves, List.mem_map] at member
  obtain ⟨m, hm, rfl⟩ := member
  obtain ⟨en, hen, tile⟩ := R5StarTdmRouteRegistration.body_entry _ _ m hm
  refine ⟨en, hen, ?_, actual_receiving_domain en hen⟩
  change R5StarOutgoingSource.plainTile f m.2 = _
  rw [tile, R5StarOutgoingSource.plainTile_eq]
  rfl

/-- Recover pass, parity and the entry using the checked twelve-pass parser. -/
theorem route_same (j j' : Pass) (p p' : Bool) (en en' : EntR)
    (hen : en ∈ actualE) (hen' : en' ∈ actualE)
    (labels : spellT j p (inLabR en) = spellT j' p' (inLabR en')) :
    rTile j p en = rTile j' p' en' := by
  obtain ⟨pass, parity, label⟩ := R5SpellFaithful2.spellT_inj j j' p p'
    (inLabR en) (inLabR en')
    (actual_receiving_domain en hen).1
    (actual_receiving_domain en' hen').1 labels
  have entry : en = en' :=
    R5StarTdnRouteOrient.inLabR_inj (actual_all en hen) (actual_all en' hen') label
  cases pass
  cases parity
  cases entry
  rfl

private theorem station_input_canon (j : Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    R5SpellFaithful3.CanonN (tag j p b (inLab en)) = true := by
  apply R5StarTdnStationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

private theorem station_input_not_reset (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) : inLab en ≠ LL.reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [R5Lift1J.inOK, reset, R5Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at admissible
  cases admissible

/-- Stations produce reset but never receive it. The only other shared
constructor is launch, excluded on actual route inputs. -/
theorem route_not_station_input (j jr : Pass) (p b pr : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (er : EntR) (her : er ∈ actualE) :
    spellN j p b (inLab en) ≠ spellT jr pr (inLabR er) := by
  intro equal
  have tagged : spellG (tag j p b (inLab en)) = spellT jr pr (inLabR er) := by
    rw [R5TdnStructJ.spellG_tag]
    exact equal
  rcases R5StarTdmStationRegistration.NativeReceiver.shared_input_shape
      _ (station_input_canon j p b en hen) jr pr (inLabR er)
      (actual_receiving_domain er her).1 tagged with
      ⟨j', p', reset, _⟩ | ⟨j', p', n, _, launch⟩
  · have notReset := station_input_not_reset p b en hen
    cases label : inLab en <;> simp_all [tag]
  · exact actual_not_launch er her launch

/-- Full inverse in the original TDN component, with independently framed
candidate. The queried face derives both frame and assigned input. -/
theorem component_route (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellT j p (inLabR en)))) :
    FrozenFrames.tile f' t = FrozenFrames.tile f (rTile j p en) := by
  have source : R5StarTdnComponentOrient.RecvTdn
      (spellT j p (inLabR en)) en.ind :=
    Or.inr ⟨j, p, en, actual_all en hen, rfl, rfl⟩
  have alternatives :
      (∃ k q b e, e ∈ entsN q b ∧ t = R5StarTdnStationOrient.strTile k q b e) ∨
      (∃ k q e, e ∈ actualE ∧ t = rTile k q e) := by
    rw [FamilyF0TdnStructural.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inl hg)))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with ⟨k, q, b, e, he, rfl⟩ | ⟨k, q, e, he, rfl⟩
  · obtain ⟨_, _, actual⟩ := input_from_query
      R5StarTdnComponentOrient.recvTdn_functional
      R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdnStationOrient.station_oriented k q b e he))
      _ _ source f f' face
    change (e.t e.ind).map (spellN k q b) = _ at actual
    rw [inFace_some ((allShapesN q b).ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact (route_not_station_input k j q b p e he en hen actual).elim
  · obtain ⟨frames, _, actual⟩ := input_from_query
      R5StarTdnComponentOrient.recvTdn_functional
      R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdnRouteOrient.route_oriented k q e (actual_all e he)))
      _ _ source f f' face
    subst f'
    change (e.t e.ind).map (spellT k q) = _ at actual
    rw [R5TdnRouteJ.inFaceR e (R5TdnRouteJ.faces_all e (actual_all e he)).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (FrozenFrames.tile f) (route_same k j q p e en he hen actual)

end Tile.Section4.Round3.R5StarTdnRouteReceiving

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm xp)
open Tile.Section4.U4
open TdnStructuralCore (Pass)
open R5Lift1J (LL Ent relabel inLab inFace_some readerTileL)
open R5Lift1RouteJ (LR)
open R5TdnStructJ (GLab tag entsN allShapesN recv_in spellG)
open R5StarTdnStationOrient (strTile)
open R5StarTdmStationRegistration.NativeReceiver (input_from_query)

/-- The literal original first-station tile, including all six faces. -/
def firstLO3 (j : Pass) (p : Bool) : PhysicalTile 3 String :=
  TdmStructuralNorth.tile2 zm (TdnStructuralCore.lo j p 3) xp
    (TdnStructuralStation.localLab j p "ln" [toString 0])

private theorem firstLO3_spell (j : Pass) (p : Bool) :
    relabel spellG (relabel (tag j p false) (readerTileL false .lu)) =
      firstLO3 j p := by
  rw [R5Lift1J.relabel_relabel, R5TdnStructJ.spellG_comp_tag]
  funext e
  simp only [relabel, readerTileL, firstLO3, TdmStructuralNorth.tile2]
  split_ifs <;> rfl

theorem lo3_receiving (j : Pass) (p : Bool) :
    R5StarTdnComponentOrient.RecvTdn (TdnStructuralCore.lo j p 3) zm :=
  Or.inl ⟨GLab.rdr j p (.lo false 3), rfl, rfl, rfl⟩

private theorem lo3_rot_zm (f : Fin 4) :
    R5StarTrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

/-- The canonical input and original recv_in equation recover the full
tile. No source bit equality or future station choice is needed. -/
theorem station_lo3_same (jr : Pass) (pr b : Bool) (en : Ent)
    (hen : en ∈ entsN pr b) (j : Pass) (p : Bool)
    (face : strTile jr pr b en en.ind = some (TdnStructuralCore.lo j p 3)) :
    strTile jr pr b en = firstLO3 j p := by
  have hin := inFace_some ((allShapesN pr b).ent en hen).1
  have canonical : R5SpellFaithful3.CanonN (tag jr pr b (inLab en)) = true := by
    apply R5StarTdnStationOrient.face_canon jr pr b en hen en.ind
    simp only [relabel, hin, Option.map_some]
  change (en.t en.ind).map (R5TdnStructJ.spellN jr pr b) =
    some (TdnStructuralCore.lo j p 3) at face
  rw [hin, Option.map_some, Option.some.injEq] at face
  have labels : spellG (tag jr pr b (inLab en)) =
      spellG (GLab.rdr j p (.lo false 3)) := by
    rw [R5TdnStructJ.spellG_tag]
    exact face
  have same := R5SpellFaithful3.spellN_inj
    (tag jr pr b (inLab en)) (GLab.rdr j p (.lo false 3))
    canonical rfl labels
  have receiver := (recv_in jr pr b (allShapesN pr b) en hen).1
  rw [same] at receiver
  change some (relabel (tag j p false) (readerTileL false .lu)) =
    some (relabel (tag jr pr b) en.t) at receiver
  rw [R5StarTdnStationOrient.strTile_eq]
  exact (congrArg (relabel spellG) (Option.some.inj receiver).symm).trans
    (firstLO3_spell j p)

/-- Reuse the checked constructor-head parser; no new head table.
A shallow route spelling has the LO3 head only at launch. -/
theorem route_spell_eq_lo_launch (jr : Pass) (pr : Bool) (l : LR)
    (hl : R5SpellFaithful.Shallow l) (j : Pass) (p : Bool)
    (equal : R5TdnRouteJ.spellT jr pr l = TdnStructuralCore.lo j p 3) :
    l = .launch := by
  obtain ⟨r, hr⟩ := R5SpellFaithful2.spellT_tag jr pr l hl
  obtain ⟨s, hs⟩ := R5SpellFaithful3.spellG_head (GLab.rdr j p (.lo false 3))
  have target : (TdnStructuralCore.lo j p 3).toList =
      R5SpellFaithful2.tagsT[10]'(by decide) ++
        ("north17[base,lo[".toList ++ s) := by
    change (TdnStructuralCore.lo j p 3).toList =
      "c43-r1-north[north17[base,lo[".toList ++ s at hs
    have headSplit : "c43-r1-north[north17[base,lo[".toList =
        R5SpellFaithful2.tagsT[10]'(by decide) ++
          "north17[base,lo[".toList := by decide
    rw [headSplit, List.append_assoc] at hs
    exact hs
  have code : R5SpellFaithful2.codeT l = 10 :=
    R5SpellFaithful2.sep_of_pairwise R5SpellFaithful2.tagsT_pairwise
      (R5SpellFaithful2.codeT_lt hl) (by decide)
      (hr.symm.trans ((congrArg String.toList equal).trans target))
  cases l <;> first | rfl | (dsimp only [R5SpellFaithful2.codeT] at code; omega)

/-- Independent source and query frames are reconciled by the actual face. -/
theorem component_lo3 (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (j : Pass) (p : Bool) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t zm =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3))) :
    FrozenFrames.tile f' t = FrozenFrames.tile f (firstLO3 j p) := by
  have query := lo3_receiving j p
  have actualFace : FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f zm) =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
    simpa only [lo3_rot_zm] using face
  have alternatives :
      (∃ jr pr b en, en ∈ entsN pr b ∧ t = strTile jr pr b en) ∨
      (∃ jr pr en, en ∈ actualE ∧ t = R5StarTdnRouteOrient.rTile jr pr en) := by
    rw [FamilyF0TdnStructural.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inl hg)))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with ⟨jr, pr, b, en, hen, rfl⟩ | ⟨jr, pr, en, hen, rfl⟩
  · obtain ⟨frames, _, incoming⟩ := input_from_query
      R5StarTdnComponentOrient.recvTdn_functional
      R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdnStationOrient.station_oriented jr pr b en hen))
      _ _ query f f' actualFace
    subst f'
    exact congrArg (FrozenFrames.tile f)
      (station_lo3_same jr pr b en hen j p incoming)
  · obtain ⟨_, _, incoming⟩ := input_from_query
      R5StarTdnComponentOrient.recvTdn_functional
      R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdnRouteOrient.route_oriented jr pr en (actual_all en hen)))
      _ _ query f f' actualFace
    change (en.t en.ind).map (R5TdnRouteJ.spellT jr pr) =
      some (TdnStructuralCore.lo j p 3) at incoming
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en (actual_all en hen)).1,
      Option.map_some, Option.some.injEq] at incoming
    exact (actual_not_launch en hen
      (route_spell_eq_lo_launch jr pr (R5TdnRouteJ.inLabR en)
        (actual_receiving_domain en hen).1 j p incoming)).elim

theorem firstLO3_owned (j : Pass) (p : Bool) :
    firstLO3 j p ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨en, head, _, tile⟩ := (allShapesN p false).head
  rw [List.head?_eq_getElem?] at head
  obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp head
  have hen : en ∈ entsN p false := chosen ▸ List.getElem_mem bound
  have own := R5InstalledTdn.tdn_context_mem j p false en hen
  rw [tile, firstLO3_spell] at own
  exact own

theorem firstLO3_old (j : Pass) (p : Bool) (f : Fin 4) :
    FrozenFrames.tile f (firstLO3 j p) ∈ DelayDepositRepairLabels.oldStock :=
  component_old _ (firstLO3_owned j p) f

theorem firstLO3_mem_star (j : Pass) (p : Bool) (f : Fin 4) :
    FrozenFrames.tile f (firstLO3 j p) ∈ DelayDepositRepairStock.starInventory.stock := by
  simpa only [R5StarOutgoingSource.plainTile_eq] using
    R5StarDeliveryPrefixStock.tdn_mem_star f _ (firstLO3_owned j p)

theorem firstLO3_input (j : Pass) (p : Bool) (f : Fin 4) :
    FrozenFrames.tile f (firstLO3 j p) zm =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  have source : FrozenFrames.tile f (firstLO3 j p)
      (R5StarTrvStationOrient.rot f zm) =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
    rw [FrozenFrames.tile_apply]
    simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply]
    rfl
  simpa only [lo3_rot_zm] using source

end Tile.Section4.Round3.R5StarTdnRouteReceiving

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J (Ent LL inLab relabel)

private theorem inOK_not_reset (p : R5Lift1J.Parity) (b : Bool) (en : Ent)
    (ok : R5Lift1J.inOK p b en = true) : inLab en ≠ LL.reset := by
  intro reset
  simp only [R5Lift1J.inOK, reset, R5Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at ok
  cases ok

/-- Markers are established on actual assigned inputs. Real station
reset and route launch outputs remain in the original source. -/
theorem trv_input_hasV (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) :
    ∃ i, R5StarTrvComponentOrient.Oriented t i ∧
      ∀ L, t i = some L → 'V' ∈ L.toList := by
  rcases R5StarTrvComponentOrient.mem_trv_cases t ht with
      ⟨p, s, b, en, hen, rfl⟩ | ⟨p, k, r, rfl⟩ | ⟨p, k, rfl⟩
  · refine ⟨en.ind, R5StarTrvComponentOrient.station_oriented p s b en hen, ?_⟩
    intro L face
    have shape := (R5TravelJ.allShapesT p b (TravelTrvR5Control.written s b)).ent en hen
    have input := R5TravelJ.inFace_some shape.1
    have canonical := R5StarTrvStationOrient.face_canon p s b en hen en.ind
      (R5TravelJ.tag p s b (inLab en))
      (by simp only [relabel, input, Option.map_some])
    rw [R5StarTrvStationOrient.strTile_eq] at face
    simp only [relabel, input, Option.map_some, Option.some.injEq] at face
    subst L
    rcases R5StarTrvLabelDir.station_class _ canonical with
        ⟨g, label⟩ | ⟨p', s', g, label⟩ | ⟨_, p', s', label⟩
    · rw [label]
      exact R5StarFReceivingCompat.trv_north_hasV g
    · rw [label]
      exact R5StarFReceivingCompat.trv_guide_hasV p' s' g
    · have tagged : R5TravelJ.tag p s b (inLab en) =
          R5TravelJ.GLab.rdr p' s' LL.reset :=
        R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
          R5StarFStationCodebook.trvFinal _ _ canonical rfl label
      have notReset := inOK_not_reset p b en shape.1
      cases port : inLab en <;> simp_all [R5TravelJ.tag, R5TravelJ.tag']
  · refine ⟨R5StarTrvComponentOrient.inR r,
      R5StarTrvComponentOrient.role_oriented p k r, ?_⟩
    intro L face
    rw [R5StarTrvComponentOrient.role_in, Option.some.injEq] at face
    subst L
    have notLaunch : R5StarTrvComponentOrient.inPort r ≠
        FamilySelectKeyedRouteStructural.Port.launch := by
      intro launch
      have original := R5StarTrvComponentOrient.recvR_of_inPort r
      rw [launch] at original
      cases original
    obtain ⟨base, keyed⟩ := R5StarTrvLabelDir.port_keyed p k _ notLaunch
    rw [keyed]
    exact R5StarFReceivingCompat.trv_keyed_hasV k base
  · refine ⟨ym, R5StarTrvComponentOrient.tail0_oriented p k, ?_⟩
    intro L face
    rw [R5StarTrvComponentOrient.tail0_ym, Option.some.injEq] at face
    subst L
    dsimp only [TravelTrvR5Route.resetStart]
    simp only [String.toList_append, List.mem_append,
      R5StarFReceivingCompat.trv_key_hasV, or_true, true_or]

theorem lift1_input_hasL (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.lift1Family.stock) :
    ∃ i, R5StarFOrientCore.OrientedBy R5StarLft1LabelDir.RecvL t i ∧
      ∀ L, t i = some L → 'L' ∈ L.toList := by
  rw [LiftLft1R5Shear.lift1Family, Family.stock_union, Finset.mem_union] at ht
  rcases ht with station | route
  · obtain ⟨p, s, b, en, hen, rfl⟩ :=
      R5StarLft1StationOrient.mem_station_cases t station
    refine ⟨en.ind, R5StarLft1ComponentOrient.station_oriented p s b en hen, ?_⟩
    intro L face
    have shape := (R5Lift1J.allShapes p b (LiftLft1R5Control.written s b)).ent en hen
    have input := R5Lift1J.inFace_some shape.1
    have canonical := R5StarLft1StationOrient.face_canon p s b en hen en.ind
      (R5Lift1J.tag p s b (inLab en))
      (by simp only [relabel, input, Option.map_some])
    rw [R5StarLft1StationOrient.strTile_eq] at face
    simp only [relabel, input, Option.map_some, Option.some.injEq] at face
    subst L
    rcases R5StarFReceivingCompat.lft_station_marker _ canonical with
        marker | ⟨_, p', s', label⟩
    · exact marker
    · have tagged : R5Lift1J.tag p s b (inLab en) =
          R5Lift1J.GLab.rdr p' s' LL.reset :=
        R5SpellFaithful2.spellG_inj R5StarFStationCodebook.liftName
          R5StarFStationCodebook.liftFinal _ _ canonical rfl label
      have notReset := inOK_not_reset p b en shape.1
      cases port : inLab en <;> simp_all [R5Lift1J.tag, R5Lift1J.tag']
  · obtain ⟨p, k, en, hen, rfl⟩ := R5StarLft1RouteOrient.mem_route_cases t route
    refine ⟨en.ind, R5StarLft1ComponentOrient.route_oriented p k en hen, ?_⟩
    intro L face
    change (en.t en.ind).map (R5Lift1RouteJ.spellR p k) = some L at face
    obtain ⟨l, input, rfl⟩ := Option.map_eq_some_iff.mp face
    exact R5StarFReceivingCompat.lft_route_hasL p k l
      (R5SpellFaithful.allE_shallow en hen en.ind l input)

/-- The route and LO3 specializations construct their RecvTdn witness
internally; this source-level helper retains the receiving direction. -/
theorem trv_tdn_query_ne (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (L : String) (d : Direction 3)
    (source : R5StarTdnComponentOrient.RecvTdn L d) (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f d) ≠
      some (FrozenFrames.label f L) := by
  intro face
  obtain ⟨i, oriented, marker⟩ := trv_input_hasV t ht
  obtain ⟨_, _, actual⟩ :=
    R5StarTdmStationRegistration.NativeReceiver.input_from_query
      R5StarFReceivingCompat.functional R5StarFReceivingCompat.safe
      (R5StarFReceivingCompat.trv_mono oriented)
      L d (Or.inr (Or.inr source)) f f' face
  exact (R5StarFReceivingCompat.recvTdn_avoids source).2 (marker L actual)

theorem lift1_tdn_query_ne (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.lift1Family.stock)
    (L : String) (d : Direction 3)
    (source : R5StarTdnComponentOrient.RecvTdn L d) (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f d) ≠
      some (FrozenFrames.label f L) := by
  intro face
  obtain ⟨i, oriented, marker⟩ := lift1_input_hasL t ht
  obtain ⟨_, _, actual⟩ :=
    R5StarTdmStationRegistration.NativeReceiver.input_from_query
      R5StarFReceivingCompat.functional R5StarFReceivingCompat.safe
      (R5StarFReceivingCompat.lft_mono oriented)
      L d (Or.inr (Or.inr source)) f f' face
  exact (R5StarFReceivingCompat.recvTdn_avoids source).1 (marker L actual)


/-- The copy serializer adds its original mode marker after replacement. -/
private theorem copySpell_tilde (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (s : String) :
    '~' ∈ (LiftCopyR5Family.copySpell j mu s).toList := by
  have marker : '~' ∈ ("~" : String).toList := by decide
  dsimp only [LiftCopyR5Family.copySpell, LiftCopyR5Family.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr marker)

private theorem shear_preserves_char (c : Char) (s : String) (k : Nat)
    (h : c ∈ s.toList) :
    c ∈ (LiftLft1R5Shear.shearLabel s k).toList := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem private_copy_tilde (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (p : R5Lift1J.Parity)
    (s : LiftLft1R5Control.State) (b : Bool) (l : R5Lift1J.LL)
    (valid : R5SpellFaithful2.privBase l = true) :
    '~' ∈ (R5Lift1J.spellW
      (LiftCopyR5Family.copySpell j mu ∘ R5Lift1J.baseL p s b) l).toList := by
  cases l <;>
    simp only [R5SpellFaithful2.privBase, Bool.false_eq_true] at valid <;>
    exact copySpell_tilde j mu _

private theorem copy_station_tilde (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (g : R5Lift1J.GLab)
    (canonical : R5SpellFaithful2.CanonB g = true) :
    '~' ∈ (R5Lift1J.spellG2 j mu g).toList := by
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
              simpa only [R5SpellFaithful2.CanonB,
                R5SpellFaithful2.privBase, Bool.false_eq_true] using canonical)

private theorem copy_launch_marker (p : R5Lift1J.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode) :
    '~' ∈ (LiftCopyR5Family.nextLaunch p j mu).toList ∨
      'V' ∈ (LiftCopyR5Family.nextLaunch p j mu).toList := by
  unfold LiftCopyR5Family.nextLaunch
  split_ifs
  · left
    have marker : '~' ∈ ("~" : String).toList := by decide
    dsimp only [LiftCopyR5Family.modeSpell]
    simp only [String.toList_append, List.mem_append]
    exact Or.inl (Or.inr marker)
  all_goals
    exact Or.inr (R5StarFReceivingCompat.trv_north_hasV _)

private theorem copy_route_base_marker (p : R5Lift1J.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (l : R5Lift1RouteJ.LR) (ordinary : R5SpellFaithful.NotShear l) :
    '~' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList ∨
      'V' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList := by
  cases l with
  | launch => exact copy_launch_marker p j mu
  | shear inner k => exact ordinary.elim
  | missing => exact ordinary.elim
  | _ => exact Or.inl (copySpell_tilde j mu _)

private theorem copy_route_marker (p : R5Lift1J.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (l : R5Lift1RouteJ.LR) (shallow : R5SpellFaithful.Shallow l) :
    '~' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList ∨
      'V' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList := by
  cases l with
  | shear inner k =>
      rcases copy_route_base_marker p j mu inner shallow with ht | hv
      · exact Or.inl (shear_preserves_char '~' _ k ht)
      · exact Or.inr (shear_preserves_char 'V' _ k hv)
  | missing => exact shallow.elim
  | _ => exact copy_route_base_marker p j mu _ trivial

private theorem recvCopy_marker {l : String} {d : Direction 3}
    (source : R5StarLftCopyGrammar.RecvCopy l d) :
    '~' ∈ l.toList ∨ 'V' ∈ l.toList := by
  rcases source with ⟨p, j, mu, b, g, hg, rfl, _⟩ |
      ⟨p, j, mu, a, ha, rfl, _⟩
  · exact Or.inl (copy_station_tilde j mu g
      (R5StarLftCopyGrammar.StationFace_canon hg))
  · exact copy_route_marker p j mu a
      (R5StarLftCopyGrammar.RouteFace_shallow ha)

/-- Actual COPY faces remain disjoint from TDN. The real final TRAVEL
launch is retained by the second marker alternative. -/
theorem copy_ne_tdn (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.copyFamily.stock)
    (l : String) (d : Direction 3)
    (query : R5StarTdnComponentOrient.RecvTdn l d)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f l) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := R5StarLftCopyGrammar.copyFamily_oriented t ht
  obtain ⟨input, received⟩ :=
    R5StarTdmStationRegistration.NativeReceiver.received_face oriented _ a ha
  obtain ⟨_, equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarLftCopyGrammar.recvCopy_safe a input received)
    (R5StarTdnComponentOrient.recvTdn_safe l d query) labels
  subst a
  rcases recvCopy_marker received with tilde | markerV
  · exact R5StarTdmCrossOrient.tdn_no_tilde query tilde
  · exact (R5StarFReceivingCompat.recvTdn_avoids query).2 markerV

/-- Every actual TDM face carries its checked marker, including nextLaunch. -/
theorem tdm_ne_tdn (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (l : String) (d : Direction 3)
    (query : R5StarTdnComponentOrient.RecvTdn l d)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f l) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := R5StarTdmComponentOrient.tdm_oriented t ht
  obtain ⟨input, received⟩ :=
    R5StarTdmStationRegistration.NativeReceiver.received_face oriented _ a ha
  obtain ⟨_, equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTdmComponentOrient.recvTdm_safe a input received)
    (R5StarTdnComponentOrient.recvTdn_safe l d query) labels
  subst a
  exact R5StarTdmCrossOrient.tdn_no_tilde query
    (R5StarTdmCrossOrient.tdm_has_tilde received)


private theorem native_face_receiving (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) :
    ∃ d, R5StarTdnComponentOrient.RecvTdn l d := by
  obtain ⟨d, oriented, _⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  by_cases same : e = d
  · subst e
    exact ⟨_, oriented.1 l hl⟩
  · exact ⟨_, oriented.2 e l hl same⟩

private theorem avoid_frame (c : Char) (hat : c ≠ '@') (hF : c ≠ 'F')
    (hdigit : c.isDigit ≠ true) (s : String) (hs : c ∉ s.toList) (f : Fin 4) :
    c ∉ (FrozenFrames.label f s).toList := by
  have digits : c ∉ (toString f.val).toList := by
    intro h
    exact hdigit (R5SpellFaithful.digits_isDigit f.val c (by simpa using h))
  have tag : c ∉ ("@F" : String).toList := by
    intro h
    have chars : ("@F" : String).toList = ['@', 'F'] := rfl
    rw [chars] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim hat hF
  unfold FrozenFrames.label FrozenFrames.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨hs, tag, digits⟩

private theorem boundary_plain (g : DelayStructuralCore.Label)
    (hg : FamilyF0DelayTagged.taggedSpell g =
      (DelayStructuralSpelling.spell g, (0 : Fin 4))) (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g f =
      SourceSpell.frame (DelayStructuralSpelling.spell g) f := by
  simp only [DelayDepositRepairLabels.boundaryRendered, hg,
    FrameAction.standard_rotLabel]
  change FamilyF0DelayTagged.render (_, (0 : Fin 4) + f) = _
  rw [zero_add]
  exact DelayDepositP5Boundary.render_eq_frame _ f

/-- Normalize every actual DELAY boundary constructor. The genuine gate
keeps its intrinsic frame-one tag; no nongate premise is introduced. -/
theorem dly_boundary_ne_native (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (g : DelayStructuralCore.Label) (j f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g j ≠ FrozenFrames.label f l := by
  obtain ⟨d, hd⟩ := native_face_receiving t ht e l hl
  have noTilde := avoid_frame '~' (by decide) (by decide) (by decide)
    l (R5StarTdmCrossOrient.tdn_no_tilde hd) f
  have noL := avoid_frame 'L' (by decide) (by decide) (by decide)
    l (R5StarFReceivingCompat.recvTdn_avoids hd).1 f
  have tilde : '~' ∈ ("~" : String).toList := by decide
  have bracketTilde : '~' ∈ ("]~" : String).toList := by decide
  have withTilde (a : DelayStructuralCore.Label)
      (plain : FamilyF0DelayTagged.taggedSpell a =
        (DelayStructuralSpelling.spell a, (0 : Fin 4)))
      (present : '~' ∈ (DelayStructuralSpelling.spell a).toList) :
      DelayDepositRepairLabels.boundaryRendered a j ≠ FrozenFrames.label f l := by
    intro equal
    apply noTilde
    rw [← equal, boundary_plain a plain j, SourceSpell.frame, SourceSpell.suffix,
      String.toList_append]
    exact List.mem_append_left _ present
  cases g with
  | route mu p key port =>
      simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
        R5StarDelayTailRegistration.tdn_source_apart t ht e l hl
          (.route mu p key port) (by trivial) j f
  | west w =>
      simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
        R5StarDelayTailRegistration.tdn_source_apart t ht e l hl
          (.west w) (by trivial) j f
  | gate mu p =>
      rw [DelayDepositRepairLabels.boundary_gate]
      simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
        (DelayDepositCatalogSources.head_separated l
          (DelayDepositTdnBoundary.component_stock_TS t ht e l hl)).2
            mu p ((1 : Fin 4) + j) f
  | excursion mu p state b =>
      intro equal
      apply noL
      rw [← equal, boundary_plain _ rfl j, SourceSpell.frame, SourceSpell.suffix,
        String.toList_append]
      exact List.mem_append_left _ (by
        change 'L' ∈ ("UNUSED-EXCURSION-LABEL" : String).toList
        decide)
  | north mu port =>
      apply withTilde _ rfl
      dsimp only [DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.spell]
      simp only [String.toList_append, List.mem_append]
      tauto
  | guide mu p state port =>
      apply withTilde _ rfl
      cases port <;>
        dsimp only [DelayStructuralSpelling.spell,
          DelayStructuralNorthSpelling.guidePortSpell]
      all_goals simp only [String.toList_append, List.mem_append]
      all_goals tauto
  | resetStart mu p token =>
      apply withTilde _ rfl
      dsimp only [DelayStructuralSpelling.spell,
        DelayStructuralNorthSpelling.resetStartSpell]
      simp only [String.toList_append, List.mem_append]
      tauto

theorem dly_component_ne_native (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (DelayDepositFBoundary.dlyComponent j).stock)
    (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    u d ≠ some (FrozenFrames.label f l) := by
  obtain ⟨source, owned, rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem j u).mp hu
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g, sourceFace, render⟩ := Option.map_eq_some_iff.mp equal
  exact dly_boundary_ne_native t ht e l hl g j f render

theorem native_input_frame (t : PhysicalTile 3 String) (e : Direction 3)
    (l : String) (hl : t e = some l) (f : Fin 4) :
    FrozenFrames.tile f t (R5StarTrvStationOrient.rot f e) =
      some (FrozenFrames.label f l) := by
  rw [FrozenFrames.tile_apply]
  simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply, hl, Option.map_some]

/-- An independently produced original source face discharges freshness. -/
theorem newTile_ne_native (a : DelayDepositRepairStock.Params) (j : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length)
    (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    DelayDepositRepairStock.newTile a j i d ≠ some (FrozenFrames.label f l) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i d _ face with
    reset | ⟨n, fresh⟩ | ⟨out, boundaryLabel, finalPort, direction, boundary⟩
  · exact dly_boundary_ne_native t ht e l hl _ j f reset.2.2.symm
  · exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) j
      (FrozenFrames.tile f t) (component_old t ht f)
      (R5StarTrvStationOrient.rot f e) (FrozenFrames.label f l)
      (native_input_frame t e l hl f) fresh.symm
  · exact dly_boundary_ne_native t ht e l hl boundaryLabel j f boundary.symm

theorem N_ne_native (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.N)
    (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l)
    (d : Direction 3) (f : Fin 4) :
    u d ≠ some (FrozenFrames.label f l) := by
  obtain ⟨a, j, i, rfl⟩ := (DelayDepositRepairStock.mem_N_iff u).mp hu
  exact newTile_ne_native a j i t ht e l hl d f



/-- Fold the five actual F summands while retaining the same physical u.
Both receiving-query evidence and the old-face factory are instantiated
by the two concrete specializations below. -/
private theorem f_tdn_source (frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (FamilyF0Structural.family frame).stock)
    (l : String) (d : Direction 3)
    (query : R5StarTdnComponentOrient.RecvTdn l d)
    (source : PhysicalTile 3 String)
    (owned : source ∈ FamilyF0TdnStructural.componentFamily.stock)
    (sourceFace : source d = some l) (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f d) =
      some (FrozenFrames.label f l)) :
    ∃ t ∈ FamilyF0TdnStructural.componentFamily.stock,
      u = FrozenFrames.tile frame t := by
  rw [DelayDepositOldBoundary.F_stock] at hu
  simp only [Finset.mem_union] at hu
  rcases hu with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact (trv_tdn_query_ne t nativeMember l d query f frame face).elim
  · exact (dly_component_ne_native frame u ht source owned d l sourceFace
      (R5StarTrvStationOrient.rot f d) f face).elim
  · change u ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) frame).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    rw [LiftCopyR5Family.lftFamily, Family.stock_union, Finset.mem_union] at nativeMember
    rcases nativeMember with lift1 | copy
    · exact (lift1_tdn_query_ne t lift1 l d query f frame face).elim
    · exact (copy_ne_tdn t copy l d query f frame
        (R5StarTrvStationOrient.rot f d) face).elim
  · change u ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) frame).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne_tdn t nativeMember l d query f frame
      (R5StarTrvStationOrient.rot f d) face).elim
  · change u ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) frame).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨t, nativeMember, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨t, nativeMember, rfl⟩

/-- Full receiving inverse for any original F-family generator.
This is an internal fold result, not the requested whole-star endpoint. -/
theorem f_route (j : TdnStructuralCore.Pass) (p : Bool)
    (en : R5TdnRouteJ.EntR) (hen : en ∈ actualE)
    (f frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (FamilyF0Structural.family frame).stock)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en)))) :
    u = FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) := by
  have query : R5StarTdnComponentOrient.RecvTdn
      (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en)) en.ind :=
    Or.inr ⟨j, p, en, actual_all en hen, rfl, rfl⟩
  obtain ⟨t, ht, rfl⟩ := f_tdn_source frame u hu _ en.ind query
    (R5StarTdnRouteOrient.rTile j p en) (route_owned j p en hen)
    (route_native_input j p en hen) f face
  exact component_route t ht j p en hen f frame face

theorem f_lo3 (j : TdnStructuralCore.Pass) (p : Bool)
    (f frame : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (FamilyF0Structural.family frame).stock)
    (face : u zm = some (FrozenFrames.label f (TdnStructuralCore.lo j p 3))) :
    u = FrozenFrames.tile f
      (TdmStructuralNorth.tile2 zm (TdnStructuralCore.lo j p 3) xp
        (TdnStructuralStation.localLab j p "ln" [toString 0])) := by
  have actualFace : u (R5StarTrvStationOrient.rot f zm) =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
    simpa only [lo3_rot_zm] using face
  obtain ⟨t, ht, rfl⟩ := f_tdn_source frame u hu _ zm (lo3_receiving j p)
    (firstLO3 j p) (firstLO3_owned j p) rfl f actualFace
  exact component_lo3 t ht j p f frame face

/-- The concrete route factory supplies every internal source witness. -/
theorem N_route_ne (j : TdnStructuralCore.Pass) (p : Bool)
    (en : R5TdnRouteJ.EntR) (hen : en ∈ actualE)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.N) :
    u (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en))) :=
  N_ne_native u hu (R5StarTdnRouteOrient.rTile j p en) (route_owned j p en hen)
    en.ind _ (route_native_input j p en hen) (R5StarTrvStationOrient.rot f en.ind) f

theorem N_lo3_ne (j : TdnStructuralCore.Pass) (p : Bool)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.N) :
    u zm ≠ some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) :=
  N_ne_native u hu (firstLO3 j p) (firstLO3_owned j p) zm _ rfl zm f

end Tile.Section4.Round3.R5StarTdnRouteReceiving

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR inLabR spellT)
open TdnStructuralCore (Pass)
open OwnedCore OwnedFamHeads

private theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (FrozenFrames.suffix f)
  change HeadIn [head] (FrozenFrames.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

/-- The actual last key Q6SER-land is retained. Earlier keys begin TDN;
neither key is the original P5 terminal token. -/
private theorem seam_reset_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (spellT j p LR.resetStart) := by
  by_cases ordinary : j.val < 11
  · have apart := seam_ne_prefixed side q
      ("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ "," ++ "TDN")
      (toString (j.val + 1) ++ "]") f (by cases p <;> simp only [TdnStructuralCore.parityName, ↓reduceIte] <;> decide +kernel)
    change P5ForkReplacementDesign.seamLabel side q ≠ FrozenFrames.label f
      ((("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ ",") ++
        TdnStructuralCore.keyName j) ++ "]")
    rw [TdnStructuralCore.keyName, if_pos ordinary]
    rw [← @String.append_assoc ("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ ",")
      "TDN" (toString (j.val+1))]
    rw [@String.append_assoc ("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ "," ++ "TDN")
      (toString (j.val+1)) "]"]
    exact apart
  · have apart := seam_ne_prefixed side q
      ("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ "," ++ "Q6SER-land")
      "]" f (by cases p <;> simp only [TdnStructuralCore.parityName, ↓reduceIte] <;> decide +kernel)
    change P5ForkReplacementDesign.seamLabel side q ≠ FrozenFrames.label f
      ((("c43-r1-reset-start[" ++ TdnStructuralCore.parityName p ++ ",") ++
        TdnStructuralCore.keyName j) ++ "]")
    rw [TdnStructuralCore.keyName, if_neg ordinary]
    exact apart

private theorem seam_nonreset_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (l : LR) (shallow : R5SpellFaithful.Shallow l)
    (notReset : l ≠ LR.resetStart) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (spellT j p l) := by
  intro equal
  let head : String := String.ofList
    (R5SpellFaithful2.tagsT[R5SpellFaithful2.codeT l]'(R5SpellFaithful2.codeT_lt shallow))
  have apart : ∀ s ∈ seamStems, Sep s [head] := by
    dsimp only [head]
    cases l <;> first
      | exact (notReset rfl).elim
      | exact (shallow : False).elim
      | (simp only [R5SpellFaithful2.codeT, R5SpellFaithful2.tagsT,
          List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  obtain ⟨tail, spelling⟩ := R5SpellFaithful2.spellT_tag j p l shallow
  have start : HeadIn [head] (spellT j p l) := by
    refine ⟨head, by simp, ?_⟩
    dsimp only [head]
    rw [String.toList_ofList, spelling]
    exact List.prefix_append _ _
  have incoming := start.append (FrozenFrames.suffix f)
  change HeadIn [head] (FrozenFrames.label f (spellT j p l)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_route_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (spellT j p (inLabR en)) := by
  by_cases reset : inLabR en = LR.resetStart
  · rw [reset]
    exact seam_reset_label_ne side q j p f
  · exact seam_nonreset_label_ne side q j p (inLabR en)
      (actual_receiving_domain en hen).1 reset f

private theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (TdnStructuralCore.northBase raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change P5ForkReplacementDesign.seamLabel side q ≠
    FrozenFrames.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (TdnStructuralCore.lo j p 3) := by
  change P5ForkReplacementDesign.seamLabel side q ≠
    FrozenFrames.label f (TdnStructuralCore.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Section4.Round3.R5StarTdnRouteReceiving

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5SpellFaithful (NotShear)
open OwnedCore

/-- Only original ordinary constructors are inspected. All pass, parity,
index and source-key fields remain symbolic. -/
private theorem route_ordinary_stem (j : TdnStructuralCore.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    StemIn R5StarTdmRouteRegistration.route_ordinary_heads
      (R5TdnRouteJ.spellT j p l) := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [R5TdnRouteJ.spellT,
      TdnStructuralRoute.tailEdge, TdnStructuralRoute.tailFork,
      TdnStructuralRoute.lowerStart, TdnStructuralRoute.lowerEdge,
      TdnStructuralRoute.westIn, TdnStructuralRoute.westEdge,
      TdnStructuralRoute.westArrive, TdnStructuralRoute.upperStart,
      TdnStructuralRoute.headEdge, TdnStructuralRoute.routeLabel,
      TdnStructuralRoute.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
    simp only [← String.append_assoc, String.reduceAppend]
    repeat (first
      | exact StemIn.lit (by decide)
      | apply StemIn.append)

theorem route_ordinary_head (j : TdnStructuralCore.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    HeadIn R5StarTdmRouteRegistration.route_ordinary_heads
      (FrozenFrames.label f (R5TdnRouteJ.spellT j p l)) :=
  (HeadIn.of_stemIn
    (route_ordinary_stem j p l ordinary notReset notLaunch)).append _

/-- Reuse the accepted catalogue fold. Q6E and Z10B stay separate. -/
theorem regular_nonF_ordinary_ne (fam : R5Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : TdnStructuralCore.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (R5TdnRouteJ.spellT j p l)) := by
  intro face
  exact R5StarTdmRouteRegistration.regular_route_free fam nonF notEven notZ
    u hu e _ face (route_ordinary_head j p l ordinary notReset notLaunch f)

end Tile.Section4.Round3.R5StarTdnRouteReceiving

#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.actual_receiving_domain
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.actual_receiving_domain
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.actual_no_shear_launch
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.actual_no_shear_launch
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.route_actual
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_actual
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.route_owned
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_owned
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.route_old
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_old
#check Tile.Section4.Round3.R5StarTdnRouteReceiving.route_mem_star
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_mem_star
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.route_input
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_input
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.source_entry
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.source_entry
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.route_same
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.route_same
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.component_route
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.component_route
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.station_lo3_same
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.station_lo3_same
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.component_lo3
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.component_lo3
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_owned
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_owned
#check Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_mem_star
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_mem_star
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_input
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.firstLO3_input
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.trv_tdn_query_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.trv_tdn_query_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.lift1_tdn_query_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.lift1_tdn_query_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.copy_ne_tdn
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.copy_ne_tdn
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.tdm_ne_tdn
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.tdm_ne_tdn
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.dly_boundary_ne_native
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.dly_boundary_ne_native
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.N_ne_native
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.N_ne_native
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.f_route
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.f_route
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.f_lo3
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.f_lo3
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.N_route_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.N_route_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.N_lo3_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.N_lo3_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.seam_route_label_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.seam_route_label_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.seam_lo3_label_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.seam_lo3_label_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.regular_nonF_ordinary_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.regular_nonF_ordinary_ne

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)
open Tile.Section4.U4

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label f (TdnStructuralCore.lo j p 3))) :
    u = FrozenFrames.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String) (owned : u ∈ R5Inventory.r5Inventory.stock)
      (face : u zm = some (FrozenFrames.label f (TdnStructuralCore.lo j p 3))) :
      u = FrozenFrames.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mp owned
    rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (R5StarTdnLo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨prior,_⟩ | fresh
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp prior with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = P5ForkReplacementDesign.outputDir side
      · rw [output,P5SeamRepair.seamFork_output,Option.some.injEq] at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [P5SeamRepair.seamFork_off_output side q zm output] at face
        have owned : P5ForkReplacementDesign.oldFork side q ∈
            (R5Inventory.r5Inventory.family (.z10b side)).stock := by
          change P5ForkReplacementDesign.oldFork side q ∈ (FrozenFrames.family side Z10BStructural.base).stock
          exact P5SeamRepair.oldFork_mem_framed_base side q
        exact (R5StarTdnLo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim
end Tile.Section4.Round3.R5StarTdnRouteReceiving
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.star_lo3
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.star_lo3


/-!
CP62 complementary non-F route branches. Source-only extension of the exact
the source analysis candidate above, at the same 2e03d6067f6f31638651478071a1ea5a0f982d3c pin.
LEAN_UNCOMPILED. The Q6E reset receiving exclusion is intentionally NOT assumed
or declared. The last theorem reduces the original face to its exact source
generator equation. No whole-star/raw registration theorem is added.
-/
namespace Tile.Section4.Round3.R5StarTdnRouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR inLabR spellT)
open TdnStructuralCore (Pass)
open R5SpellFaithful (NotShear Shallow)
open OwnedCore OwnedFamHeads
open OwnedFamGroupA OwnedFamGroupB OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drp_grammar q6d_grammar)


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
    HeadIn extraHeads (FrozenFrames.label f (TdnStructuralCore.resetStart j p)) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  unfold TdnStructuralCore.resetStart TdnStructuralCore.keyName
  split <;> cases p <;>
    simp only [TdnStructuralCore.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
  all_goals repeat (first | exact StemIn.lit (by decide) | apply StemIn.append)

private theorem shear_head (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn extraHeads (FrozenFrames.label f (spellT j p (.shear l k))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  dsimp only [spellT, TdnStructuralCore.shearSpelling]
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
    (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a) : Away a := by
  rcases (Z10BStructuralCore.mem_core_stock t).mp ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,source,hs,rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact Away.of_head
      (by tdn_route_sep OwnedZ10B.oddHeads against extraHeads)
      (OwnedG2Present.oddPresents s b q source hs e g hg)
  · obtain ⟨r,rfl,_⟩ := (Q6StructuralWorkingReset.mem_fibre_iff e a t).mp
      (Family.mem_fibre.mpr ⟨ht,face⟩)
    rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e a face with
      ⟨m,rfl⟩ | rfl | rfl
    · dsimp only [Q6StructuralWorkingReset.namespaceReset]; tdn_route_away
    · dsimp only [Q6StructuralWorkingReset.resetEntry]; tdn_route_away
    · dsimp only [Q6StructuralWorkingReset.returnEntry]; tdn_route_away
  · change t ∈ Q6StructuralReturn.recipe.family.stock at ht
    rw [Q6StructuralIndex.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    cases port <;> dsimp only [Q6StructuralReturn.spell,Q6StructuralReturn.lab] <;>
      tdn_route_away
  · obtain ⟨r,rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    cases port with
    | launch =>
      exact Away.of_head
        (by tdn_route_sep P5TOwnClass.HP5 against extraHeads)
        (P5TOwnClass.probe_headIn _)
    | _ =>
      dsimp only [Q6StructuralSealLN.spell,Q6StructuralSealLN.oddNamespace,
        Q6StructuralWorkingReset.resetEntry,Q6StructuralWorkingReset.returnExit]
      tdn_route_away
  · exact Away.of_head (by tdn_route_sep P5TOwnClass.HP5 against extraHeads)
      (P5TOwnClass.station_headIn t ht e a face)
  · exact Away.of_head (by tdn_route_sep P5TOwnClass.HP5 against extraHeads)
      (P5TOwnClass.reset_headIn t ht e a face)

private theorem z10_extra_free (jf : Fin 4) :
    Free (HeadIn extraHeads) (R5Inventory.r5Inventory.family (.z10b jf)) := by
  intro t ht e a face incoming
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨base,source,render⟩ := R5LabelOwnershipR1Z10B.installed_sound jf i e a face
  have away : Away base := by
    rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Away.of_stem (by tdn_route_sep R5StarQ6EvenStationForeign.SDe against extraHeads)
        (R5StarQ6EvenStationForeign.seed_stem _ (Family.gen_mem_stock _ i) _ base hi)
    · exact Away.of_stem (by tdn_route_sep R5StarQ6EvenStationForeign.SDe against extraHeads)
        (R5StarQ6EvenStationForeign.drop_stem _ (Family.gen_mem_stock _ i) _ base hi)
    · exact z10_core_extra _ (Family.gen_mem_stock _ i) _ base hi
  have framed : HeadIn extraHeads (FrozenFrames.label jf base) := by
    rw [render]
    exact incoming
  exact (away.append (FrozenFrames.suffix jf)).outside framed

private theorem regular_extra_free (fam : R5Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k) (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k) :
    Free (HeadIn extraHeads) (R5Inventory.r5Inventory.family fam) := by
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
    (hu : u ∈ (R5Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (TdnStructuralCore.resetStart j p)) := by
  intro face
  exact z10_extra_free jf u hu e _ face (reset_head j p f)

theorem z10b_shear_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (spellT j p (.shear l k))) := by
  intro face
  exact z10_extra_free jf u hu e _ face (shear_head j p l k f)

private theorem key_avoids (c : Char) (hc : c = ']' ∨ c = 'e') (j : Pass) :
    c ∉ (TdnStructuralCore.keyName j).toList := by
  have literalTDN : c ∉ ("TDN" : String).toList := by rcases hc with rfl | rfl <;> decide
  have literalLand : c ∉ ("Q6SER-land" : String).toList := by rcases hc with rfl | rfl <;> decide
  have nondigit : c.isDigit ≠ true := by rcases hc with rfl | rfl <;> decide
  unfold TdnStructuralCore.keyName
  split
  · rw [String.toList_append]
    intro member
    rcases List.mem_append.mp member with member | member
    · exact literalTDN member
    · exact nondigit (R5SpellFaithful.digits_isDigit (j.val+1) c (by simpa using member))
  · exact literalLand

private theorem key_length (j : Pass) : 2 ≤ (TdnStructuralCore.keyName j).toList.length := by
  unfold TdnStructuralCore.keyName
  split
  · rw [String.toList_append,List.length_append]
    have h : ("TDN" : String).toList.length = 3 := by decide
    rw [h]
    omega
  · decide

private theorem ordinary_keyed (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    ∃ base, spellT j p l = base ++ TdnStructuralCore.keyName j := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellT,TdnStructuralRoute.tailEdge,TdnStructuralRoute.tailFork,
      TdnStructuralRoute.lowerStart,TdnStructuralRoute.lowerEdge,TdnStructuralRoute.westIn,
      TdnStructuralRoute.westEdge,TdnStructuralRoute.westArrive,TdnStructuralRoute.upperStart,
      TdnStructuralRoute.headEdge,TdnStructuralRoute.routeLabel,TdnStructuralRoute.keyed]
    exact ⟨_,rfl⟩

private theorem ordinary_closed_ne {a : String} (closed : Q6ESourceLabels.Closed a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    FrozenFrames.label jf a ≠ FrozenFrames.label f (spellT j p l) := by
  intro equal
  have sourceSafe : R5StarTrvComponentOrient.FrameSafe a := Or.inl closed
  have querySafe := R5StarTdnComponentOrient.route_fs j p l
    (R5SpellFaithful2.shallow_of_notShear ordinary)
  have same := (R5StarTrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  have nonempty : (TdnStructuralCore.keyName j).toList ≠ [] := by
    intro empty
    have length := key_length j
    rw [empty] at length
    simp only [List.length_nil] at length
    omega
  unfold Q6ESourceLabels.Closed at closed
  rw [same,form,String.toList_append,List.getLast?_append_of_ne_nil _ nonempty] at closed
  exact key_avoids ']' (Or.inl rfl) j (List.mem_of_getLast? closed)

private theorem ordinary_side0_ne (a : String)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    FrozenFrames.label jf (a ++ "#side0") ≠ FrozenFrames.label f (spellT j p l) := by
  intro equal
  have sourceSafe : R5StarTrvComponentOrient.FrameSafe (a ++ "#side0") :=
    R5StarTrvComponentOrient.fs_append a "#side0" (by decide) (by decide)
  have querySafe := R5StarTdnComponentOrient.route_fs j p l
    (R5SpellFaithful2.shallow_of_notShear ordinary)
  have same := (R5StarTrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  rw [form] at same
  have sourceSecond : (a ++ "#side0").toList.reverse[1]? = some 'e' := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by decide : 1 < ("#side0" : String).toList.reverse.length)] <;>
      decide
  have querySecond : (base ++ TdnStructuralCore.keyName j).toList.reverse[1]? =
      (TdnStructuralCore.keyName j).toList.reverse[1]? := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by rw [List.length_reverse]; have := key_length j; omega)]
  have second := congrArg (fun s : String => s.toList.reverse[1]?) same
  rw [sourceSecond,querySecond] at second
  exact key_avoids 'e' (Or.inr rfl) j
    (List.mem_reverse.mp (List.mem_of_getElem? second.symm))

theorem q6e_ordinary_ne (jf : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily jf).Index) (e : Direction 3)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily jf).gen i e ≠
      some (FrozenFrames.label f (spellT j p l)) := by
  intro equal
  obtain ⟨t,ht,d,a,face,render⟩ := Q6ESourceLabels.family_face jf i e _ equal
  rcases Q6ESourceLabels.base_closed t ht d a face with closed | ⟨b,rfl⟩
  · exact ordinary_closed_ne closed j p l ordinary notReset notLaunch jf f render.symm
  · exact ordinary_side0_ne b j p l ordinary notReset notLaunch jf f render.symm

private theorem ordinary_stem_ne {P : List String} {a : String}
    (sep : ∀ h ∈ P, Sep h R5StarTdmRouteRegistration.route_ordinary_heads)
    (source : StemIn P a) (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch)
    (jf f : Fin 4) :
    FrozenFrames.label jf a ≠ FrozenFrames.label f (spellT j p l) := by
  intro equal
  have incoming := route_ordinary_head j p l ordinary notReset notLaunch f
  rw [← equal] at incoming
  exact not_headIn_of_stemIn sep (source.append (FrozenFrames.suffix jf)) incoming

open Q6ESourceLabels in
private theorem q6_closed (g : Q6StructuralReader.Label) :
    Q6ESourceLabels.Closed (Q6StructuralSpelling.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.northPortSpell,Q6StructuralSpelling.northBase]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,Q6StructuralSpelling.guidePortSpell]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

open Q6ESourceLabels in
private theorem seal_closed (port : Q6StructuralSealLN.Port) :
    Q6ESourceLabels.Closed (Q6StructuralSealLN.spell port) := by
  cases port with
  | launch => exact (Q6ESourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Q6StructuralSealLN.spell,Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,Q6StructuralWorkingReset.returnExit]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

private theorem z10_core_ordinary_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    FrozenFrames.label jf a ≠ FrozenFrames.label f (spellT j p l) := by
  rcases (Z10BStructuralCore.mem_core_stock t).mp ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,source,hs,rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (q6_closed g) j p l ordinary notReset notLaunch jf f
  · obtain ⟨r,rfl,_⟩ := (Q6StructuralWorkingReset.mem_fibre_iff e a t).mp
      (Family.mem_fibre.mpr ⟨ht,face⟩)
    exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.coreE) (by decide)
      (R5StarQ6EvenStationForeign.wr_stem r e a face) j p l ordinary notReset notLaunch jf f
  · change t ∈ Q6StructuralReturn.recipe.family.stock at ht
    rw [Q6StructuralIndex.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.coreE) (by decide)
      (R5StarQ6EvenStationForeign.return_stem port) j p l ordinary notReset notLaunch jf f
  · obtain ⟨r,rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (seal_closed port) j p l ordinary notReset notLaunch jf f
  · rcases Q6ESourceLabels.probeStation_shape t ht e a face with shaped | ⟨base,_,rfl⟩
    · exact ordinary_closed_ne shaped.2 j p l ordinary notReset notLaunch jf f
    · exact ordinary_side0_ne base j p l ordinary notReset notLaunch jf f
  · exact ordinary_closed_ne (Q6ESourceLabels.reset_shaped t ht e a face).2
      j p l ordinary notReset notLaunch jf f

theorem z10b_ordinary_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (spellT j p l)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp hu
  obtain ⟨a,source,render⟩ := R5LabelOwnershipR1Z10B.installed_sound jf i e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.SDe) (by decide)
      (R5StarQ6EvenStationForeign.seed_stem _ (Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.SDe) (by decide)
      (R5StarQ6EvenStationForeign.drop_stem _ (Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact z10_core_ordinary_ne _ (Family.gen_mem_stock _ i) _ a hi
      j p l ordinary notReset notLaunch jf f render

theorem nonF_ordinary_ne (fam : R5Inventory.Fam) (nonF : ∀ k, fam ≠ .f k)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (spellT j p l)) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Family.mem_stock.mp hu
    exact q6e_ordinary_ne jf i e j p l ordinary notReset notLaunch f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_ordinary_ne jf u hu e j p l ordinary notReset notLaunch f
  exact regular_nonF_ordinary_ne fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e j p l ordinary notReset notLaunch f

theorem q6e_shear_ne (jf : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily jf).Index)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily jf).gen i e ≠
      some (FrozenFrames.label f (spellT j p (.shear l k))) := by
  intro equal
  obtain ⟨head,member,tail,shape⟩ := Q6ESourceLabels.family_stem jf i e _ equal
  have all : ∀ h ∈ Q6ESourceLabels.stemsC,
      Sep (String.ofList h) ["c43-r1-shear[tdn,"] := by decide
  have incoming : HeadIn ["c43-r1-shear[tdn,"]
      (FrozenFrames.label f (spellT j p (.shear l k))) := by
    apply HeadIn.append
    apply HeadIn.of_stemIn
    dsimp only [spellT,TdnStructuralCore.shearSpelling]
    repeat (first | (closed_goal; exact StemIn.lit (by decide)) | apply StemIn.append)
  exact not_headIn_of_sep (all head member) (by rw [← shape]; exact incoming)

theorem nonF_shear_ne (fam : R5Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (spellT j p (.shear l k))) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Family.mem_stock.mp hu
    exact q6e_shear_ne jf i e j p l k f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_shear_ne jf u hu e j p l k f
  intro face
  exact regular_extra_free fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (shear_head j p l k f)

private theorem nonQ6E_reset_ne (fam : R5Inventory.Fam)
    (nonF : ∀ jf, fam ≠ .f jf) (notEven : ∀ jf, fam ≠ .q6e jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (TdnStructuralCore.resetStart j p)) := by
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_reset_ne jf u hu e j p f
  intro face
  exact regular_extra_free fam nonF notEven (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (reset_head j p f)

/-- Actual original receiving entry, all nonreset branches. -/
theorem nonF_nonreset_ne (fam : R5Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    u (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellT j p (inLabR en))) := by
  by_cases ordinary : NotShear (inLabR en)
  · exact nonF_ordinary_ne fam nonF u hu _ j p (inLabR en)
      ordinary notReset (actual_not_launch en hen) f
  cases label : inLabR en with
  | shear l k =>
    simpa only [label] using nonF_shear_ne fam nonF u hu
      (R5StarTrvStationOrient.rot f en.ind) j p l k f
  | missing =>
    have impossible : False := by
      simpa only [label,Shallow] using (actual_receiving_domain en hen).1
    exact impossible.elim
  | _ => exact (ordinary (by simp only [label,NotShear])).elim

/-- Complete complementary reduction. The surviving equation is literally the
DS-owned sourceFamily reset query, with its original same-u generator witness.
No missing result is assumed and no whole-stock exclusion is claimed. -/
theorem nonF_route_residual (fam : R5Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellT j p (inLabR en)))) :
    ∃ jf : Fin 4, fam = .q6e jf ∧ inLabR en = .resetStart ∧ en.ind = ym ∧
      ∃ i : (R5Q6Lo3Q6EStructural.sourceFamily jf).Index,
        u = (R5Q6Lo3Q6EStructural.sourceFamily jf).gen i ∧
        (R5Q6Lo3Q6EStructural.sourceFamily jf).gen i (R5StarTrvStationOrient.rot f ym) =
          some (FrozenFrames.label f (TdnStructuralCore.resetStart j p)) := by
  by_cases reset : inLabR en = .resetStart
  · have entry := R5StarTdmRouteRegistration.reset_entry_eq en hen reset
    have direction : en.ind = ym := by rw [entry] <;> rfl
    have resetFace : u (R5StarTrvStationOrient.rot f ym) =
        some (FrozenFrames.label f (TdnStructuralCore.resetStart j p)) := by
      simpa only [direction,reset,spellT] using face
    by_cases even : ∃ jf, fam = .q6e jf
    · obtain ⟨jf,rfl⟩ := even
      change u ∈ (R5Q6Lo3Q6EStructural.sourceFamily jf).stock at hu
      obtain ⟨i,source⟩ := Family.mem_stock.mp hu
      refine ⟨jf,rfl,reset,direction,i,source.symm,?_⟩
      rw [source]
      exact resetFace
    · exact (nonQ6E_reset_ne fam nonF (by intro jf h; exact even ⟨jf,h⟩)
        u hu (R5StarTrvStationOrient.rot f ym) j p f resetFace).elim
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

end Tile.Section4.Round3.R5StarTdnRouteReceiving.CatalogueComplement

namespace Tile.Section4.Round3.R5StarTdnRouteReceiving
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

/-- The remaining catalogue reset equation is exactly the checked original
Q6E source-generator receiving exclusion. No caller residual is required. -/
theorem nonF_route_ne (fam : R5Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
    (hen : en ∈ actualE) (f : Fin 4) :
    u (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en))) := by
  intro face
  obtain ⟨jf,_,_,_,i,_,reset⟩ :=
    CatalogueComplement.nonF_route_residual fam nonF u hu j p en hen f face
  exact R5StarQ6ETdnReset.q6e_tdn_reset_ne jf f j p i reset

/-- An actual original route receiving entry identifies the entire physical
receiver in the repaired stock, with its original pass/parity and frame. -/
theorem star_route (j : TdnStructuralCore.Pass) (p : Bool)
    (en : R5TdnRouteJ.EntR) (hen : en ∈ actualE) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en)))) :
    u = FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) := by
  have old (u : PhysicalTile 3 String) (owned : u ∈ R5Inventory.r5Inventory.stock)
      (face : u (R5StarTrvStationOrient.rot f en.ind) =
        some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en)))) :
      u = FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) := by
    obtain ⟨fam,member⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mp owned
    rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (nonF_route_ne fam (by intro jf same; cases same; exact nonF)
        u member j p en hen f face).elim
    · exact f_route j p en hen f frame u member face
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨prior,_⟩ | fresh
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp prior with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : R5StarTrvStationOrient.rot f en.ind =
          P5ForkReplacementDesign.outputDir side
      · rw [output,P5SeamRepair.seamFork_output,Option.some.injEq] at face
        exact (seam_route_label_ne (side+2) q j p en hen f face).elim
      · rw [P5SeamRepair.seamFork_off_output side q _ output] at face
        have owned : P5ForkReplacementDesign.oldFork side q ∈
            (R5Inventory.r5Inventory.family (.z10b side)).stock := by
          change P5ForkReplacementDesign.oldFork side q ∈ (FrozenFrames.family side Z10BStructural.base).stock
          exact P5SeamRepair.oldFork_mem_framed_base side q
        exact (nonF_route_ne (.z10b side) (by intro jf same; cases same)
          _ owned j p en hen f face).elim
  · exact (N_route_ne j p en hen f u fresh face).elim
end Tile.Section4.Round3.R5StarTdnRouteReceiving
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.nonF_route_ne
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.nonF_route_ne
#check @Tile.Section4.Round3.R5StarTdnRouteReceiving.star_route
#print axioms Tile.Section4.Round3.R5StarTdnRouteReceiving.star_route
