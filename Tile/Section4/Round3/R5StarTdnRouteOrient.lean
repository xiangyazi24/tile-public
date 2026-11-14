/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdnStationOrient

/-!
# Orientation of the TDN keyed routes

The tiles of `TdnStructuralRoute.shearedRouteFamily` are the role tiles
`shearedRoleTile j p r = relabel (spellT j p) (roleTileL r)` (`R5TdnRouteJ.roleTileL_spell`), and
every role tile is the tile of an entry of the fixed route blocks (`R5TdnRouteJ.blocks_roles`,
every role occurring in the two-station order `TdmStructuralRouteOrder.shearedRole_mem_two`):
`mem_route_cases`, with `rTile j p en = relabel (spellT j p) en.t`.

* `RecvTR L d`: `L` is the TDN spelling, in some context `(j, p)`, of the receiving label of a
  route block entry whose receiving face is `d`.  `recvTR_functional` (`spellT_inj` and the
  distinct receiving labels of the blocks).
* **`route_oriented`**: every route entry tile is `OrientedBy RecvTR` on its receiving face (the
  block face grammar `FaceR`: every producing face points against the receiving face of the next
  entry).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnRouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Section4.Round3.R5Lift1J (relabel)
open Tile.Section4.Round3.R5Lift1RouteJ (LR)
open Tile.Section4.Round3.R5TdnRouteJ (EntR allE inLabR inFaceR faces_all nodup_all spellT
  roleTileL)
open Tile.Section4.U4.TdmStructuralRouteShear (ShearedRole)
open Tile.Section4.Round3.R5StarFOrientCore (OrientedBy Functional)

/-- The String tile of a TDN route block entry in the context `(j, p)`. -/
def rTile (j : Pass) (p : Bool) (en : EntR) : PhysicalTile 3 String := relabel (spellT j p) en.t

/-- `L` is a TDN route label received on `d`. -/
def RecvTR (L : String) (d : Direction 3) : Prop :=
  ∃ (j : Pass) (p : Bool) (en : EntR), en ∈ allE ∧ spellT j p (inLabR en) = L ∧ en.ind = d

theorem inLab_shallow (en : EntR) (hen : en ∈ allE) : R5SpellFaithful.Shallow (inLabR en) :=
  R5SpellFaithful2.allE_shallow en hen en.ind _ (inFaceR en (faces_all en hen).1)

theorem inLabR_inj {en en' : EntR} (hen : en ∈ allE) (hen' : en' ∈ allE)
    (h : inLabR en = inLabR en') : en = en' :=
  List.inj_on_of_nodup_map nodup_all hen hen' h

theorem recvTR_functional : Functional RecvTR := by
  rintro L d d' ⟨j, p, en, hen, rfl, rfl⟩ ⟨j', p', en', hen', he, rfl⟩
  obtain ⟨-, -, hl⟩ := R5SpellFaithful2.spellT_inj j j' p p' _ _ (inLab_shallow en hen)
    (inLab_shallow en' hen') he.symm
  rw [inLabR_inj hen hen' hl]

/-- **Every TDN route entry tile is oriented on its receiving face.** -/
theorem route_oriented (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvTR (rTile j p en) en.ind := by
  obtain ⟨hin, hface⟩ := faces_all en hen
  constructor
  · intro L h
    change (en.t en.ind).map (spellT j p) = some L at h
    rw [inFaceR en hin, Option.map_some, Option.some.injEq] at h
    exact ⟨j, p, en, hen, h, rfl⟩
  · intro e L h he
    change (en.t e).map (spellT j p) = some L at h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [hb] at h; cases h
    · exact absurd hind he
    · rw [hl, Option.map_some, Option.some.injEq] at h
      refine ⟨j, p, n, hn, h, ?_⟩
      rw [he', Direction.opposite_opposite]

theorem in_some (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    (rTile j p en en.ind).isSome = true := by
  change ((en.t en.ind).map (spellT j p)).isSome = true
  rw [Option.isSome_map]
  exact (faces_all en hen).1

/-! ## The route tiles are the block entry tiles -/

theorem role_ent (r : ShearedRole) : ∃ en ∈ allE, en.t = roleTileL r := by
  have hr := Tile.Section4.U4.TdmStructuralRouteOrder.shearedRole_mem_two r
  rw [R5TdnRouteJ.shearedRoleOrder_blocks 1] at hr
  obtain ⟨hT, hLo, hW, hH⟩ := R5TdnRouteJ.blocks_roles
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := R5TdnRouteJ.sub_allE
  have key : ∀ (L : List ShearedRole) (E : List EntR), E.map EntR.t = L.map roleTileL →
      (∀ x ∈ E, x ∈ allE) → r ∈ L → ∃ en ∈ allE, en.t = roleTileL r := by
    intro L E hE hs hrL
    have hm : roleTileL r ∈ E.map EntR.t := hE ▸ List.mem_map_of_mem hrL
    obtain ⟨en, hen, he⟩ := List.mem_map.mp hm
    exact ⟨en, hs en hen, he⟩
  simp only [List.replicate_one, List.flatten_singleton, List.mem_append] at hr
  rcases hr with ((((h | h) | h) | (h | h)) | h)
  · exact key _ _ hT sT h
  · exact key _ _ (hLo true) sLt h
  · exact key _ _ hW sW h
  · exact key _ _ (hLo false) sLf h
  · exact key _ _ hW sW h
  · exact key _ _ hH sH h

/-- **Every TDN route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ TdnStructuralRoute.shearedRouteFamily.stock) :
    ∃ j p en, en ∈ allE ∧ t = rTile j p en := by
  obtain ⟨⟨⟨j, p⟩, r⟩, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨en, hen, he⟩ := role_ent r
  refine ⟨j, p, en, hen, ?_⟩
  change TdnStructuralRoute.shearedRoleTile j p r = _
  rw [← R5TdnRouteJ.roleTileL_spell, rTile, he]

end Tile.Section4.Round3.R5StarTdnRouteOrient

#print axioms Tile.Section4.Round3.R5StarTdnRouteOrient.route_oriented
#print axioms Tile.Section4.Round3.R5StarTdnRouteOrient.recvTR_functional
#print axioms Tile.Section4.Round3.R5StarTdnRouteOrient.mem_route_cases
