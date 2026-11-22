/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Probe.SpellFaithful3
import Tile.Construction.Family.FOrientCore
import Tile.Construction.Family.F0Tdn

/-!
# Orientation of the TDN stations, guides and forks

The TDN station tiles (`Tile.Construction.Passes.Tdn.Station.shearedStationFamily`: outer-sheared
station moves and both seven-tile bridge chains), the guide tiles
(`Tile.Construction.Passes.Tdn.GuideFork.guideFamily`) and the fork tiles (`forkFamily`) are the
entries `en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b` of the local station of shape `(p,
b)`, spelled in the context `(j, p, b)`: `strTile j p b en = relabel (spellN j p b) en.t`
(`mem_station_cases`, from `Tile.Construction.Passes.Tdn.StructJ.srcStation_eq` and its pieces).

* `face_out`: every labelled face of an entry other than its receiving face points against the
  receiving face `dirG γ` of its label.
* `RecvN L d`: `L` is the TDN spelling of a canonical TDN station label received on `d`;
  `recvN_functional` (`Tile.Construction.Probe.SpellFaithful3.spellN_inj`).
* **`station_oriented`**: every station entry tile is `OrientedBy RecvN` on its receiving face.

No `sorry`, `axiom` or `native_decide`; `decide` only on the positions of the four fixed local
station shapes.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN
  dirG_tag_nonpriv mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN
  bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map spellG_comp_tag)
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab inFace_some
    LL
  guidePieceL forkTileL MoveL)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

/-! ## Entry tiles -/

/-- The String tile of a TDN station entry. -/
def strTile (j : Pass) (p b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellN j p b) en.t

theorem strTile_eq (j : Pass) (p b : Bool) (en : Ent) :
    strTile j p b en = relabel spellG (relabel (tag j p b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesN p b).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in j p b (allShapesN p b) n hn).2]
        exact he'
      · rw [dirG_tag_nonpriv _ _ _ _ hp]
        exact he'

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

theorem in_some (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    (strTile j p b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesN p b).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

/-! ## The receiving-direction relation of the TDN stations -/

/-- `L` is a TDN station label received on `d`. -/
def RecvN (L : String) (d : Direction 3) : Prop :=
  ∃ γ, Tile.Construction.Probe.SpellFaithful3.CanonN γ = true ∧ spellG γ = L ∧ dirG γ = d

theorem recvN_functional : Functional RecvN := by
  rintro L d d' ⟨γ, hγ, rfl, rfl⟩ ⟨γ', hγ', he, rfl⟩
  rw [Tile.Construction.Probe.SpellFaithful3.spellN_inj γ γ' hγ hγ' he.symm]

/-- **Every TDN station entry tile is oriented on its receiving face.** -/
theorem station_oriented (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    OrientedBy RecvN (strTile j p b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesN p b).ent en hen).1
    have hγ' : γ = tag j p b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact ⟨_, face_canon j p b en hen en.ind _ (by simp only [relabel, hin, Option.map_some]),
      rfl, (recv_in j p b (allShapesN p b) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out j p b en hen e γ hγ he
    refine ⟨γ, face_canon j p b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

/-! ## The TDN station, guide and fork tiles are the entry tiles -/

theorem stationN_ent (j : Pass) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellN j p b) m.2 = strTile j p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

theorem ordered_sub (p b : Bool) (m : MoveL) (hm : m ∈ orderedStationN p b) : m ∈ stationN p b := by
  unfold stationN
  exact List.mem_append_left _ (List.mem_append_left _ hm)

theorem moved_mem (p b : Bool) (m : MoveL) (hm : m ∈ nativeStationN p b) :
    outerBaseMoveN p b m ∈ orderedStationN p b := by
  unfold orderedStationN
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  split_ifs <;> simp

theorem north_at (p b : Bool) : ∃ m ∈ nativeStationN p b, m.1 = northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem return_at (p b : Bool) :
    ∃ m ∈ nativeStationN p b, m.1 = returnAfter p ∧ m.1 ≠ northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem bridge_mem (p b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    ∃ m ∈ stationN p b, m.2 = bridgeTileN p b c k := by
  cases c with
  | north =>
    obtain ⟨m, hm, hpos⟩ := north_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
        bridgeTileN p b .north k),
      ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | returning =>
    obtain ⟨m, hm, hpos, hne⟩ := return_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
      bridgeTileN p b .returning k), ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_neg hne, if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

theorem base_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.stationBaseFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨⟨⟨j, p⟩, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm := List.getElem_mem i.isLt
  change _ ∈ (Tile.Construction.Passes.Tdn.Station.nativeStation j p b).map
    (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b) at hm
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Tdn.StructJ.nativeStation_eq] at hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
  rw [Tile.Construction.Passes.Tdn.StructJ.outerBaseMove_relabel] at he
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p b _ (ordered_sub p b _ (moved_mem p b m0 hm0))
  refine ⟨j, p, b, en, hen, ?_⟩
  change ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b)[i.val]'i.isLt).2 = _
  rw [← hen', ← he]
  rfl

theorem bridge_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨⟨⟨j, p⟩, b⟩, c, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨m, hm, hmt⟩ := bridge_mem p b c k
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p b m hm
  refine ⟨j, p, b, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdn.Station.bridgeTile j p b c k = _
  rw [← hen', hmt, Tile.Construction.Passes.Tdn.StructJ.bridgeTile_relabel]

theorem guide_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  rw [Tile.Construction.Passes.Tdn.GuideFork.guideFamily_stock] at ht
  obtain ⟨⟨j, p⟩, -, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  have hg : (Tile.Construction.Passes.Tdm.North.point
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
      GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (j, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i)) ∈
            Tile.Construction.Passes.Tdn.StructJ.srcGuide j p :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  rw [Tile.Construction.Passes.Tdn.StructJ.guide_eq j p false] at hg
  obtain ⟨m0, hm0, he⟩ := List.mem_map.mp hg
  have hm0' : m0 ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_left _ (List.mem_append_right _ hm0)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p false m0 hm0'
  refine ⟨j, p, false, en, hen, ?_⟩
  rw [← hen']
  exact (congrArg Prod.snd he).symm

theorem fork_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨j, p⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm : ((pos 31 1 0 : Position 3), forkTileL) ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p false _ hm
  refine ⟨j, p, false, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = _
  rw [← hen', Tile.Construction.Passes.Tdn.StructJ.fork_eq j p false]

/-- **Every TDN station, guide and fork tile is a station entry tile.** -/
theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  rcases ht with ht | ht | ht
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact base_cases t ht
    · exact bridge_cases t ht
  · exact guide_cases t ht
  · exact fork_cases t ht

end Tile.Construction.Passes.Tdn.StationOrient

#print axioms Tile.Construction.Passes.Tdn.StationOrient.station_oriented
#print axioms Tile.Construction.Passes.Tdn.StationOrient.recvN_functional
#print axioms Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases
