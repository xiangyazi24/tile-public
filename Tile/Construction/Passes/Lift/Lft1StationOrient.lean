/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.TrvStationOrient

/-!
# Orientation of the LIFT_1 stations

The LIFT_1 station tiles of `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily` are the
entries `en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b (written s b)` of the sheared local
station of shape `(p, b, written s b)`, spelled in the context `(p, s, b)`:
`strTile p s b en = relabel (spellC p s b) en.t`
(`Tile.Construction.Passes.Lift.Lift1J.shearedStationPiece_eq`).

* `face_out`: in the reference system of `Tile.Construction.Passes.Lift.Lift1J`, every labelled face
  of an entry other than its receiving face points against the receiving face `dirG γ` of its label.
* `face_canon`: every face label of an entry is canonical
  (`Tile.Construction.Passes.Delay.SpellFaithful2.CanonB`).
* `strTile_endsBr`: every LIFT_1 station label ends in `]`.
* `strTile_mem_station`, `mem_station_cases`: the station tiles are exactly the entry tiles.

The LIFT_1 spelling is injective on canonical labels
(`Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj` with the codebooks proved in
`Tile.Construction.Family.FStationCodebook`).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State written step)
open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort transitionOf)
open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG recv_in
  dirG_tag_nonpriv allShapes mem_stockG_ctx inFace_some spellG_comp_tag shearedStationPiece_eq
  ents_map Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)
open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapes p b (written s b)).ent en hen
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
      · rw [hln, (recv_in p s b (allShapes p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

/-- The String tile of a LIFT_1 station entry. -/
def strTile (p : Parity) (s : State) (b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellC p s b) en.t

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapes p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

/-! ## Every LIFT_1 station label ends in `]` -/

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

/-! ## The LIFT_1 station tiles are the entry tiles -/

theorem strTile_mem_station (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) :
    strTile p s b en ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.stock := by
  have hm : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, strTile p s b en) ∈
      Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b := by
    rw [shearedStationPiece_eq, ← ents_map, List.map_map]
    exact List.mem_map.mpr ⟨en, hen, rfl⟩
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
  change ((Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b)[j]'hj).2 = _
  exact congrArg Prod.snd hget

theorem stationTile_cases (i : Tile.Construction.Passes.Lift.Lft1Shear.StationIndex) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧
      Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.gen i = strTile p s b en := by
  obtain ⟨x, j⟩ := i
  have key : ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece x.1 x.2.1
      x.2.2, ∃ en,
      en ∈ ents x.1 x.2.2 (written x.2.1 x.2.2) ∧ m.2 = strTile x.1 x.2.1 x.2.2 en := by
    intro m hm
    rw [shearedStationPiece_eq, ← ents_map, List.map_map] at hm
    obtain ⟨en, hen, he⟩ := List.mem_map.mp hm
    exact ⟨en, hen, (congrArg Prod.snd he).symm⟩
  obtain ⟨en, hen, he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨_, _, _, en, hen, he⟩

theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.stock) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧ t = strTile p s b en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact stationTile_cases i

end Tile.Construction.Passes.Lift.Lft1StationOrient

#print axioms Tile.Construction.Passes.Lift.Lft1StationOrient.face_out
#print axioms Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon
#print axioms Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station
#print axioms Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases
