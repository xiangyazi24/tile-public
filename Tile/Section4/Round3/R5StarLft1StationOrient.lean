/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTrvStationOrient

/-!
# Orientation of the LIFT_1 stations

The LIFT_1 station tiles of `LiftLft1R5Shear.shearedStationFamily` are the entries
`en ∈ R5Lift1J.ents p b (written s b)` of the sheared local station of shape
`(p, b, written s b)`, spelled in the context `(p, s, b)`:
`strTile p s b en = relabel (spellC p s b) en.t` (`R5Lift1J.shearedStationPiece_eq`).

* `face_out`: in the reference system of `R5Lift1J`, every labelled face of an entry other
  than its receiving face points against the receiving face `dirG γ` of its label.
* `face_canon`: every face label of an entry is canonical (`R5SpellFaithful2.CanonB`).
* `strTile_endsBr`: every LIFT_1 station label ends in `]`.
* `strTile_mem_station`, `mem_station_cases`: the station tiles are exactly the entry tiles.

The LIFT_1 spelling is injective on canonical labels (`R5SpellFaithful2.spellG_inj` with the
codebooks proved in `R5StarFStationCodebook`).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control (State written step)
open Tile.Section4.U4.LiftLft1R5Spelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort transitionOf)
open Tile.Section4.Round3.R5Lift1J (GLab spellG spellC baseL spellW tag ents dirG recv_in
  dirG_tag_nonpriv allShapes mem_stockG_ctx inFace_some spellG_comp_tag shearedStationPiece_eq
  ents_map Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)
open Tile.Section4.Round3.R5StarTrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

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
    (h : relabel (tag p s b) en.t e = some γ) : R5SpellFaithful2.CanonB γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (R5SpellFaithful2.ents_okL p b (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact R5SpellFaithful2.tag_canon p s b l h2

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

theorem base_endsBr (p : Parity) (s : State) (b : Bool) (l : LL) (hl : R5SpellFaithful2.okL l = true)
    (hs : ∀ l' k, l ≠ .shear l' k) : EndsBr (spellC p s b l) := by
  cases l with
  | guide g => exact guidePort_endsBr _ _ _
  | reset => exact reset_endsBr _ _
  | shear l k => exact absurd rfl (hs l k)
  | missing => exact absurd hl (by simp [R5SpellFaithful2.okL])
  | lo nxt n => exact northPort_endsBr (.lo p (if nxt then step s b else s) n)
  | ln e => exact northPort_endsBr (.ln p s e)
  | bi => exact northPort_endsBr (.bi p s)
  | cp => exact northPort_endsBr (.cp p s)
  | branch b' => exact northPort_endsBr (.branch p s b')
  | q b' => exact northPort_endsBr (.q p s b')
  | d b' => exact northPort_endsBr (.d p s b')
  | sa b' => exact northPort_endsBr (.sa p s b')
  | store e => exact northPort_endsBr (.store (transitionOf p s b) e)
  | northPath n => exact northPort_endsBr (.northPath (transitionOf p s b) n)
  | evenJog e => exact northPort_endsBr (.evenJog (transitionOf p s b) e)
  | evenDrop e => exact northPort_endsBr (.evenDrop (transitionOf p s b) e)
  | oddRepair n => exact northPort_endsBr (.oddRepair (transitionOf p s b) n)
  | returnPath n => exact northPort_endsBr (.returnPath (transitionOf p s b) n)
  | bridge k o => exact northPort_endsBr (.bridge (transitionOf p s b) k o)

theorem spellC_endsBr (p : Parity) (s : State) (b : Bool) (l : LL)
    (hl : R5SpellFaithful2.okL l = true) : EndsBr (spellC p s b l) := by
  cases l with
  | shear l k =>
    show EndsBr (LiftLft1R5Shear.shearLabel _ k)
    unfold LiftLft1R5Shear.shearLabel
    apply endsBr_append
    exact endsBr_br
  | missing => exact absurd hl (by simp [R5SpellFaithful2.okL])
  | _ => exact base_endsBr p s b _ hl (fun _ _ h => by cases h)

theorem strTile_endsBr (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (L : String)
    (h : strTile p s b en e = some L) : EndsBr L := by
  simp only [strTile, relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (R5SpellFaithful2.ents_okL p b (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact spellC_endsBr p s b l h2

/-! ## The LIFT_1 station tiles are the entry tiles -/

theorem strTile_mem_station (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) :
    strTile p s b en ∈ LiftLft1R5Shear.shearedStationFamily.stock := by
  have hm : (Tile.Section4.Round3.R5OutBtermLiftJ.P en.c, strTile p s b en) ∈
      LiftLft1R5Shear.shearedStationPiece p s b := by
    rw [shearedStationPiece_eq, ← ents_map, List.map_map]
    exact List.mem_map.mpr ⟨en, hen, rfl⟩
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
  apply Family.mem_stock.mpr
  refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
  change ((LiftLft1R5Shear.shearedStationPiece p s b)[j]'hj).2 = _
  exact congrArg Prod.snd hget

theorem stationTile_cases (i : LiftLft1R5Shear.StationIndex) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧
      LiftLft1R5Shear.shearedStationFamily.gen i = strTile p s b en := by
  obtain ⟨x, j⟩ := i
  have key : ∀ m ∈ LiftLft1R5Shear.shearedStationPiece x.1 x.2.1 x.2.2, ∃ en,
      en ∈ ents x.1 x.2.2 (written x.2.1 x.2.2) ∧ m.2 = strTile x.1 x.2.1 x.2.2 en := by
    intro m hm
    rw [shearedStationPiece_eq, ← ents_map, List.map_map] at hm
    obtain ⟨en, hen, he⟩ := List.mem_map.mp hm
    exact ⟨en, hen, (congrArg Prod.snd he).symm⟩
  obtain ⟨en, hen, he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨_, _, _, en, hen, he⟩

theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.shearedStationFamily.stock) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧ t = strTile p s b en := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact stationTile_cases i

end Tile.Section4.Round3.R5StarLft1StationOrient

#print axioms Tile.Section4.Round3.R5StarLft1StationOrient.face_out
#print axioms Tile.Section4.Round3.R5StarLft1StationOrient.face_canon
#print axioms Tile.Section4.Round3.R5StarLft1StationOrient.strTile_endsBr
#print axioms Tile.Section4.Round3.R5StarLft1StationOrient.strTile_mem_station
#print axioms Tile.Section4.Round3.R5StarLft1StationOrient.mem_station_cases
