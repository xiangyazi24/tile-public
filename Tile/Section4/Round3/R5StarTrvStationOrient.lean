/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFStationCodebook
import Tile.Section4.U4.DelayDepositTravelBoundary

/-!
# Orientation of the TRAVEL stations inside the TRAVEL component

The TRAVEL station tiles of the installed frame-zero family `TravelTrvR5Family.trvFamily`
are the entries `en ∈ R5TravelJ.entsT p b (written s b)` of the annotated local station of
shape `(p, b, written s b)`, spelled in the context `(p, s, b)`:
`strTile p s b en = relabel (spellT p s b) en.t` (`R5TravelJ.stationPiece_eqT`).  Each entry
has its designated receiving face `en.ind`.

* `face_out`: in the global reference system of `R5TravelJ`, every labelled face of an entry
  other than its receiving face points against the receiving face `dirG γ` of its label
  (the per-shape check `allShapesT`, read through `FaceF`).
* `station_pair`: **within the frame-zero TRAVEL stations every bond is directed**: if a
  station tile produces the String label `L` on a non-input face `e` and another station tile
  carries `L` on `e.opposite`, then `e.opposite` is that tile's receiving face.  The String
  spelling is injective on canonical labels by `R5SpellFaithful2.trv_spellG_inj` with the
  codebooks proved in `R5StarFStationCodebook`.
* `framed_pair`: the same for the frame images `FrozenFrames.tile j` (every TRAVEL station
  label ends in `]`, so the frame suffix is recovered from the label).
* `strTile_mem_component`: every station tile lies in `trvComponent j` (framed).
* `in_some`: the receiving face carries a label.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TravelTrvR5Control (State written step)
open Tile.Section4.U4.TravelTrvR5Spelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort transitionOf)
open Tile.Section4.Round3.R5TravelJ (GLab spellG spellT baseT tag entsT dirG recv_in
  dirG_tag_nonpriv allShapesT mem_stockG_ctx inFace_some spellG_comp_tag stationPiece_eqT
  entsT_map)
open Tile.Section4.Round3.R5Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel
  relabelMove)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

/-! ## The reference system: non-input faces point against their label -/

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesT p b (written s b)).ent en hen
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
      · rw [hln, (recv_in p s b (allShapesT p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

/-! ## The String station tiles -/

/-- The String tile of a station entry (the source spelling of the context). -/
def strTile (p : Parity) (s : State) (b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellT p s b) en.t

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

/-- Every face label of a station entry is canonical. -/
theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : R5SpellFaithful2.CanonT γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (R5SpellFaithful2.entsT_okT p b (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact R5SpellFaithful2.trv_tag_canon p s b l h2

/-- **Within the frame-zero TRAVEL stations every bond is directed.** -/
theorem station_pair (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (p' : Parity) (s' : State) (b' : Bool) (en' : Ent)
    (hen' : en' ∈ entsT p' b' (written s' b'))
    (e : Direction 3) (L : String)
    (h1 : strTile p s b en e = some L) (h2 : strTile p' s' b' en' e.opposite = some L)
    (he : e ≠ en.ind) : e.opposite = en'.ind := by
  rw [strTile_eq] at h1 h2
  obtain ⟨γ, hγ, hγL⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨γ', hγ', hγL'⟩ := Option.map_eq_some_iff.mp h2
  have hc := face_canon p s b en hen e γ hγ
  have hc' := face_canon p' s' b' en' hen' e.opposite γ' hγ'
  have hg : γ = γ' := R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
    R5StarFStationCodebook.trvFinal γ γ' hc hc' (hγL.trans hγL'.symm)
  subst hg
  have hout := face_out p s b en hen e γ hγ he
  by_contra hne
  have hout' := face_out p' s' b' en' hen' e.opposite γ hγ' hne
  rw [← hout] at hout'
  exact Direction.opposite_ne_self e hout'

/-! ## Every TRAVEL station label ends in `]` -/

/-- The last character of a String is `]`. -/
def EndsBr (x : String) : Prop := x.toList.getLast? = some ']'

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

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

/-- Every label of a station tile ends in `]`. -/
theorem strTile_endsBr (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (L : String)
    (h : strTile p s b en e = some L) : EndsBr L := by
  simp only [strTile, relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (R5SpellFaithful2.entsT_okT p b (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  cases l with
  | guide g => exact guidePort_endsBr _ _ _
  | reset => exact reset_endsBr _ _
  | shear l k => exact absurd h2 (by simp [R5SpellFaithful2.okT])
  | missing => exact absurd h2 (by simp [R5SpellFaithful2.okT])
  | lo nxt n => exact northPort_endsBr (.lo p (if nxt then step s b else s) n)
  | ln e => exact northPort_endsBr (.ln p s e)
  | bi => exact northPort_endsBr (.bi p s)
  | cp => exact northPort_endsBr (.cp p s)
  | branch b' => exact northPort_endsBr (.branch p s b')
  | q b' => exact northPort_endsBr (.q p s b')
  | d b' => exact northPort_endsBr (.d p s b')
  | sa b' => exact northPort_endsBr (.sa p s b')
  | store e => exact northPort_endsBr (.store (transitionOf p s b) (baseT.storeEdgeT e))
  | northPath n => exact northPort_endsBr (.northPath (transitionOf p s b) n)
  | evenJog e => exact northPort_endsBr (.evenJog (transitionOf p s b) e)
  | evenDrop e => exact northPort_endsBr (.evenDrop (transitionOf p s b) e)
  | oddRepair n => exact northPort_endsBr (.oddRepair (transitionOf p s b) n)
  | returnPath n => exact northPort_endsBr (.returnPath (transitionOf p s b) n)
  | bridge k o => exact northPort_endsBr (.bridge (transitionOf p s b) k o)

/-! ## Frames -/

/-- The last character of a framed label ending in `]`. -/
def lastChar (j : Fin 4) : Char :=
  if j.val = 0 then ']' else if j.val = 1 then '1' else if j.val = 2 then '2' else '3'

theorem label_last (j : Fin 4) (a : String) (ha : EndsBr a) :
    (FrozenFrames.label j a).toList.getLast? = some (lastChar j) := by
  unfold EndsBr at ha
  unfold FrozenFrames.label
  rw [String.toList_append, List.getLast?_append]
  have hs : (FrozenFrames.suffix j).toList.getLast? =
      if j.val = 0 then none else some (lastChar j) := by
    fin_cases j <;> decide
  rw [hs]
  by_cases h0 : j.val = 0
  · simp only [h0, if_true, Option.none_or, ha, lastChar]
  · simp only [h0, if_false, Option.some_or]

/-- A framed label ending in `]` determines its frame and its base label. -/
theorem label_frame_eq {a c : String} {j j' : Fin 4} (ha : EndsBr a) (hc : EndsBr c)
    (h : FrozenFrames.label j a = FrozenFrames.label j' c) : j = j' ∧ a = c := by
  have hl := label_last j a ha
  rw [h, label_last j' c hc] at hl
  have hj : j = j' := by
    have := Option.some.inj hl
    revert this
    fin_cases j <;> fin_cases j' <;> decide
  subst hj
  exact ⟨rfl, FrozenFrames.label_injective j h⟩

/-- The frame turn of a face. -/
def rot (j : Fin 4) : Direction 3 → Direction 3 :=
  FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)

theorem rot_symm_opposite (j : Fin 4) (e : Direction 3) :
    (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e.opposite =
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e).opposite := by
  change QuarterTurn.rotateDirection _ e.opposite = (QuarterTurn.rotateDirection _ e).opposite
  exact QuarterTurn.rotateDirection_opposite _ e

/-- **Within the framed TRAVEL stations every bond is directed**: the frames agree and the
partner receives on `e.opposite`. -/
theorem framed_pair (j : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (j' : Fin 4) (p' : Parity) (s' : State) (b' : Bool) (en' : Ent)
    (hen' : en' ∈ entsT p' b' (written s' b'))
    (e : Direction 3) (L : String)
    (h1 : FrozenFrames.tile j (strTile p s b en) e = some L)
    (h2 : FrozenFrames.tile j' (strTile p' s' b' en') e.opposite = some L)
    (he : e ≠ rot j en.ind) : j = j' ∧ e.opposite = rot j' en'.ind := by
  rw [FrozenFrames.tile_apply] at h1 h2
  obtain ⟨a, ha, haL⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨c, hc, hcL⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl⟩ := label_frame_eq (strTile_endsBr p s b en hen _ a ha)
    (strTile_endsBr p' s' b' en' hen' _ c hc) (haL.trans hcL.symm)
  refine ⟨rfl, ?_⟩
  rw [rot_symm_opposite] at hc
  have he' : (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e ≠ en.ind := by
    intro hx
    apply he
    rw [← hx]
    exact (Equiv.apply_symm_apply _ e).symm
  have hk := station_pair p s b en hen p' s' b' en' hen' _ a ha hc he'
  rw [← rot_symm_opposite] at hk
  rw [← hk]
  exact (Equiv.apply_symm_apply _ e.opposite).symm

/-! ## Membership in the TRAVEL component -/

theorem strTile_mem_station (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en ∈ TravelTrvR5Station.stationFamily.stock := by
  apply (TravelTrvR5Station.mem_stationFamily_stock_iff _).mpr
  refine ⟨p, s, b, R5OutBtermLiftJ.P en.c, ?_⟩
  rw [stationPiece_eqT, ← entsT_map, List.map_map]
  exact List.mem_map.mpr ⟨en, hen, rfl⟩

theorem strTile_mem_trv (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en ∈ TravelTrvR5Family.trvFamily.stock :=
  (TravelTrvR5Family.mem_trvFamily_stock_iff _).mpr (Or.inl (strTile_mem_station p s b en hen))

theorem strTile_mem_component (j : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    FrozenFrames.tile j (strTile p s b en) ∈ (DelayDepositTravelBoundary.trvComponent j).stock := by
  rw [DelayDepositTravelBoundary.component_stock]
  exact Finset.mem_image_of_mem _ (strTile_mem_trv p s b en hen)

end Tile.Section4.Round3.R5StarTrvStationOrient

#print axioms Tile.Section4.Round3.R5StarTrvStationOrient.face_out
#print axioms Tile.Section4.Round3.R5StarTrvStationOrient.station_pair
#print axioms Tile.Section4.Round3.R5StarTrvStationOrient.framed_pair
#print axioms Tile.Section4.Round3.R5StarTrvStationOrient.strTile_mem_component
#print axioms Tile.Section4.Round3.R5StarTrvStationOrient.in_some
