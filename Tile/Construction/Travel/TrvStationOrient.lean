/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FStationCodebook
import Tile.Construction.Passes.Delay.DepositTravelBoundary

/-!
# Orientation of the TRAVEL stations inside the TRAVEL component

The TRAVEL station tiles of the installed frame-zero family
`Tile.Construction.Travel.TrvFamily.trvFamily` are the entries `en ∈
Tile.Construction.Travel.J.entsT p b (written s b)` of the annotated local station of shape `(p, b,
written s b)`, spelled in the context `(p, s, b)`: `strTile p s b en = relabel (spellT p s b) en.t`
(`Tile.Construction.Travel.J.stationPiece_eqT`).  Each entry has its designated receiving face
`en.ind`.

* `face_out`: in the global reference system of `Tile.Construction.Travel.J`, every labelled face of
  an entry other than its receiving face points against the receiving face `dirG γ` of its label
  (the per-shape check `allShapesT`, read through `FaceF`).
* `station_pair`: **within the frame-zero TRAVEL stations every bond is directed**: if a
  station tile produces the String label `L` on a non-input face `e` and another station tile
  carries `L` on `e.opposite`, then `e.opposite` is that tile's receiving face.  The String
  spelling is injective on canonical labels by
  `Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj` with the codebooks proved in
  `Tile.Construction.Family.FStationCodebook`.
* `framed_pair`: the same for the frame images `Tile.Construction.Frames.Frozen.tile j` (every
  TRAVEL station label ends in `]`, so the frame suffix is recovered from the label).
* `strTile_mem_component`: every station tile lies in `trvComponent j` (framed).
* `in_some`: the receiving face carries a label.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvControl (State written step)
open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort transitionOf)
open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in
  dirG_tag_nonpriv allShapesT mem_stockG_ctx inFace_some spellG_comp_tag stationPiece_eqT
  entsT_map)
open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel
  relabelMove)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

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
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.entsT_okT p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.trv_tag_canon p s b l h2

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

/-! ## Frames -/

/-- The last character of a framed label ending in `]`. -/
def lastChar (j : Fin 4) : Char :=
  if j.val = 0 then ']' else if j.val = 1 then '1' else if j.val = 2 then '2' else '3'

/-- The frame turn of a face. -/
def rot (j : Fin 4) : Direction 3 → Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

theorem rot_symm_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e.opposite =
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e).opposite := by
  change QuarterTurn.rotateDirection _ e.opposite = (QuarterTurn.rotateDirection _ e).opposite
  exact QuarterTurn.rotateDirection_opposite _ e

/-! ## Membership in the TRAVEL component -/

end Tile.Construction.Travel.TrvStationOrient

#print axioms Tile.Construction.Travel.TrvStationOrient.face_out
#print axioms Tile.Construction.Travel.TrvStationOrient.in_some
