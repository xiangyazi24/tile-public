/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Frames
public import Tile.Section4.U4.FamilyOriginEProbeData
public import Tile.Section4.U4.FamilyOriginECodeBase
public import Tile.Section4.U4.FamilyOriginELabelCert
public import Tile.Section4.U4.FamilyOriginERetCDData

@[expose] public section


/-!
# Origin-e transport from the pinned source stock

The probe/race family uses the 17,842 distinct native six-face keys in
`origin_transport_pin.json` (SHA256 d20d3f4f4fd19705697b2e98552e8e43b89039b562c07c25cc04c2425ce5b923).
The pin contains 17,844 records: two decision-fork keys occur twice, once in
the probe inventory and once in the race runtime. The source family is mapped
through the exact `WRITER_ORIGIN_E:` prefix, then through the four-frame
rotation and suffix action from `origin_transport_union.py`.

The seal and four already-rotated gates are the pin's literal replacements.
The RET/CD′ product is a separate, SHA256-pinned extraction from the v6-origin
global union. Its 195 untagged rows are relabelled by the same map.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyOriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilyOriginEProbeData

abbrev Label := String

/-- The ordered native label codebook from the pinned probe/race records. -/
def nativeLabel (i : Fin labelCount) : Label :=
  FamilyOriginELabelBase.labelAt i.val

/-- A native numeric tile spelled with the actual source labels. -/
def nativeTile (i : Fin 17842) : PhysicalTile 3 Label :=
  GlueLift.liftTile nativeLabel (FamilyOriginECodeBase.codedTile i)

/-- The exact native probe/race stock before origin transport. -/
@[irreducible] def nativeFamily : Family Label where
  Index := Fin 17842
  gen := nativeTile

theorem nativeFamily_eq : nativeFamily =
    ({ Index := Fin 17842, gen := nativeTile } : Family Label) := by
  unfold nativeFamily
  rfl

/-- The pin's origin-e map on every nonblank glue. -/
def tag (s : Label) : Label := "WRITER_ORIGIN_E:" ++ s

theorem tag_injective : Function.Injective tag := by
  intro a b h
  exact (String.append_right_inj "WRITER_ORIGIN_E:").mp (by simpa [tag] using h)

/-- The tagged probe/race family before framing. -/
def taggedFamily : Family Label :=
  nativeFamily.map (GlueLift.liftTile tag)

/-- The `fam.py` frame-label action on labels without an existing frame suffix. -/
def frameLabel (j : Fin 4) (s : Label) : Label :=
  if j.val = 0 then s else s ++ "@F" ++ toString j.val

theorem frameLabel_injective (j : Fin 4) : Function.Injective (frameLabel j) := by
  intro a b h
  by_cases hj : j.val = 0
  · simpa [frameLabel, hj] using h
  · have h' : a ++ ("@F" ++ toString j.val) =
        b ++ ("@F" ++ toString j.val) := by
      simpa [frameLabel, hj, String.append_assoc] using h
    exact (String.append_left_inj ("@F" ++ toString j.val)).mp h'

/-- Rotate faces as `rot_faces`, and add the frame suffix to each present label. -/
def rotate (j : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  fun d => (t ((FrameAction.dirPerm
    (Tile.Section4.Round3.QT.rhoPow j.val)).symm d)).map (frameLabel j)

theorem rotate_injective (j : Fin 4) : Function.Injective (rotate j) := by
  intro s t h
  funext d
  have hd := congrFun h
    ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)) d)
  simp only [rotate, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (frameLabel_injective j) hd

/-- `ORIGIN_E_PROBE_RACE_Fj`, a concrete family for each frame. -/
@[irreducible] def probeRace (j : Fin 4) : Family Label :=
  taggedFamily.map (rotate j)

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

/-- `ORIGIN_E_RET_CD_Fj`: the 195-key RET/CD′ base product, tagged and rotated. -/
@[irreducible] def retCd (j : Fin 4) : Family Label :=
  (FamilyOriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map (rotate j)

theorem retCd_eq (j : Fin 4) : retCd j =
    (FamilyOriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map (rotate j) := by
  unfold retCd
  rfl

/-- A literal physical tile in six-face order. -/
def mk (a b c d e f : GluePort Label) : PhysicalTile 3 Label :=
  fun q => if q = Tile.Checker.TreeStock.xm then a else
    if q = Tile.Checker.TreeStock.xp then b else
    if q = Tile.Checker.TreeStock.ym then c else
    if q = Tile.Checker.TreeStock.yp then d else
    if q = Tile.Checker.TreeStock.zm then e else f

/-- `seal_add` from the pin, replacing the removed Q6SEAL head's outgoing port. -/
def seal0 : PhysicalTile 3 Label :=
  mk none none
    (some "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]") none none
    (some "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]")

/-- `ORIGIN_E_SEAL_Fj`. -/
def sealFamily (j : Fin 4) : Family Label :=
  Family.ofList [rotate j seal0]

/-- `gates[j]` from the pin; these keys have already undergone their frame action. -/
def gateTile : Fin 4 → PhysicalTile 3 Label
  | ⟨0, _⟩ => mk none none none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]") none
      (some "c43-r1-BF0:north[north17[base,lo[o,o:kH.sel,3]]]")
  | ⟨1, _⟩ => mk none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F1") none none none
      (some "c43-r1-BF3:north[north17[base,lo[o,o:kH.sel,3]]]@F1")
  | ⟨2, _⟩ => mk none none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F2") none none
      (some "c43-r1-BF2:north[north17[base,lo[o,o:kH.sel,3]]]@F2")
  | ⟨3, _⟩ => mk
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F3") none none none none
      (some "c43-r1-BF1:north[north17[base,lo[o,o:kH.sel,3]]]@F3")

/-- `ORIGIN_E_GATE_Fj`: one already-rotated literal gate per frame. -/
def gate (j : Fin 4) : Family Label :=
  Family.ofList [gateTile j]

theorem seal_card (j : Fin 4) : (sealFamily j).stock.card = 1 := by
  simp [sealFamily, Family.stock_ofList]

theorem gate_card (j : Fin 4) : (gate j).stock.card = 1 := by
  simp [gate, Family.stock_ofList]

#print axioms seal_card
#print axioms gate_card
end Tile.Section4.U4.FamilyOriginE
