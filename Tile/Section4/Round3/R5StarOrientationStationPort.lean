/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6HeadReaderStation
import Tile.Section4.Round3.R5StarOrientationResidueGate

/-!
# Orientation cone, odd Q6SER stations: no station input is a seed port face

`hinOK_station`: the designated input of every framed odd-station occurrence is not an exposed
port face (`R5StarOrientationCone.PortFace`), the last `hinOK` clause of the odd Q6 core block
`R5StarOrientationOddCore`.

The port label of frame `k'` is the framed spelled HEAD launch `P = .north (.lo true .head 3)`
(`R5StarOrientationResidueGate.port_eq`, `OwnedBaseRecv.spell_portLabel`); spelled labels
have no `@`, so a framed equality fixes the frame and the typed label
(`OwnedFrame.label_frame_inj`, `OwnedSpellInj.labelSpell_injective`).  So the claim is
typed: no occurrence `k` of a station route `route s b` carries `P` on its input face `zp`
(`no_port_input`).

* `k = 0` (LU): the input is `zm`.  The last occurrence (the fork): the input is `xm`
  (`fork_input`).
* Otherwise the previous occurrence `k - 1` carries `P` on its output `zm`.  Framed in frame `0` it
  is a U* tile with the port label on `zm`, hence the odd ordinary HEAD
  (`R5StarOrientationResidueGate.port_receiver`), which is the LU `R₀` of the odd `head` route
  `R = route .head false`.  The route then runs backwards through `R`: if occurrence `m` is `Rⱼ`
  (`j ≤ 3`, a two-face cell) with output `inDir .head false j`, its input is `outDir .head false j`, so occurrence `m - 1`
  carries `Rⱼ`'s output label on the opposite face and is `Rⱼ₊₁` with output `inR (j+1)` (the
  typed whole-station receiver fibre `R5StarQ6StationRoute.out_fibre`).  At `m = 0` the LU output
  `xp` is never an `inDir .head false j`; at `j = 4`, `R₄` is the EN tile with three faces, which only the EN
  occurrence `4` of a route carries, whose output is not its input `xm`.

No `sorry`, `axiom` or `native_decide`; no stock or state is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationStationPort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling
open R5StarQ6StationRoute
open OwnedFrame (turnJ tile_face)
open R5StarQ6HeadReaderStation (out_zero in_one in_two route_one route_two one_lt two_lt)
open R5StarOrientationOddCore (Src tileRaw input tileRaw_station input_station)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The typed HEAD launch: the port label before spelling and frame. -/
abbrev P : Label := .north (.lo true .head 3)

/-! ## 1. Small facts -/

theorem turnJ_zp (turn : Fin 4) : turnJ turn zp = zp := by fin_cases turn <;> rfl

theorem turnJ_zm (turn : Fin 4) : turnJ turn zm = zm := by fin_cases turn <;> rfl

theorem frameTile_inj (turn : Fin 4) {u v : PhysicalTile 3 Label}
    (h : R5StarQ6StationContact.frameTile turn u = R5StarQ6StationContact.frameTile turn v) :
    u = v := by
  funext d
  have h1 := R5StarQ6StationContact.frame_face_inj turn (d := d) (d' := d)
    (congrFun h (turnJ turn d))
  exact Option.map_injective OwnedSpellInj.labelSpell_injective h1

theorem out_two (s : State) (b : Bool) : outDir s b 2 = zm := by
  have hk : 2 + 1 < (route s b).length := by have := len_gt s b; omega
  have h := nbr_out s b 2 hk
  rw [route_two s b (two_lt s b), route_three s b hk] at h
  apply nbr_dir_inj (p := readerPos b .pb)
  rw [h]
  funext i; fin_cases i <;> rfl


theorem inR_ne_xp (j : ℕ) (hj : j ≤ 4) : inDir .head false j ≠ xp := by
  have hlen := len_gt .head false
  match j, hj with
  | 0, _ => change zm ≠ xp; decide
  | 1, _ => rw [in_one]; decide
  | 2, _ => rw [in_two]; decide
  | 3, _ =>
    change (outDir .head false 2).opposite ≠ xp
    rw [out_two]; decide
  | 4, _ =>
    change (outDir .head false 3).opposite ≠ xp
    rw [out_three .head false (by omega)]; decide

/-! ## 2. The backward walk -/

/-- Occurrence `m` of `route s b` is the cell `Rⱼ`, with output `inDir .head false j`. -/
def Inv (s : State) (b : Bool) (m j : ℕ) : Prop :=
  ∃ (hm : m + 1 < (route s b).length) (hj : j < (route .head false).length),
    ((route s b)[m]'(Nat.lt_of_succ_lt hm)).2 = ((route .head false)[j]'hj).2 ∧ outDir s b m = inDir .head false j

theorem inv_step (s : State) (b : Bool) (m j : ℕ) (hj3 : j ≤ 3) (h : Inv s b m j) :
    ∃ m', Inv s b m' (j + 1) := by
  obtain ⟨hm, hj, hcell, hout⟩ := h
  have hlenR := len_gt .head false
  have hj1 : j + 1 < (route .head false).length := by omega
  -- the input of occurrence `m` is the output of `Rⱼ`
  have hin : inDir s b m = outDir .head false j := by
    have hf := in_face s b m (Nat.lt_of_succ_lt hm)
    rw [hcell] at hf
    rcases face_cases .head false j hj1 _ hf with h | h | ⟨h4, -⟩
    · exact absurd (h.trans hout.symm) (in_ne_out s b m hm)
    · exact h
    · omega
  cases m with
  | zero =>
    exfalso
    rw [out_zero] at hout
    exact inR_ne_xp j (by omega) hout.symm
  | succ m' =>
    have hm' : m' + 1 < (route s b).length := by omega
    have hnext := next_input s b m' hm'
    have hout' : outDir s b m' = inDir .head false (j + 1) := by
      change (outDir s b m').opposite = _ at hin
      change _ = (outDir .head false j).opposite
      rw [← hin, Direction.opposite_opposite]
    refine ⟨m', hm', hj1, ?_, hout'⟩
    cases m' with
    | zero =>
      exfalso
      rw [out_zero] at hout'
      exact inR_ne_xp (j + 1) (by omega) hout'.symm
    | succ m'' =>
      have hstock := ((out_fibre s b m'' (by omega) _).mpr rfl).1
      apply (out_fibre .head false j hj1 _).mp
      refine ⟨hstock, ?_⟩
      have hd : (outDir .head false j).opposite = outDir s b (m'' + 1) := by
        rw [hout']; rfl
      rw [hd, ← hnext, hin, hcell]

/-- At `j = 4` the cell is the EN tile, which only the EN occurrence carries. -/
theorem inv_four (s : State) (b : Bool) (m : ℕ) (h : Inv s b m 4) : False := by
  obtain ⟨hm, hj, hcell, hout⟩ := h
  have hlen := len_gt s b
  have hR4 : ((route .head false)[4]'hj).2 = readerTile true .head false .en := by
    rw [route_four .head false hj]
  have hin4 : inDir .head false 4 = xm := by
    change (outDir .head false 3).opposite = xm
    rw [out_three .head false (by have := len_gt .head false; omega)]; rfl
  have hmem : (route s b)[m]'(Nat.lt_of_succ_lt hm) ∈ Q6StructuralStation.stationPiece true s b :=
    List.getElem_mem _
  rcases R5StarQ6StationSupport.station_support s b _ _ hmem with ⟨hq, -⟩ | ⟨hq, -⟩ | htwo
  · have h4 := en_index s b m (Nat.lt_of_succ_lt hm) hq
    subst h4
    have hi4 : inDir s b 4 = xm := by
      change (outDir s b 3).opposite = xm
      rw [out_three s b (by omega)]; rfl
    exact in_ne_out s b 4 hm (hi4.trans (hout.trans hin4).symm)
  · have := fork_index s b m (Nat.lt_of_succ_lt hm) hq
    omega
  · obtain ⟨A, B, hAB⟩ := htwo
    simp only [List.get_eq_getElem] at hAB
    rw [hcell, hR4] at hAB
    have h1 := hAB xm (by simp [readerTile, rawTile, Q6StructuralTransition.hasTail, xm, zm])
    have h2 := hAB ym (by simp [readerTile, rawTile, Q6StructuralTransition.hasTail, ym, xm, zm])
    have h3 := hAB yp (by simp [readerTile, rawTile, Q6StructuralTransition.hasTail, yp, ym, xm, zm])
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)
      | exact absurd (h2.trans h3.symm) (by decide)

theorem inv_false (s : State) (b : Bool) (m j : ℕ) (hj : j ≤ 4) (h : Inv s b m j) : False := by
  induction hk : 4 - j generalizing m j with
  | zero =>
    have : j = 4 := by omega
    subst this
    exact inv_four s b m h
  | succ n ih =>
    obtain ⟨m', h'⟩ := inv_step s b m j (by omega) h
    exact ih m' (j + 1) (by omega) h' (by omega)

/-! ## 3. No station input carries the HEAD launch on `zp` -/

theorem no_port_input (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hz : inDir s b k = zp) : ((route s b)[k]).2 zp ≠ some P := by
  intro hP
  by_cases hlast : k + 1 = (route s b).length
  · rw [fork_input s b k hk hlast] at hz
    exact absurd hz (by decide)
  cases k with
  | zero =>
    change zm = zp at hz
    exact absurd hz (by decide)
  | succ k' =>
    have hk1 : k' + 1 + 1 < (route s b).length := by omega
    have hnext := next_input s b k' (by omega)
    have hout : outDir s b k' = zm := by
      change (outDir s b k').opposite = zp at hz
      rw [← Direction.opposite_opposite (outDir s b k'), hz]; rfl
    rw [hz, hP, hout] at hnext
    -- occurrence `k'`, framed in frame `0`, is the odd ordinary HEAD
    have hstar := R5StarQ6StationContact.frame_mem_star 0 s b k' (by omega)
    have hzm : R5StarQ6StationContact.frameTile 0 ((route s b)[k']'(by omega)).2 zm =
        some (R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, 0)) := by
      have h := R5StarQ6StationContact.frameTile_face 0 ((route s b)[k']'(by omega)).2 zm
      rw [turnJ_zm, ← hnext] at h
      rw [h, R5StarOrientationResidueGate.port_eq]
      simp only [Option.map_some, OwnedBaseRecv.spell_portLabel]
    have hhead := R5StarOrientationResidueGate.port_receiver 0 _ hstar hzm
    have hR0 : ((route s b)[k']'(by omega)).2 = ((route .head false)[0]'(by have := len_gt .head false; omega)).2 :=
      frameTile_inj 0 hhead
    exact inv_false s b k' 0 (by omega)
      ⟨by omega, by have := len_gt .head false; omega, hR0, hout⟩

/-- **No odd-station input is a seed port face.** -/
theorem hinOK_station (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.station turn s b k hk))
      (input (.station turn s b k hk)) := by
  rintro ⟨hz, l, hl, k', rfl⟩
  rw [input_station] at hz
  have hz' : inDir s b k = zp := by
    apply (turnJ turn).injective
    rw [hz, turnJ_zp]
  rw [tileRaw_station, ← turnJ_zp turn, R5StarQ6StationContact.frameTile_face] at hl
  obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [R5StarOrientationResidueGate.port_eq, ← OwnedBaseRecv.spell_portLabel] at hal
  have hinj := (OwnedFrame.label_frame_inj turn k' _ _
    (OwnedSpellInjNoAt.labelSpell_no_at L)
    (OwnedSpellInjNoAt.labelSpell_no_at P) hal).2
  have hLP := OwnedSpellInj.labelSpell_injective hinj
  subst hLP
  exact no_port_input s b k hk hz' hL

end Tile.Section4.Round3.R5StarOrientationStationPort

#print axioms Tile.Section4.Round3.R5StarOrientationStationPort.inv_false
#print axioms Tile.Section4.Round3.R5StarOrientationStationPort.no_port_input
#print axioms Tile.Section4.Round3.R5StarOrientationStationPort.hinOK_station
