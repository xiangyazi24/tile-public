/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.Cube

/-! # PieceBox for the OUT pieces and the keyed routes

`docs/r5-transport-proof.md` §2.2, **PieceBox [OS]**, first half. For the
installed outgoing source pieces

* `outStation` (the CBP slots at `cbpStationOrigin`),
* `outExtra` (the single extra tile at the last column),
* `bterm` (`Tile.Construction.Passes.Out.BtermLiftJ.bodyM (L-1)`),
* `travelRoute` (`Tile.Construction.Travel.J.trvRoute p key (L-1)`),
* `tdmRoute`, `tdnRoute` (`Tile.Construction.Passes.Tdn.RouteJ.routeBody M L`),

every move `m ∈ piece.moves j` has `ptOf m.1` in the R1 pass box
`stdBox`: `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`, `L` the word length.

The proofs unfold `SourcePiece.moves` to the installed route constructors. The
`x` extents of the fixed route blocks are the existing checked block facts
(`Tile.Construction.Passes.Out.BtermLiftJ.tail_geom/seg_geom/head_geom`,
`Tile.Construction.Passes.Tdn.RouteJ.geo`); their `y, z` extents are one coordinate check on each
fixed block (`bt_yz`, `tdn_yz`), with no stock, state or tile-label enumeration. Station
translations are the source pitch `32 i` (`Tile.Construction.Dispatch.Cube.columnOrigin_coords`).

Scope (review the source analysis §3): these are inclusions *piece cell → `stdBox`* only. They
do not give membership in the generated `Tile.Construction.Chain.TemplatesAll.genBoxes` templates;
an envelope consumer must use a box-valued template (`cells = stdBox`) or the strip
arithmetic directly. `travelRoute_box` holds for every `Tile.Construction.Travel.TrvKey.Key`
(the route cells of `trvRoute` do not depend on the key), not only the three
terminal keys of `Tile.Construction.Chain.TrvRouteBox.trv_route_stdBox`. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Transport.PieceBoxRoutes
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

/-- The R1 pass box for word length `L` (`Tile.Construction.Chain.Footprint.stdBox`). -/
abbrev StdBox (L : ℤ) : Tile.Construction.Model.Scale.Pt → Prop :=
    InBox (-3) (32 * L) (-1) 25 (-8) 18

theorem ptOf_P (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) :
    ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P c) = c := rfl

/-- A block cell with `x ∈ [lo, hi]` and the R1 `y, z` range, shifted along `x`. -/
theorem shift_box {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (c + s) := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only [StdBox, InBox, Prod.mk_add_mk] at *
  omega

/-- `shift_box` for a placed block cell `P (c + s)`. -/
theorem shift_boxP {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + s))) := by
  rw [ptOf_P]; exact shift_box hc hyz hs h1 h2

/-! ## 1. OUT stations and the extra tile -/

theorem outStation_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (side : Fin 4) (odd : Bool)
    (c : Fin word.bits.length) (trace : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side
        odd word.bits c)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outStation word side odd c trace).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  have hb := Tile.Construction.Dispatch.Cube.cbp_slot_box side odd _ _ hslot
  have hc := c.isLt
  rw [ptOf_translate, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem outExtra_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (exit : Tile.Construction.Passes.Out.OutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outExtra word side odd exit).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hL := exit.final
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simp only [StdBox, InBox, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  omega

/-! ## 2. The keyed OUT return (`bterm`) and the TRAVEL route -/

section Bterm
open Tile.Construction.Passes.Out.BtermLiftJ

/-- The `y, z` extents of the four fixed blocks of the keyed return. -/
theorem bt_yz : ∀ c ∈ tailC ++ segC .first ++ segC .middle ++ headC,
    -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  decide +kernel

theorem mem_segsM {k : ℕ} {m} (hm : m ∈ segsM k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ x ∈ segPiece .middle, m = toMove (sh j) x := by
  induction k with
  | zero => simp [segsM] at hm
  | succ k ih =>
    rw [segsM, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨k + 1, by omega, le_rfl, x, hx, rfl⟩
    · obtain ⟨j, h1, h2, x, hx, rfl⟩ := ih hm
      exact ⟨j, h1, by omega, x, hx, rfl⟩

theorem sh_snd (k : ℕ) : (sh k).2 = (0, 0) := rfl

theorem sh_fst (k : ℕ) : (sh k).1 = 32 * (k : ℤ) - 1 := rfl

/-- **The keyed OUT return over `k + 1` stations lies in the pass box of length `k + 1`.** -/
theorem bodyM_box (k : ℕ) {m} (hm : m ∈ bodyM k) :
    StdBox ((k : ℤ) + 1) (ptOf m.1) := by
  have hT : ∀ c ∈ tailC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hF : ∀ c ∈ segC .first, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hM : ∀ c ∈ segC .middle, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hH : ∀ c ∈ headC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  simp only [bodyM, List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ tailC := List.mem_map_of_mem hx
    exact shift_boxP (tail_geom.2.1 _ hc) (hT _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ segC .first := List.mem_map_of_mem hx
    have hg := (seg_geom .first).2.1 _ hc
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hF _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨j, hj1, hjk, x, hx, rfl⟩ := mem_segsM hm
    have hc : x.1 ∈ segC .middle := List.mem_map_of_mem hx
    have hg := (seg_geom .middle).2.1 _ hc
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hjk' : (j : ℤ) ≤ k := by exact_mod_cast hjk
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hM _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ headC := by
      simp only [headC, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hx)
    have hg := head_geom.2.1 _ hc
    have hk : (0 : ℤ) ≤ k := by positivity
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hH _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)

end Bterm

theorem bterm_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (exit : Tile.Construction.Passes.Out.OutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.bterm word side odd exit).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  have hL := exit.final
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have h := bodyM_box _ hm'
  simp only [StdBox, InBox] at h ⊢
  omega

theorem travelRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.mem_cons,
    List.map_map] at hm'
  rcases hm' with rfl | hm'
  · show StdBox _ (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell _)))
    rw [ptOf_P]
    simp only [StdBox, InBox, Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh, Prod.mk_add_mk]
    omega
  · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
    have h := bodyM_box _ hm0
    show StdBox _ (ptOf m0.1)
    simp only [StdBox, InBox] at h ⊢
    omega

/-! ## 3. The TDM and TDN routes (`Tile.Construction.Passes.Tdn.RouteJ.routeBody`) -/

section Tdn
open Tile.Construction.Passes.Tdn.RouteJ

/-- The `y, z` extents of the fixed `-7`-sheared route blocks. -/
theorem tdn_yz : ∀ c ∈ cT ++ cS true ++ cS false ++ cH,
    -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  decide +kernel

theorem sh32_snd (i : ℤ) : (sh32 i).2 = (0, 0) := rfl

theorem sh32_fst (i : ℤ) : (sh32 i).1 = 32 * i := rfl

theorem tdn_tail (n : ℕ) (hn : 1 ≤ n) {c : Tile.Construction.Passes.Out.BtermLiftJ.Pt}
    (hc : c ∈ cT) :
    StdBox n (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + sh32 ((n : ℤ) - 1)))) := by
  have hg := (geo_T _ hc).1
  have hyz := tdn_yz c (by simp only [List.mem_append]; tauto)
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  exact shift_boxP ⟨hg.1, hg.2.1⟩ hyz (sh32_snd _) (by rw [sh32_fst]; omega)
    (by rw [sh32_fst]; omega)

theorem tdn_seg (n i : ℕ) (hi : i < n) (f : Bool) {c : Tile.Construction.Passes.Out.BtermLiftJ.Pt}
    (hc : c ∈ cS f) :
    StdBox n (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + sh32 (i : ℤ)))) := by
  have hg := (geo_S _ _ hc).1
  have hyz := tdn_yz c (by
    cases f
    · exact List.mem_append_left _ (List.mem_append_right _ hc)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))
  have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  exact shift_boxP ⟨hg.1, hg.2.1⟩ hyz (sh32_snd _) (by rw [sh32_fst]; omega)
    (by rw [sh32_fst]; omega)

theorem tdn_head (n : ℕ) (hn : 1 ≤ n) {c : Tile.Construction.Passes.Out.BtermLiftJ.Pt}
    (hc : c ∈ cH) :
    StdBox n (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + sh32 0))) := by
  have hg := (geo_H _ hc).1
  have hyz := tdn_yz c (by simp only [List.mem_append]; tauto)
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  exact shift_boxP ⟨hg.1, hg.2.1⟩ hyz (sh32_snd _) (by rw [sh32_fst]; omega)
    (by rw [sh32_fst]; omega)

/-- **The sheared TDM/TDN route over `n` stations lies in the pass box of length `n`.** -/
theorem routeBody_box {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L')
    (n : ℕ) (hn : 1 ≤ n) {m : PhysicalMove 3 L'} (hm : m ∈ routeBody M n) :
    StdBox n (ptOf m.1) := by
  unfold routeBody at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    exact tdn_tail n hn (List.mem_map_of_mem hen)
  rcases List.mem_append.mp hm with hm | hm
  · unfold segG at hm
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    exact tdn_seg n i (List.mem_range.mp (List.mem_reverse.mp hi)) _ (List.mem_map_of_mem hen)
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    exact tdn_head n hn (by
      unfold cH
      rw [List.map_append]
      exact List.mem_append_left _ (List.mem_map_of_mem hen))

end Tdn

theorem tdmRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (pass : Fin 3)
    (mode p : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmRoute word pass mode p).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  exact routeBody_box (m := m') _ _ hL hm'

theorem tdnRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (pass : Fin 12) (p : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdnRoute word pass p).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  exact routeBody_box (m := m') _ _ hL hm'

end Tile.Construction.Transport.PieceBoxRoutes

#print axioms Tile.Construction.Transport.PieceBoxRoutes.outStation_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.outExtra_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.bodyM_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.bterm_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.routeBody_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.tdmRoute_box
#print axioms Tile.Construction.Transport.PieceBoxRoutes.tdnRoute_box
