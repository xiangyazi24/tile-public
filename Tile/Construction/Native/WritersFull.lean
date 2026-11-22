/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.Writers
public import Tile.Construction.Chain.CrossSiteExact
public import Tile.Construction.Chain.CrossFinalX
public import Tile.Construction.Chain.CrossFinalZ
public import Tile.Construction.Chain.Templates
public import Tile.Construction.Native.RegionShallow
public import Tile.Construction.Head.EvenTemplates
public import Tile.ATAM.SingletonRoot

@[expose] public section


/-!
# Native writers that also own the whole odd Q6SER lane (BOARD P2, M1.1)

`Tile.Construction.Native.Writers.nativeWriters` leaves the shallow Q6SER lane cells (chain
height `≤ 8`, neither guard nor chain cell) unowned.  This file adds them to
the receiver family and decides at which template the crossing/receiver seam
field `cross_recv_hand` survives.

## The Q6SER lane

`q6Lane n c`: for every incoming edge `e` of `c`, every column
`j < wordLengthR5 n` and every one of the seven odd Q6SER geometries
(`Tile.Construction.Model.ServiceSeam.qGeo true g`, the `Q6serGen` stations the intake runs), the
geometry cell `cp j q` placed by `laneCell n e`, except the two read guards
(`isGuard`, they stay in the handoff interface of `e`) and except interface
(gate/reader) cells.  It contains every placement of the real odd Q6SER row
that is not a guard or port (`qSchedule_owned`).  All of it lies in the lane
box (`q6_box`), so in the destination block.

## (a) With `tpl := passTemplates n` the seam field is false

`passTemplates_q6_collision`: for every `n` and every edge `e`, the cell
`laneCell n e (cp (r5C n + 1) (-1,-1,2))` (last Q6SER column, geometry `0`,
chain-frame point `(32 (r5C n + 1) - 1, -1, 2)`, receiver depth `113`) is

* a crossing cell of the sender `e.1`: the station cell `(-1,16,-5)` of the
  **odd** TDN station table for bit `0` (`stationCells true false`), at slot `0`
  of the final chain-0 TDN pass (site `c0tdn`, pass `11`), on the word
  `0^(r5C n + 2)`; it is in `tdnCells n`, hence in `passTemplates n`
  (`Tile.Construction.Chain.CrossSiteExact.passTemplates_cells_exact`);
* a `q6Lane` cell of `destination e` (geometry `0` contains `(-1,-1,2)`, not a
  guard, not a port);
* in no handoff set (it is one row nearer the face than either guard row).

So no `R5Writers` with `tpl := passTemplates n`, `recvOwn ⊇ q6Lane` and
`hand := handBlock` satisfies `cross_recv_hand`.  This is the world form of
`Tile.Construction.Native.RegionShallow.odd_sameParity_overlap_world`, now placed as an actual
`crossCells` member.

## (b) Parity-specific templates remove it

`evenTemplates n`: the same templates, except that the three final TDN passes
(`c0tdn` 11, `c1tdn` 8, `c3tdn` 2, the only passes reaching receiver depth
`≥ 113`, `Tile.Construction.Native.RetentionNotch.notch_is_tdn12`) keep only the cells of **even**
(`e`) TDN passes (`tdnEven`).  This is the `TDN_12` parity that feeds the odd
Q6SER (`R5TdnParity.q6serOdd_eq`), and the parity the selector design delivers
on all three chains (`R5TdnParity.selector_tdn12_even`; chain 0 keeps its
SELECT parity, `c0_tdn12_parity`).

With it every field holds (`nativeWritersFull`):

* a shallow crossing of a lane cell is a final-pass TDN cell of the sender
  `e.1` on face `e.2` in the consumer frame (`shallow_final`, any templates);
  its even piece and slot (`tdnEven_shape`) meet an odd Q6SER cell only at a
  read guard (`Tile.Construction.Model.ServiceSeam.seam_static_guards`), so `q6_not_cross`;
* the deep and chain parts are handled through `crossCells_mono` and the
  existing `Tile.Construction.Native.Writers.cross_not_recv`;
* `hand_disjoint`, `hand_not_port` are those of `Tile.Construction.Native.Writers` (the handoff
  cells are unchanged); `rest_ports` for `q6Lane` holds by its definition.

## What this does not claim

* `evenTemplates` is not the crossing set of `chainTemplates`: the odd
  final-pass TDN cells of `chainTemplates` are dropped, so
  `Tile.Construction.Chain.CrossSplit.chainCells_split` is not available for it.  A consumer
  that needs every own-chain cell of the sender to be owned must use that the
  final TDN pass actually runs at parity `e` (the selector design), which is a
  dynamic fact not proved here.
* `R5Writers` still has no coverage field; coverage of the Q6SER row is
  `qSchedule_owned`.

No `sorry`, `axiom` or `native_decide`; the only `decide` is on the
two-element `isGuard` of a literal cell.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.WritersFull

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionHome (Lz hz Site leg PassTemplates)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Native.Writers (handOwn)
open Tile.Construction.Chain.Chain (cp)
open Tile.Construction.Model.ServiceSeam (qGeo isGuard cp_coords)
open Tile.Construction.Chain.RegionOwned (InLaneBox)
open Tile.Construction.Passes.Tdn.KSep (Kind kCells slotOK)
open Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

/- Re-export so existing qualified references (`Tile.Construction.Native.WritersFull.evenTemplates`,
etc.) keep resolving after `IsFinal`/`tdnEven`/`evenTemplates` moved to
`Tile.Construction.Head.EvenTemplates` to let `Tile.Construction.Model.Witness` use `evenTemplates`
without an import cycle (the source analysis). -/
export Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

/-! ## 1. The odd Q6SER lane -/

/-- **The odd Q6SER lane cells of `c`**: for every incoming edge `e`, column
`j < wordLengthR5 n` and odd geometry `g < 7`, the geometry cell `cp j q`
placed at the receiving end of `e`, except the read guards (handoff cells) and
the interface cells. -/
def q6Lane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧ ∃ j : ℕ, j < Tile.Construction.Model.Scale.wordLengthR5 n ∧
    ∃ g : ℕ, g < 7 ∧ ∃ q ∈ qGeo true g, isGuard q = false ∧
      p = laneCell n e (cp (j : ℤ) q) ∧ ∀ c', p ∉ portOwn n c'}

/-- `Lz n = r5C n + 2`. -/
theorem Lz_eq (n : ℕ) : Lz n = (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- **Every odd Q6SER cell of a column `j < wordLengthR5 n` is in the lane box**
(`Tile.Construction.Native.RegionShallow.qGeoBoxOK`: `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18,
7]`). -/
theorem q6_box (n : ℕ) {j g : ℕ} (hj : j < Tile.Construction.Model.Scale.wordLengthR5 n)
    (hg : g < 7)
    {q : ℤ × ℤ × ℤ} (hq : q ∈ qGeo true g) :
    InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0 (cp (j : ℤ) q) := by
  have hbox := Tile.Construction.Native.RegionShallow.qGeoBoxOK_true
  simp only [Tile.Construction.Native.RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbox g hg q hq
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  have hh := (Tile.Construction.Chain.RegionOwned.scale_facts n).2.2.2
  refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, by simpa using hh, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · rw [c0]; omega
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c1]; omega
  · rw [c2]; omega
  · rw [c2]; omega

/-! ## 2. The last station of an all-zero row (TDN position schedule) -/

/-! ## 3. (a) The collision with `passTemplates` -/

/-! ## 4. Shallow crossings of lane cells (any templates) -/

/-- Off the lane's own face, every lane-box cell at chain height `≤ 8` is at
receiver depth `≥ 123`. -/
theorem offFace_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : q 1 ≤ 8)
    (s f : Fin 4) (hne : f ≠ s) :
    123 ≤ Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n)
        f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have := hb.hC; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [Tile.Construction.Native.RetentionNotch.depthOf, Tile.Construction.Intake.Lane.lanePt,
        rotSide, gX, gY] at hne ⊢ <;>
    omega

theorem face_of_vec_eq (f g : Fin 4)
    (h : Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
        f) =
      Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf g)) :
          f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [Tile.Construction.Chain.RetentionCommit.dirOf, Tile.Construction.Chain.RetentionHome.vec]
        at h ⊢

/-- **A shallow crossing of a lane cell is a final TDN cell in the consumer
frame** (any templates): if the lane cell `q` of edge `e` (lane box, chain
height in `[-1, 8]`) is a crossing cell of `b`, then `b = e.1` and the crossing
is a final-pass template cell `u` with `u = (q.x, q.y + 17, q.z - 7)`. -/
theorem shallow_final {n C K : ℕ} {tpl : PassTemplates n} {q : Position 3}
    (hb : InLaneBox n C K q) (hylo : -1 ≤ q 1) (hyhi : q 1 ≤ 8) (e : Edge) (b : Macro)
    (hc : laneCell n e q ∈ crossCells n tpl b) :
    b = e.1 ∧ ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧ u ∈ tpl.cells s i ∧ IsFinal s i ∧
      u.1 = q 0 ∧ u.2.1 = q 1 + 17 ∧ q 2 = 7 + u.2.2 := by
  have hsrc : b = e.1 := by
    obtain ⟨f, hblk, hd⟩ := Tile.Construction.Model.ServiceModel.transit_depth_le hc.1
    have hhome := Tile.Construction.Chain.RegionOwned.deep_home hb e
    rw [hhome] at hblk
    have hd' := hd
    rw [← hblk] at hd'
    unfold Tile.Construction.Intake.Lane.laneCell at hd'
    rw [Tile.Construction.Model.ServiceModel.centred_at] at hd'
    have hf : f = e.2 := by
      by_contra hne
      have := offFace_depth hb hyhi e.2 f hne
      omega
    rw [hf, embed_destination e] at hblk
    exact (embed_injective (add_right_cancel hblk)).symm
  refine ⟨hsrc, ?_⟩
  subst hsrc
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  have hsrcblk : blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
      slice.embed e.1 + Tile.Construction.Chain.RetentionHome.vec
          (Tile.Construction.Chain.RetentionCommit.dirOf
        (Tile.Construction.Chain.RetentionCommit.face side s)) := by
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed e.1)
          (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb e, embed_destination e] at hsrcblk
  have hf : Tile.Construction.Chain.RetentionCommit.face side s = e.2 :=
    (face_of_vec_eq e.2 _ (add_left_cancel hsrcblk)).symm
  have hcoordE : Tile.Construction.Chain.RetentionCommit.recv
      (Tile.Construction.Model.Scale.scaleR5 n) e.2
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) = lanePt n e.2 q := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed e.1)
          (Tile.Construction.Chain.RetentionCommit.face side s), hf,
      ← embed_destination e] at h
    have h' := congrArg (Tile.Construction.Model.ServiceModel.centred n
        (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at] using h'.symm
  have hcoordF : Tile.Construction.Chain.RetentionCommit.recv
      (Tile.Construction.Model.Scale.scaleR5 n) (Tile.Construction.Chain.RetentionCommit.face side
      s)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) q := by
    rw [hf]; exact hcoordE
  have hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face side
      s)
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
          (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoordE, Tile.Construction.Chain.CrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi (tpl.box s i u hu)
        hout hd
  rw [hf, hcoordE, Tile.Construction.Chain.CrossSelectedDepth.selected_depth] at hdepth
  have hx := Tile.Construction.Chain.CrossFinalX.final_local_x n side s i u q hsite hcoordF
  have hz := congrFun hp 2
  have hslic : (slice.embed e.1) 2 = 0 := rfl
  rw [Tile.Construction.Chain.CrossStageDepth.laneCell_z,
      Tile.Construction.Chain.RetentionHome.place_z, hslic, mul_zero, zero_add,
    Tile.Construction.Chain.CrossFinalZ.final_site_z n s i u hsite] at hz
  exact ⟨side, s, i, u, hlo, hhi, hu, hsite, hx.symm, by omega, by omega⟩

/-! ## 5. Even final passes -/

theorem tdnEven_sub (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) : v ∈
    Tile.Construction.Chain.Templates.tdnCells n := by
  obtain ⟨bb, w, u, hw, q, hq, rfl⟩ := hv
  exact ⟨false, bb, w, u, hw, q, hq, rfl⟩

section Shape

open Tile.Construction.Passes.Tdn.KPass
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Chain.TdnBox

/-- **An even TDN cell is an even piece cell at an admissible slot**, in the
leg-local frame (the parity-retaining form of
`Tile.Construction.Chain.CrossTdnPhysicalShape.tdnCells_physical_shape`; from
`Tile.Construction.Passes.Tdn.Chain.fullCells_kind`). -/
theorem tdnEven_shape (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) :
    ∃ (m k : ℕ) (κ : Kind) (c : ℤ × ℤ × ℤ), (m : ℤ) + 1 = Lz n ∧ c ∈ kCells false κ ∧
      slotOK m k κ ∧ v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨b, w, u, hw, q, hq, rfl⟩ := hv
  obtain ⟨κ, k, c, hc, ⟨hk, -⟩, rfl⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq
  exact ⟨w.length, k, κ, c, hw, hc, hk, legLocal_cAt_slot w u c k⟩

end Shape

/-- Crossing cells are monotone in the templates. -/
theorem crossCells_mono {n : ℕ} {tpl tpl' : PassTemplates n}
    (h : ∀ s i u, u ∈ tpl.cells s i → u ∈ tpl'.cells s i) {b : Macro} {p : Cell}
    (hp : p ∈ crossCells n tpl b) : p ∈ crossCells n tpl' b := by
  obtain ⟨⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩, hport⟩ := hp
  exact ⟨⟨⟨side, s, i, hlo, hhi, u, h s i u hu, rfl⟩, hne⟩, hport⟩

theorem even_cross_sub {n : ℕ} {b : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) :
    p ∈ crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b :=
  crossCells_mono (tpl := evenTemplates n) (fun _ _ _ hu => hu.1) hp

/-- **(b) No even crossing cell is a `q6Lane` cell**: a deep one by depth, a
shallow one by `shallow_final`, `tdnEven_shape` and the static seam
(`seam_static_guards`, even TDN against odd Q6SER meets only at guards). -/
theorem q6_not_cross (n : ℕ) {b c : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) (hq : p ∈ q6Lane n c) : False := by
  obtain ⟨e, -, j, hj, g, hg, q, hq6, hguard, rfl, -⟩ := hq
  have hbox := q6_box n hj hg hq6
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hqy := Tile.Construction.Model.ServiceSeam.qGeo_low true hg hq6
  by_cases hy : 9 ≤ (cp (j : ℤ) q) 1
  · exact Tile.Construction.Chain.RegionOwned.deep_not_cross hbox hy e _ b hp
  · obtain ⟨-, side, s, i, u, hlo, hhi, hu, hfin, hx, hyu, hz⟩ :=
      shallow_final hbox (by rw [c1]; exact hqy) (by omega) e b hp
    obtain ⟨m, k, κ, c', hm, hc', hk, rfl⟩ := tdnEven_shape n (hu.2 hfin)
    obtain ⟨a0, a1, a2⟩ := Tile.Construction.Model.ServiceSeam.cAt_consumer_coords m k c'
    have heq :
        Tile.Construction.Passes.Tdn.KPass.cAt (Tile.Construction.Passes.Tdn.KPass.consumerBase m)
        (Tile.Construction.Passes.Tdn.KPass.slot c' k) = cp (j : ℤ) q := by
      apply Tile.Construction.Passes.Tdn.KPass.pos_ext
      · rw [a0]; simp only at hx; omega
      · rw [a1]; simp only at hyu; omega
      · rw [a2]; simp only at hz; omega
    have hL := Lz_eq n
    have hjm : j ≤ m := by
      have : (j : ℤ) < Lz n := by unfold Lz; exact_mod_cast hj
      omega
    have hg' := Tile.Construction.Model.ServiceSeam.seam_static_guards false κ hc' m k hk hg hq6 j
        hjm heq
    have : isGuard q = true := by rcases hg' with rfl | rfl <;> decide
    rw [hguard] at this
    exact Bool.false_ne_true this

/-! ## 6. The full instance -/

end Tile.Construction.Native.WritersFull

#print axioms Tile.Construction.Native.WritersFull.q6_box
#print axioms Tile.Construction.Native.WritersFull.shallow_final
#print axioms Tile.Construction.Native.WritersFull.tdnEven_shape
#print axioms Tile.Construction.Native.WritersFull.q6_not_cross