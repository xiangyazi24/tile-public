/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPPass0Data
public import Tile.Section4.Round3.PassDriverFupRowShift
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# The FUP pass-`0` route checks from the generator (structural)

`fup_stock.fup_pass` builds pass `0` of FUP from the LIFT_1 station at the copy driver's
state and the LIFT_1 keyed route, sheared once (`PassDriverFupGenBase`).  Their typed
generators are `R5Lift1J.ents` (stations) and `R5Lift1RouteJ.eT`, `eLo`, `eW`, `eH` (route
blocks): the cells, the receiving face of every tile, and every label, as constructor terms.
This module proves the pass-`0` route checks of `PassDriverFupStationCheck*`,
`PassDriverFupReturnCheck*` and `PassDriverFupHandoffCheck` from them; no receiver bucket is
read.

**Occurrences.**  A route table entry is paired with the generator's entry at the same
position (`stOccs`, `rtOccs`): its typed tile (labels relabelled by `stL`/`rtL`), its
receiving face, and its generated cell.

**The link to the numeric stock** (`occ_link`, one linear check over the 14 pass-`0`
templates): at every occurrence, the generated cell is the table cell, every face code of the
table row decodes (`decL`, pinned numbering) to the generated label, and the code on the
receiving face is mapped by `rowInTree` back to the table row.  Every row `< 876` is the row of
some occurrence (`occ_cover`).

**The face law** (`faceLaw_st`, `faceLaw_rt`; structural, from the generators' face grammar
`R5Lift1J.ShapeFacts` / `R5Lift1RouteJ.faces_all`): a label sits on a tile's receiving face,
which is its receiving direction `dirFL`, or on a producing face, which points against it.

**Receivers** (`stockR_step`): for a producing face `d` of a pass-`0` row with code `c`, a row
`s` carrying `c` on `d.opposite` is a pass-`0` row (the pass census, `PassDriverFupRowShift`),
hence an occurrence; its label is the same (decoding), so by the face law `d.opposite` is that
occurrence's receiving face, and `rowInTree` names `s`.  The receivers are exactly the next
row.  `walk_sound` turns a per-route walk (cells, blockers, and the step conditions above, no
receiver lookups) into `rawRouteCheckG stockR`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupGen

open Tile.ATAM Tile.Geometry Tile.Checker.IndexTree
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupSeamTables
open Tile.Section4.Round3.PassDriverFupRouteShift
open Tile.Section4.U4.LiftLft1R5Control (State step written)
open Tile.Section4.Round3.R5Lift1J (Parity GLab tag tag' dirG Ent ents relabel inLab allShapes
  recv_in inFace_some dirG_tag_nonpriv FaceF isPriv dirF ShapeFacts)
open Tile.Section4.Round3.R5Lift1RouteJ (LR GR tagR dirR EntR eT eLo eW eH allE inLabR recvR_in
  inFaceR faces_all sub_allE FaceR)

/-- Typed tiles. -/
abbrev FTile := Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 FLab

/-! ## Pinned numbering -/

/-- The typed label of a face code. -/
noncomputable def decL (c : ℕ) : Option FLab := (decLTree.get? c).getD none

/-- The pass-`0` row whose receiving face carries a code. -/
noncomputable def rowIn (c : ℕ) : ℕ := (rowInTree.get? c).getD 7886

/-! ## Occurrences -/

/-- A route table entry with the generator's entry at its position. -/
structure TOcc where
  en : Entry
  c : Cell
  t : FTile
  ind : Direction 3

/-- Station entries with the generated station of context `(p, idS, b)`. -/
def stOccs (p : Parity) (b : Bool) : List Entry → List Ent → List TOcc
  | e :: L, g :: G => ⟨e, g.c, relabel (stL p b) g.t, g.ind⟩ :: stOccs p b L G
  | _, _ => []

/-- Route entries with a generated route block of parity `p`. -/
def rtOccs (p : Parity) : List Entry → List EntR → List TOcc
  | e :: L, g :: G => ⟨e, g.c, relabel (rtL p) g.t, g.ind⟩ :: rtOccs p L G
  | _, _ => []

theorem stOccs_en (p : Parity) (b : Bool) :
    ∀ (L : List Entry) (G : List Ent), L.length ≤ G.length → (stOccs p b L G).map TOcc.en = L
  | [], _, _ => by cases ‹List Ent› <;> rfl
  | _ :: _, [], h => absurd h (by simp)
  | e :: L, g :: G, h => by
      simp only [stOccs, List.map_cons, List.cons.injEq, true_and]
      exact stOccs_en p b L G (by simpa using h)

theorem rtOccs_en (p : Parity) :
    ∀ (L : List Entry) (G : List EntR), L.length ≤ G.length → (rtOccs p L G).map TOcc.en = L
  | [], _, _ => by cases ‹List EntR› <;> rfl
  | _ :: _, [], h => absurd h (by simp)
  | e :: L, g :: G, h => by
      simp only [rtOccs, List.map_cons, List.cons.injEq, true_and]
      exact rtOccs_en p L G (by simpa using h)

theorem mem_stOccs {p : Parity} {b : Bool} :
    ∀ {L : List Entry} {G : List Ent} {x : TOcc}, x ∈ stOccs p b L G →
      ∃ g ∈ G, x.t = relabel (stL p b) g.t ∧ x.ind = g.ind
  | [], _, _, h => by simp [stOccs] at h
  | _ :: _, [], _, h => by simp [stOccs] at h
  | e :: L, g :: G, x, h => by
      simp only [stOccs, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨g, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨g', hg', h1, h2⟩ := mem_stOccs h
        exact ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩

theorem mem_rtOccs {p : Parity} :
    ∀ {L : List Entry} {G : List EntR} {x : TOcc}, x ∈ rtOccs p L G →
      ∃ g ∈ G, x.t = relabel (rtL p) g.t ∧ x.ind = g.ind
  | [], _, _, h => by simp [rtOccs] at h
  | _ :: _, [], _, h => by simp [rtOccs] at h
  | e :: L, g :: G, x, h => by
      simp only [rtOccs, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨g, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨g', hg', h1, h2⟩ := mem_rtOccs h
        exact ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩

/-- The parity of a table (`false` is `e`). -/
def par (p : Bool) : Parity := if p then .odd else .even

/-! ### The pass-`0` templates -/

/-- Station `b` of parity `p`. -/
def stationO (p b : Bool) : List TOcc := stOccs (par p) b (stationTable 0 p b) (ents (par p) b (written idS b))
/-- The return prefix (tail and tail fork). -/
def prefixO (p : Bool) : List TOcc := rtOccs (par p) (prefixTable 0 p) eT
/-- A segment (lower path, west chain, middle fork). -/
def segO (p east : Bool) : List TOcc := rtOccs (par p) (segTable 0 p east) (eLo east ++ eW)
/-- The head. -/
def headO (p : Bool) : List TOcc := rtOccs (par p) (headTable 0 p) eH

/-- Every occurrence of pass `0`. -/
def allOcc : List TOcc :=
  [false, true].flatMap fun p =>
    stationO p false ++ stationO p true ++ prefixO p ++ segO p true ++ segO p false ++ headO p

/-! ## The link to the numeric stock -/

/-- An occurrence agrees with the stock: generated cell, decoded labels, receiving code. -/
noncomputable def linkB (x : TOcc) : Bool :=
  decide (x.en.cell = x.c) && decide (x.en.row < 876) &&
    (directions 3).all (fun e => decide (decL (fcodeF x.en.row e) = x.t e)) &&
    rowIn (fcodeF x.en.row x.ind) == x.en.row

/-- The link, one template at a time. -/
theorem link_st_ef : (stationO false false).all linkB = true := by
  decide +kernel

theorem link_st_et : (stationO false true).all linkB = true := by
  decide +kernel

theorem link_pre_e : (prefixO false).all linkB = true := by
  decide +kernel

theorem link_seg_et : (segO false true).all linkB = true := by
  decide +kernel

theorem link_seg_ef : (segO false false).all linkB = true := by
  decide +kernel

theorem link_head_e : (headO false).all linkB = true := by
  decide +kernel

theorem link_st_of : (stationO true false).all linkB = true := by
  decide +kernel

theorem link_st_ot : (stationO true true).all linkB = true := by
  decide +kernel

theorem link_pre_o : (prefixO true).all linkB = true := by
  decide +kernel

theorem link_seg_ot : (segO true true).all linkB = true := by
  decide +kernel

theorem link_seg_of : (segO true false).all linkB = true := by
  decide +kernel

theorem link_head_o : (headO true).all linkB = true := by
  decide +kernel

/-- **The one link**, linear over the pass-`0` templates. -/
theorem occ_link : allOcc.all linkB = true := by
  simp only [allOcc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append,
    link_st_ef, link_st_et, link_pre_e, link_seg_et, link_seg_ef, link_head_e,
    link_st_of, link_st_ot, link_pre_o, link_seg_ot, link_seg_of, link_head_o, Bool.and_self]

/-- Every row `< 876` is the row of an occurrence. -/
theorem occ_mask : rowMask (allOcc.map TOcc.en) = 2 ^ 876 - 1 := by
  decide +kernel

theorem exists_of_testBit_foldl (s : ℕ) : ∀ (l : List Entry) (m : ℕ),
    (l.foldl (fun m e => m ||| 2 ^ e.row) m).testBit s = true →
      m.testBit s = true ∨ ∃ e ∈ l, e.row = s
  | [], _, h => Or.inl h
  | e :: l, m, h => by
      rcases exists_of_testBit_foldl s l _ h with h | ⟨e', he', hs⟩
      · rw [Nat.testBit_or] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact Or.inl h
        · right
          refine ⟨e, List.mem_cons_self .., ?_⟩
          rw [Nat.testBit_two_pow] at h
          exact of_decide_eq_true h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hs⟩

theorem occ_cover (s : ℕ) (hs : s < 876) : ∃ x ∈ allOcc, x.en.row = s := by
  have hb : (rowMask (allOcc.map TOcc.en)).testBit s = true := by
    rw [occ_mask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  rcases exists_of_testBit_foldl s _ 0 hb with h | ⟨e, he, hrow⟩
  · simp at h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨x, hx, hrow⟩

/-! ## The face law -/

/-- A label on a face: on the receiving face it is received from that direction; on any
other face it is produced against its receiving direction. -/
def FaceLaw (t : FTile) (ind : Direction 3) : Prop :=
  ∀ e γ, t e = some γ → (e = ind → dirFL γ = e) ∧ (e ≠ ind → dirFL γ = e.opposite)

theorem faceLaw_st (p : Parity) (b : Bool) (g : Ent) (hg : g ∈ ents p b (written idS b)) :
    FaceLaw (relabel (stL p b) g.t) g.ind := by
  have hF : ShapeFacts p b (written idS b) := allShapes p b (written idS b)
  obtain ⟨hin, hface⟩ := hF.ent g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, stL] at h
    subst h
    constructor
    · intro he
      subst he
      have hl' : l = inLab g := by
        rw [inFace_some hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recv_in p idS b hF g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · show dirG (tag p idS b l) = e.opposite
          rw [hln, (recv_in p idS b hF n hn).2, he, Direction.opposite_opposite]
        · show dirG (tag p idS b l) = e.opposite
          rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp, he, Direction.opposite_opposite]

/-- The route's `reset-start` is received on `ym` (the tail's first tile). -/
theorem dirR_resetStart (p : Parity) : dirR (tagR p .D .resetStart) = ym := by
  cases p <;> decide +kernel

theorem dirFL_rtL (p : Parity) (l : LR) : dirFL (rtL p l) = dirR (tagR p .D l) := by
  unfold rtL
  split_ifs with h
  · subst h
    rw [dirR_resetStart]
    rfl
  · rfl

theorem faceLaw_rt (p : Parity) (g : EntR) (hg : g ∈ allE) :
    FaceLaw (relabel (rtL p) g.t) g.ind := by
  obtain ⟨hin, hface⟩ := faces_all g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [dirFL_rtL]
    constructor
    · intro he
      subst he
      have hl' : l = inLabR g := by
        rw [inFaceR g hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recvR_in p .D g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨n, hn, he, hln⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hln
        have hll := Option.some.inj hln
        subst hll
        rw [(recvR_in p .D n hn).2, he, Direction.opposite_opposite]

theorem faceLaw_stationO (p b : Bool) : ∀ x ∈ stationO p b, FaceLaw x.t x.ind := by
  intro x hx
  obtain ⟨g, hg, ht, hi⟩ := mem_stOccs hx
  rw [ht, hi]
  exact faceLaw_st _ _ g hg

theorem faceLaw_rtOccs (p : Bool) (L : List Entry) (G : List EntR) (hG : ∀ g ∈ G, g ∈ allE) :
    ∀ x ∈ rtOccs (par p) L G, FaceLaw x.t x.ind := by
  intro x hx
  obtain ⟨g, hg, ht, hi⟩ := mem_rtOccs hx
  rw [ht, hi]
  exact faceLaw_rt _ g (hG g hg)

theorem faceLaw_allOcc : ∀ x ∈ allOcc, FaceLaw x.t x.ind := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  have hseg : ∀ east : Bool, ∀ g ∈ eLo east ++ eW, g ∈ allE := by
    intro east g hg
    rcases List.mem_append.mp hg with h | h
    · cases east
      · exact sLf g h
      · exact sLt g h
    · exact sW g h
  intro x hx
  obtain ⟨p, -, hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h) | h
  · exact faceLaw_stationO _ _ x h
  · exact faceLaw_stationO _ _ x h
  · exact faceLaw_rtOccs _ _ _ sT x h
  · exact faceLaw_rtOccs _ _ _ (hseg true) x h
  · exact faceLaw_rtOccs _ _ _ (hseg false) x h
  · exact faceLaw_rtOccs _ _ _ sH x h

/-! ## Receivers of a pass-`0` row -/

/-- A census face that keeps its code for `p` passes: a row carrying it on the opposite face
lies in the first `p` passes. -/
theorem pass_of_faceOK {p m r : ℕ} {d : Direction 3} (_hp : 1 ≤ p) (_hp9 : p ≤ 9)
    (hok : faceOK p m r d = true) (hv0 : fcode r d ≠ 0) (s : ℕ) (hs : s < stockCount)
    (hsv : fcode s d.opposite = fcode r d) : s < 876 * p := by
  rcases faceOK_spec hok with h0 | ⟨ht, hA, hB, -⟩
  · exact absurd h0 hv0
  by_contra hge
  have hs' : s < 7886 := hs
  by_cases hfan : 7884 ≤ s
  · rcases (show s = 7884 ∨ s = 7885 by omega) with rfl | rfl
    · exact hA (hsv.symm.trans (fan_eq d.opposite).1)
    · exact hB (hsv.symm.trans (fan_eq d.opposite).2)
  · have h1 := shift_back_iter s d.opposite p (by omega) (by omega)
    rw [hsv, ht] at h1
    have h2 := shift_iter (s - 876 * p) d.opposite p (by omega)
    rw [h1, psiIter_zero, Nat.sub_add_cancel (by omega), hsv] at h2
    exact hv0 h2

/-- A census face keeps its code in pass `0`. -/
theorem pass0_of_faceOK {r : ℕ} {d : Direction 3} (hok : faceOK 1 8 r d = true)
    (hv0 : fcode r d ≠ 0) (s : ℕ) (hs : s < stockCount) (hsv : fcode s d.opposite = fcode r d) :
    s < 876 := by
  simpa using pass_of_faceOK le_rfl (by decide) hok hv0 s hs hsv

theorem faceOK_of_census {r : ℕ} (hr : r < 876) {d : Direction 3}
    (hz : launchZmB r d = false) (hh : headLastZpB r d = false) : faceOK 1 8 r d = true := by
  have h := census r hr
  unfold censusB at h
  rw [show (!decide (r < 876)) = false by simp [hr], Bool.false_or] at h
  have hd := all_dir h d
  simp only [hz, hh, Bool.false_or, Bool.false_and, Bool.or_false] at hd
  exact hd

/-- The good occurrences: linked to the stock, with the face law. -/
def Good (x : TOcc) : Prop := linkB x = true ∧ FaceLaw x.t x.ind

theorem good_allOcc : ∀ x ∈ allOcc, Good x := fun x hx =>
  ⟨List.all_eq_true.mp occ_link x hx, faceLaw_allOcc x hx⟩

theorem Good.decL {x : TOcc} (h : Good x) (e : Direction 3) : decL (fcode x.en.row e) = x.t e := by
  have h1 := h.1
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
  rw [← fcodeF_eq]
  exact h1.1.2 e (mem_directions e)

theorem Good.rowIn {x : TOcc} (h : Good x) : rowIn (fcode x.en.row x.ind) = x.en.row := by
  have h1 := h.1
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
  rw [← fcodeF_eq]
  exact h1.2

theorem Good.row_lt {x : TOcc} (h : Good x) : x.en.row < 876 := by
  have h1 := h.1
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1.1.2

/-- **The receivers of a producing face of a pass-`0` row are exactly the next row.** -/
theorem stockR_step (a b : TOcc) (ha : Good a) (hb : Good b) (d : Direction 3)
    (hd : d ≠ a.ind) (hbi : b.ind = d.opposite)
    (hz : launchZmB a.en.row d = false) (hh : headLastZpB a.en.row d = false)
    (hc0 : fcode a.en.row d ≠ 0) (hab : fcode b.en.row d.opposite = fcode a.en.row d)
    (hsome : (a.t d).isSome = true) :
    stockR a.en.row d = #[b.en.row] := by
  rw [stockR_fcode, if_neg hc0]
  set c := fcode a.en.row d with hc
  set e := d.opposite with he
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hsome
  have hdir : dirFL γ = e := (ha.2 d γ hγ).2 hd
  have hcγ : decL c = some γ := by rw [hc, ha.decL d, hγ]
  have hok := faceOK_of_census ha.row_lt hz hh
  apply Array.toList_inj.mp
  apply eq_of_mem_iff (bucket_inc e c) (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucket]
  show _ ↔ s ∈ [b.en.row]
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hs, hsc⟩
    have hs0 := pass0_of_faceOK hok hc0 s hs hsc
    obtain ⟨x, hx, rfl⟩ := occ_cover s hs0
    have hgx := good_allOcc x hx
    have hxe : x.t e = some γ := by rw [← hgx.decL e, hsc, hcγ]
    have hind : e = x.ind := by
      by_contra hne
      have h2 := (hgx.2 e γ hxe).2 hne
      rw [hdir] at h2
      exact Direction.opposite_ne_self e h2.symm
    have h1 := hgx.rowIn
    rw [← hind, hsc] at h1
    have h2 := hb.rowIn
    rw [hbi, hab] at h2
    exact h1.symm.trans h2
  · rintro rfl
    exact ⟨Nat.lt_trans hb.row_lt (by decide), hab⟩

theorem stockR_blank (r : ℕ) (d : Direction 3) (h : fcode r d = 0) : stockR r d = #[] := by
  rw [stockR_fcode, if_pos h]

/-! ## The walk -/

/-- One step of a pass-`0` route, without receiver lookups: the producing face, the next
tile's receiving face, the census exceptions, and the codes of the two faces. -/
noncomputable def stepB (a b : TOcc) (d : Direction 3) : Bool :=
  d != a.ind && b.ind == d.opposite && !launchZmB a.en.row d && !headLastZpB a.en.row d &&
    fcodeF a.en.row d != 0 && fcodeF b.en.row d.opposite == fcodeF a.en.row d &&
    (a.t d).isSome

/-- **The walk of a route**: the cells and blockers of `rawRouteCheck`, the step conditions,
and every other face blank or against an occupied cell. -/
noncomputable def walkB : List Cell → List TOcc → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, a :: b :: rest =>
      decide (cellNbr a.en.cell (cellDir a.en.cell b.en.cell) = b.en.cell) &&
      decide (b.en.cell ∉ occupied) &&
      stepB a b (cellDir a.en.cell b.en.cell) &&
      ((directions 3).all fun d => decide (d = cellDir a.en.cell b.en.cell) ||
        decide (cellNbr a.en.cell d ∈ occupied) || fcodeF a.en.row d == 0) &&
      walkB (a.en.cell :: occupied) (b :: rest)

theorem walk_sound : ∀ (occupied : List Cell) (L : List TOcc), (∀ x ∈ L, Good x) →
    walkB occupied L = true → rawRouteCheckG stockR occupied (L.map TOcc.en) = true
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | occupied, a :: b :: rest, hg, hw => by
      simp only [walkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨⟨hn, hfree⟩, hs⟩, hall⟩, hrest⟩ := hw
      have ha := hg a (List.mem_cons_self ..)
      have hb := hg b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [stepB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
        fcodeF_eq] at hs
      obtain ⟨⟨⟨⟨⟨⟨hd, hbi⟩, hz⟩, hh⟩, hc0⟩, hab⟩, hsome⟩ := hs
      simp only [List.map_cons, rawRouteCheckG, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨⟨hn, hfree⟩, stockR_step a b ha hb _ hd hbi hz hh hc0 hab hsome⟩, ?_⟩, ?_⟩
      · intro d hd'
        rcases hall d hd' with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · right
          rw [fcodeF_eq] at h
          exact stockR_blank _ _ h
      · have := walk_sound (a.en.cell :: occupied) (b :: rest)
          (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hrest
        simpa only [List.map_cons] using this

/-! ## The pass-`0` route checks -/

/-- `y` placed at the table entry `en` (an exit: the first tile of the next piece). -/
def atEntry (en : Entry) (y : TOcc) : TOcc := { y with en := en, c := en.cell }

/-- The exit occurrence: the first occurrence of `l` at the entry `en`. -/
def exitOf (l : List TOcc) (en : Entry) : List TOcc := (l.head?.map (atEntry en)).toList

theorem good_exitOf {l : List TOcc} (hl : ∀ y ∈ l, FaceLaw y.t y.ind) (en : Entry)
    (h : (exitOf l en).all linkB = true) : ∀ z ∈ exitOf l en, Good z := by
  intro z hz
  refine ⟨List.all_eq_true.mp h z hz, ?_⟩
  unfold exitOf at hz
  cases hy : l.head? with
  | none => rw [hy] at hz; simp at hz
  | some y =>
    rw [hy] at hz
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hz
    subst hz
    exact hl y (List.mem_of_mem_head? hy)

/-- **A route check from its walk**: the occurrences `L` cover the table `R`, are good, and
walk. -/
theorem rawRouteCheck_of_walk (occupied : List Cell) (L : List TOcc) (R : List Entry)
    (hg : ∀ x ∈ L, Good x) (h : (walkB occupied L && decide (L.map TOcc.en = R)) = true) :
    rawRouteCheck occupied R = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [rawRouteCheck_eq, ← h.2]
  exact walk_sound occupied L hg h.1

theorem mem_allOcc {p : Bool} {x : TOcc}
    (h : x ∈ stationO p false ++ stationO p true ++ prefixO p ++ segO p true ++ segO p false ++
      headO p) : x ∈ allOcc :=
  List.mem_flatMap.mpr ⟨p, by cases p <;> simp, h⟩

theorem good_append {l l' : List TOcc} (hl : ∀ x ∈ l, x ∈ allOcc)
    (hl' : ∀ x ∈ l', Good x) : ∀ x ∈ l ++ l', Good x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact good_allOcc x (hl x h)
  · exact hl' x h

theorem faceLaw_of_sub {l : List TOcc} (hl : ∀ x ∈ l, x ∈ allOcc) :
    ∀ y ∈ l, FaceLaw y.t y.ind := fun y hy => faceLaw_allOcc y (hl y hy)

theorem station_sub (p b : Bool) : ∀ x ∈ stationO p b, x ∈ allOcc := by
  intro x h
  apply mem_allOcc (p := p)
  simp only [List.mem_append]
  cases b <;> simp [h]

theorem prefix_sub (p : Bool) : ∀ x ∈ prefixO p, x ∈ allOcc := by
  intro x h
  apply mem_allOcc (p := p)
  simp only [List.mem_append]
  simp [h]

theorem seg_sub (p east : Bool) : ∀ x ∈ segO p east, x ∈ allOcc := by
  intro x h
  apply mem_allOcc (p := p)
  simp only [List.mem_append]
  cases east <;> simp [h]

theorem head_sub (p : Bool) : ∀ x ∈ headO p, x ∈ allOcc := by
  intro x h
  apply mem_allOcc (p := p)
  simp only [List.mem_append]
  simp [h]

/-- The walk of a station, its exit and the exit's link. -/
noncomputable def stationWalkB (p b final : Bool) : Bool :=
  let L := stationO p b ++ exitOf (if final then prefixO p else stationO p false) (exitTable 0 p final)
  (exitOf (if final then prefixO p else stationO p false) (exitTable 0 p final)).all linkB &&
    (walkB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] L &&
      decide (L.map TOcc.en = stationTable 0 p b ++ [exitTable 0 p final]))

/-- **The pass-`0` station route checks.** -/
theorem station_route0 (p b final : Bool) (hw : stationWalkB p b final = true) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable 0 p b ++ [exitTable 0 p final]) = true := by
  have h := hw
  simp only [stationWalkB, Bool.and_eq_true] at h
  have hsub : ∀ x ∈ (if final then prefixO p else stationO p false), x ∈ allOcc := by
    cases final
    · exact station_sub p false
    · exact prefix_sub p
  exact rawRouteCheck_of_walk _ _ _
    (good_append (station_sub p b) (good_exitOf (faceLaw_of_sub hsub) _ h.1))
    (by simpa only [Bool.and_eq_true] using h.2)

/-- The walk of a segment. -/
noncomputable def segWalkB (p east final : Bool) : Bool :=
  let L := segO p east ++ exitOf (if final then headO p else segO p false) (segExit 0 p final)
  (exitOf (if final then headO p else segO p false) (segExit 0 p final)).all linkB &&
    (walkB [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))] L &&
      decide (L.map TOcc.en = segTable 0 p east ++ [segExit 0 p final]))

/-- **The pass-`0` segment route checks.** -/
theorem seg_route0 (p east final : Bool) (hw : segWalkB p east final = true) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable 0 p east ++ [segExit 0 p final]) = true := by
  have h := hw
  simp only [segWalkB, Bool.and_eq_true] at h
  have hsub : ∀ x ∈ (if final then headO p else segO p false), x ∈ allOcc := by
    cases final
    · exact seg_sub p false
    · exact head_sub p
  exact rawRouteCheck_of_walk _ _ _
    (good_append (seg_sub p east) (good_exitOf (faceLaw_of_sub hsub) _ h.1))
    (by simpa only [Bool.and_eq_true] using h.2)

/-- The walk of the return prefix. -/
noncomputable def prefixWalkB (p : Bool) : Bool :=
  let L := prefixO p ++ exitOf (segO p true) (prefixExit 0 p)
  (exitOf (segO p true) (prefixExit 0 p)).all linkB &&
    (walkB [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] L &&
      decide (L.map TOcc.en = prefixTable 0 p ++ [prefixExit 0 p]))

/-- **The pass-`0` return prefix route checks.** -/
theorem prefix_route0 (p : Bool) (hw : prefixWalkB p = true) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable 0 p ++ [prefixExit 0 p]) = true := by
  have h := hw
  simp only [prefixWalkB, Bool.and_eq_true] at h
  exact rawRouteCheck_of_walk _ _ _
    (good_append (prefix_sub p) (good_exitOf (faceLaw_of_sub (seg_sub p true)) _ h.1))
    (by simpa only [Bool.and_eq_true] using h.2)

/-- The walk of the head. -/
noncomputable def headWalkB (p : Bool) : Bool :=
  walkB [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headO p) && decide ((headO p).map TOcc.en = headTable 0 p)

/-- **The pass-`0` head route checks.** -/
theorem head_route0 (p : Bool) (hw : headWalkB p = true) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p) = true := by
  have h := hw
  simp only [headWalkB] at h
  exact rawRouteCheck_of_walk _ _ _ (fun x hx => good_allOcc x (head_sub p x hx)) h

/-! ## The handoff to the next pass

The head's last tile exposes the next pass's launch on `zp`; its receiver is the next pass's
launch tile, a row of pass `1`.  A row of pass `0` cannot receive it: its receiving face would
carry the code, and the code is not in `rowInTree`.  A row `s` of pass `1` receiving it is, one
pass back, a row of pass `0` receiving the relabelled code on its receiving face, the launch
tile of the next parity (`rowInTree`). -/

/-- **The receivers of the head's handoff face.** -/
theorem stockR_handoff {r n c0 : ℕ} {d : Direction 3} (hok : faceOK 2 7 r d = true)
    (hc0 : fcode r d ≠ 0) (hdir : (decL (fcode r d)).all (fun γ => dirFL γ == d.opposite) = true)
    (hsome : (decL (fcode r d)).isSome = true) (hnone : rowIn (fcode r d) = 7886)
    (htau : tau (fcode r d) = c0)
    (hdir0 : (decL c0).all (fun γ => dirFL γ == d.opposite) = true)
    (hsome0 : (decL c0).isSome = true) (hrow0 : rowIn c0 + 876 = n) (hn : n < stockCount)
    (hnc : fcode n d.opposite = fcode r d) : stockR r d = #[n] := by
  rw [stockR_fcode, if_neg hc0]
  set c := fcode r d with hc
  set e := d.opposite with he
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨γ0, hγ0⟩ := Option.isSome_iff_exists.mp hsome0
  have hdγ : dirFL γ = e := by rw [hγ] at hdir; simpa using hdir
  have hdγ0 : dirFL γ0 = e := by rw [hγ0] at hdir0; simpa using hdir0
  -- an occurrence carrying a label on `e`, whose receiving direction is `e`, receives it there
  have recv : ∀ x ∈ allOcc, ∀ g, x.t e = some g → dirFL g = e → e = x.ind := by
    intro x hx g hxg hdg
    by_contra hne
    have h2 := ((good_allOcc x hx).2 e g hxg).2 hne
    rw [hdg] at h2
    exact Direction.opposite_ne_self e h2.symm
  apply Array.toList_inj.mp
  apply eq_of_mem_iff (bucket_inc e c) (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucket]
  show _ ↔ s ∈ [n]
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hs, hsc⟩
    have hs2 := pass_of_faceOK (by decide) (by decide) hok hc0 s hs hsc
    by_cases h876 : s < 876
    · exfalso
      obtain ⟨x, hx, rfl⟩ := occ_cover s h876
      have hg := good_allOcc x hx
      have hxe : x.t e = some γ := by rw [← hg.decL e, hsc, hγ]
      have hi := recv x hx γ hxe hdγ
      have h1 := hg.rowIn
      rw [← hi, hsc, hnone] at h1
      omega
    · have hb := shift_back s (by omega) (by omega) e
      rw [hsc, htau] at hb
      obtain ⟨x, hx, hxr⟩ := occ_cover (s - 876) (by omega)
      have hg := good_allOcc x hx
      have hxe : x.t e = some γ0 := by rw [← hg.decL e, hxr, hb, hγ0]
      have hi := recv x hx γ0 hxe hdγ0
      have h1 := hg.rowIn
      rw [← hi, hxr, hb] at h1
      omega
  · rintro rfl
    exact ⟨hn, hnc⟩

/-- The last step of the handoff, without receiver lookups. -/
noncomputable def lastStepB (occupied : List Cell) (y x : Entry) : Bool :=
  decide (cellNbr y.cell (cellDir y.cell x.cell) = x.cell) && decide (x.cell ∉ occupied) &&
    (directions 3).all fun d => decide (d = cellDir y.cell x.cell) ||
      decide (cellNbr y.cell d ∈ occupied) || fcodeF y.row d == 0

/-- One step of `rawRouteCheckG`. -/
def stepPart (R : ℕ → Direction 3 → Array ℕ) (occupied : List Cell) (a b : Entry) : Bool :=
  decide (cellNbr a.cell (cellDir a.cell b.cell) = b.cell) && decide (b.cell ∉ occupied) &&
    decide (R a.row (cellDir a.cell b.cell) = #[b.row]) &&
    ((directions 3).all fun d => decide (d = cellDir a.cell b.cell) ||
      decide (cellNbr a.cell d ∈ occupied) || decide (R a.row d = #[]))

theorem rawRouteCheckG_cons_cons (R : ℕ → Direction 3 → Array ℕ) (occupied : List Cell)
    (a b : Entry) (rest : List Entry) :
    rawRouteCheckG R occupied (a :: b :: rest) =
      (stepPart R occupied a b && rawRouteCheckG R (a.cell :: occupied) (b :: rest)) := rfl

theorem rawRouteCheckG_two (occupied : List Cell) (y x : Entry) (h : lastStepB occupied y x = true)
    (hr : stockR y.row (cellDir y.cell x.cell) = #[x.row]) :
    rawRouteCheckG stockR occupied [y, x] = true := by
  simp only [lastStepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hn, hfree⟩, hall⟩ := h
  rw [rawRouteCheckG_cons_cons]
  simp only [stepPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨hn, hfree⟩, hr⟩, fun d hd => ?_⟩, rfl⟩
  rcases hall d hd with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · right
    rw [fcodeF_eq] at h
    exact stockR_blank _ _ h

/-- Appending one step to a checked route. -/
theorem rawRouteCheckG_snoc (R : ℕ → Direction 3 → Array ℕ) :
    ∀ (occupied : List Cell) (L : List Entry) (y x : Entry),
      rawRouteCheckG R occupied (L ++ [y]) = true →
      rawRouteCheckG R ((L.map Entry.cell).reverse ++ occupied) [y, x] = true →
      rawRouteCheckG R occupied (L ++ [y, x]) = true
  | _, [], _, _, _, h2 => by simpa using h2
  | occupied, [a], y, x, h1, h2 => by
      show rawRouteCheckG R occupied (a :: y :: [x]) = true
      have h1' : rawRouteCheckG R occupied (a :: [y]) = true := h1
      rw [rawRouteCheckG_cons_cons, Bool.and_eq_true] at h1' ⊢
      refine ⟨h1'.1, ?_⟩
      simpa using h2
  | occupied, a :: b :: L, y, x, h1, h2 => by
      show rawRouteCheckG R occupied (a :: b :: (L ++ [y, x])) = true
      have h1' : rawRouteCheckG R occupied (a :: b :: (L ++ [y])) = true := h1
      rw [rawRouteCheckG_cons_cons, Bool.and_eq_true] at h1' ⊢
      refine ⟨h1'.1, ?_⟩
      exact rawRouteCheckG_snoc R (a.cell :: occupied) (b :: L) y x h1'.2
        (by simpa [List.reverse_cons, List.append_assoc] using h2)

/-- The handoff facts at the rows involved. -/
noncomputable def handoffB (p : Bool) : Bool :=
  let r := (headLast 0 p).row
  let c := fcodeF r zp
  let c0 := fcodeF (launchRow 0 (!p)) zm
  lastStepB (((headBody 0 p).map Entry.cell).reverse ++ [((-1 : ℤ), (8 : ℤ), (5 : ℤ))])
      (headLast 0 p) (nextLU 0 p) &&
    cellDir (headLast 0 p).cell (nextLU 0 p).cell == zp && faceOK 2 7 r zp && c != 0 &&
    (decL c).all (fun γ => dirFL γ == zm) && (decL c).isSome && rowIn c == 7886 &&
    tau c == c0 && (decL c0).all (fun γ => dirFL γ == zm) && (decL c0).isSome &&
    rowIn c0 + 876 == (nextLU 0 p).row && decide ((nextLU 0 p).row < 7886) &&
    fcodeF (nextLU 0 p).row zm == c


/-- **The pass-`0` handoff checks.** -/
theorem handoff_route0 (p : Bool) (hw : handoffB p = true)
    (hhead : rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p) = true) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p ++ [nextLU 0 p]) = true := by
  have h := hw
  simp only [handoffB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    fcodeF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstep, hdir⟩, hok⟩, hc0⟩, hd⟩, hs⟩, hnone⟩, htau⟩, hd0⟩, hs0⟩, hrow⟩, hn⟩,
    hnc⟩ := h
  have hzm : zp.opposite = zm := by decide
  have hr : stockR (headLast 0 p).row zp = #[(nextLU 0 p).row] :=
    stockR_handoff hok hc0 (by rw [hzm]; exact hd) hs hnone htau (by rw [hzm]; exact hd0) hs0
      hrow hn (by rw [hzm]; exact hnc)
  rw [rawRouteCheck_eq, ← headBody_append, List.append_assoc, List.singleton_append]
  apply rawRouteCheckG_snoc
  · rw [headBody_append, ← rawRouteCheck_eq]
    exact hhead
  · apply rawRouteCheckG_two _ _ _ hstep
    rw [hdir]
    exact hr

end Tile.Section4.Round3.PassDriverFupGen
