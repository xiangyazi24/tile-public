/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Anchor
public import Tile.Construction.Passes.Fup.CheckBase
import all Tile.Construction.Passes.Fup.G4Anchor
import all Tile.Construction.Passes.Fup.CheckBase
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4 step 2: the FUP contact checker on the encoded stock (ContactGen restated)

`Tile.Construction.Passes.Fup.Check.fupCheck` reads every row once with an input face (`predNat`,
base 8) and a mask per label (`maskOf`): (C1) every non-input face of a row sets its own bit in the
mask of its label; (C2) no mask has two opposite bits.  On the generator both data are functions of
the construction:

* **masks** (`maskL`, `maskG`, `maskOfG`): a label is produced against its receiving direction
  (`dirFL`), so its mask is the one bit `(dirFL x).opposite`; FAN's launch `zp`, FAN's `ln 0` `xp`.
  The mask of a pass-`j` label is that of its pass-`0` label (`maskG_passLab`: a launch is pass `j +
  1`'s LU input, received on `zm` like the launch itself).  One bit each, so (C2) holds by
  construction (`pairFree_maskOfG`).
* **inputs** (`predT`, `predG`, `predNatG`): the face whose label is received there.
* **(C1) from the face law** (`template_law`, structural): every template tile is a station entry
  (`Tile.Construction.Passes.Lift.Lift1J.ents`, through `stL`) or a route entry
  (`Tile.Construction.Passes.Lift.Lift1RouteJ.allE`, through `rtL`), whose face grammar
  (`ShapeFacts`, `faces_all`) gives `FaceLaw`: a label on the receiving face is received from there,
  on any other face it points against its receiving direction (`faceLaw_st`, `faceLaw_rt`, as in
  `Tile.Construction.Passes.Fup.TemplateTables`, which reads the literal stock).  The pass shift
  keeps labels up to `passLab` and masks (`rowOKG_row`).

`fupCheckG_true` is `PassDriverFupContactGen.fupCheck_true'` with `tileRowsG`, `predNatG`, `maskOfG`
(at the swap, `Tile.Construction.Passes.Fup.Check.predNat`/`maskOf` become these definitions).  The
walks `rows0` (876 rows), `pred_periodic` (7884 digits), `maskPsi_check` and `pairFree_check` (7888
masks) are not needed.  Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (written)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel
    inLab allShapes
  recv_in inFace_some dirG_tag_nonpriv stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE
    inLabR recvR_in
  inFaceR faces_all sub_allE TR LoR WR HR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)
open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep
    faces passLab
  nextLab)
open Tile.Construction.Passes.Fup.G4LabCensus (OccF)
open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch passLab_of enc_pass_lt
    dec_enc_pass
  dec_enc_fan enc_fan_lt dec0_spec)
open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG labG_pass tlab tlab_occ
    luLab enc0_lu_lt
  dec0_lu portCode)
open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)
open Tile.Construction.Passes.Fup.G4Anchor (tileRowsG_getElem)

/-! ## The face law of the template tiles -/

/-- The direction index is below `6` (local copy of `Tile.Construction.Passes.Fup.Check.idx_lt`,
which stays in the checker module). -/
theorem idx_lt6 : ∀ d : Direction 3, Tile.Construction.Passes.Fup.Check.idx d < 6 := by decide

/-- A label on the receiving face is received from there; on any other face it points against its
receiving direction (`Tile.Construction.Passes.Fup.TemplateTables.FaceLaw`). -/
def FaceLaw (t : PhysicalTile 3 FLab) (ind : Direction 3) : Prop :=
  ∀ e γ, t e = some γ → (e = ind → dirFL γ = e) ∧ (e ≠ ind → dirFL γ = e.opposite)

theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem faceLaw_st (p : Parity) (b : Bool) (g : Ent) (hg : g ∈ ents p b (written idS b)) :
    FaceLaw (relabel (stL p b) g.t) g.ind := by
  have hF : Tile.Construction.Passes.Lift.Lift1J.ShapeFacts p b (written idS b) :=
      allShapes p b (written idS b)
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

theorem annotate_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1J.MoveL),
    (annotate pr L).map Ent.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotate, List.map_cons]
      rw [annotate_t _ rest]

theorem annotateR_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    (annotateR pr L).map EntR.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotateR, List.map_cons]
      rw [annotateR_t _ rest]

theorem law_station (p : Parity) (b : Bool) :
    ∀ t ∈ stationTiles p b, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold stationTiles at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  have hm2 : m.2 ∈ (ents p b (written idS b)).map Ent.t := by
    rw [written_idS, ents, annotate_t]
    exact List.mem_map_of_mem hm
  obtain ⟨g, hg, hgt⟩ := List.mem_map.mp hm2
  have hF : Tile.Construction.Passes.Lift.Lift1J.ShapeFacts p b (written idS b) :=
      allShapes p b (written idS b)
  have hin := (hF.ent g hg).1
  have h1 := faceLaw_st p b g hg
  have h2 : (relabel (stL p b) g.t g.ind).isSome = true := by
    simp only [relabel, inFace_some hin, Option.map_some, Option.isSome_some]
  rw [hgt] at h1 h2
  exact ⟨g.ind, h1, h2⟩

theorem route_entry (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : ∃ g ∈ allE, g.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  simp only [List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eT.map EntR.t by rw [eT, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sT g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo true).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLt g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eW.map EntR.t by rw [eW, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sW g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo false).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLf g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eH.map EntR.t by rw [eH, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sH g hg, e⟩

theorem law_route (p : Parity) : ∀ t ∈ routeTiles p, ∃ ind, FaceLaw t ind ∧ (t ind).isSome =
    true := by
  intro t ht
  unfold routeTiles at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨g, hg, hgt⟩ := route_entry m hm
  have h1 := faceLaw_rt p g hg
  have h2 : (relabel (rtL p) g.t g.ind).isSome = true := by
    simp only [relabel, inFaceR g (faces_all g hg).1, Option.map_some, Option.isSome_some]
  rw [hgt] at h1 h2
  exact ⟨g.ind, h1, h2⟩

theorem law_tilesP (p : Parity) : ∀ t ∈ tilesP p, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold tilesP at ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · exact law_station p false t h
    · exact law_station p true t (List.mem_filter.mp h).1
  · exact law_route p t h

/-- **Every template tile obeys the face law, with a nonblank receiving face.** -/
theorem template_law : ∀ t ∈ allT, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold allT at ht
  rcases List.mem_append.mp ht with h | h
  · exact law_tilesP .even t h
  · exact law_tilesP .odd t h

/-! ## Masks -/

/-- The mask of a pass-`0` label: its producing face (against its receiving direction). -/
def maskL (x : FLab) : ℕ := 2 ^ Tile.Construction.Passes.Fup.Check.idx (dirFL x).opposite

/-- The mask of a FUP label. -/
def maskG : FupLab → ℕ
  | .pass _ x => maskL x
  | .fan _ => 32
  | .fanLn _ => 2

/-- **The mask of label number `c`** (`Tile.Construction.Passes.Fup.Check.maskOf` on the
generator). -/
def maskOfG (c : ℕ) : ℕ := if c < 7888 then maskG (dec c) else 0

theorem maskL_lu (q : Parity) : maskL (luLab q) = 32 := by
  cases q <;> decide +kernel

/-- A launch is received on `zm` (LIFT_2's LU stand-in `luE`). -/
theorem dirR_launch (p : Parity) (k : RouteKey) : dirR (tagR p k .launch) = zm := by
  have hmem : luE ∈ allE := by
    unfold allE
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have h := (recvR_in p k luE hmem).2
  have hl : inLabR luE = .launch := by decide
  rw [hl] at h
  exact h

theorem maskL_launch (p : Parity) (k : RouteKey) : maskL (.inr (p, k, .launch)) = 32 := by
  have h : dirFL (.inr (p, k, .launch)) = zm := dirR_launch p k
  unfold maskL
  rw [h]
  decide

/-- A pass-`j` label has the mask of its pass-`0` label. -/
theorem maskG_passLab (j : Fin 9) (x : FLab) : maskG (passLab j x) = maskL x := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    rfl
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show maskG (nextLab j p) = maskL (.inr (p, k, .launch))
      rw [maskL_launch p k]
      unfold nextLab
      split
      · exact maskL_lu p.flip
      · rfl

theorem lu_occ (q : Parity) : OccF (luLab q) templates0 := by
  have h := (dec0_spec (enc0 (luLab q)) (enc0_lu_lt q)).1
  rwa [dec0_lu] at h

theorem dec_enc_row (j : Fin 9) (x : FLab) (hx : OccF x templates0) :
    dec (enc (passLab j x)) = passLab j x := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    exact dec_enc_pass j x hx hl
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show dec (enc (nextLab j p)) = nextLab j p
      unfold nextLab
      split
      · exact dec_enc_pass _ _ (lu_occ p.flip) rfl
      · exact dec_enc_fan _

theorem enc_row_lt (j : Fin 9) (x : FLab) (hx : OccF x templates0) : enc (passLab j x) < 7888 := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    have := enc_pass_lt j x hx hl
    omega
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show enc (nextLab j p) < 7888
      unfold nextLab
      split
      next h =>
        have h1 : enc (.pass ⟨j.val + 1, h⟩ (luLab p.flip)) < 7884 :=
          enc_pass_lt ⟨j.val + 1, h⟩ (luLab p.flip) (lu_occ p.flip)
              (rfl : isLaunch (luLab p.flip) = false)
        exact Nat.lt_of_lt_of_le h1 (by decide)
      next =>
        have := (enc_fan_lt p.flip).2.1
        omega

theorem maskOfG_enc (j : Fin 9) (x : FLab) (hx : OccF x templates0) :
    maskOfG (enc (passLab j x)) = maskL x := by
  unfold maskOfG
  rw [if_pos (enc_row_lt j x hx), dec_enc_row j x hx, maskG_passLab j x]

theorem pairFree_pow : ∀ e : ℕ, e < 6 → Tile.Construction.Passes.Fup.Check.pairFree (2 ^ e) = true
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | _ + 6, h => absurd h (by omega)

theorem maskG_pow (y : FupLab) : ∃ e, e < 6 ∧ maskG y = 2 ^ e := by
  cases y with
  | pass j x => exact ⟨Tile.Construction.Passes.Fup.Check.idx (dirFL x).opposite, idx_lt6 _, rfl⟩
  | fan p => exact ⟨5, by decide, rfl⟩
  | fanLn p => exact ⟨1, by decide, rfl⟩

/-- **(C2)**: every mask is one bit, so no two opposite bits. -/
theorem pairFree_maskOfG (c : ℕ) : Tile.Construction.Passes.Fup.Check.pairFree (maskOfG c) =
    true := by
  unfold maskOfG
  split_ifs
  · obtain ⟨e, he, h⟩ := maskG_pow (dec c)
    rw [h]
    exact pairFree_pow e he
  · decide

theorem bit_pow (g : ℕ) : Tile.Construction.Passes.Fup.Check.bit (2 ^ g) g = true := by
  have h : 0 < 2 ^ g := Nat.pow_pos (by decide)
  unfold Tile.Construction.Passes.Fup.Check.bit
  rw [Nat.div_self h] <;> decide

/-! ## Inputs -/

/-- Face `d` of `t` carries a label received from `d`. -/
def recvAt (t : PhysicalTile 3 FLab) (d : Direction 3) : Bool :=
  match t d with
  | some γ => decide (dirFL γ = d)
  | none => false

/-- The input face index of a template tile. -/
def predT (t : PhysicalTile 3 FLab) : ℕ :=
  if recvAt t xm then 0 else if recvAt t xp then 1 else if recvAt t ym then
                                                          2 else if recvAt t yp then 3
  else if recvAt t zm then 4 else 5

theorem opp_ne : ∀ d : Direction 3, d.opposite ≠ d := by decide

theorem recvAt_iff (t : PhysicalTile 3 FLab) (ind : Direction 3) (hF : FaceLaw t ind)
    (hs : (t ind).isSome = true) (d : Direction 3) : recvAt t d = true ↔ d = ind := by
  unfold recvAt
  cases ht : t d with
  | none =>
    constructor
    · intro h
      cases h
    · intro h
      subst h
      rw [ht] at hs
      cases hs
  | some γ =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      by_cases hne : d = ind
      · exact hne
      · have h2 := (hF d γ ht).2 hne
        rw [h2] at h
        exact absurd h (opp_ne d)
    · intro h
      exact (hF d γ ht).1 h

theorem predT_of : ∀ ind : Direction 3,
    (if decide (xm = ind) = true then 0 else if decide (xp = ind) = true then 1
      else if decide (ym = ind) = true then 2 else if decide (yp = ind) = true then 3
      else if decide (zm = ind) = true then 4 else 5) = Tile.Construction.Passes.Fup.Check.idx
          ind := by
  decide

theorem predT_eq (t : PhysicalTile 3 FLab) (ind : Direction 3) (hF : FaceLaw t ind)
    (hs : (t ind).isSome = true) : predT t = Tile.Construction.Passes.Fup.Check.idx ind := by
  have hd : ∀ d, recvAt t d = decide (d = ind) := fun d => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact recvAt_iff t ind hF hs d
  unfold predT
  rw [hd xm, hd xp, hd ym, hd yp, hd zm]
  exact predT_of ind

theorem predT_le (t : PhysicalTile 3 FLab) : predT t ≤ 5 := by
  unfold predT
  split_ifs <;> omega

/-- **The input face index of stock row `k`** (that of its template). -/
def predG (k : ℕ) : ℕ := ((allT[k % 876]?).map predT).getD 0

/-- Base-`8` digits, lowest first. -/
def digitsNat : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 8 * digitsNat ds

/-- **`Tile.Construction.Passes.Fup.Check.predNat` on the generator.** -/
def predNatG : ℕ := digitsNat ((List.range 7884).map predG)

theorem digitsNat_digit : ∀ (ds : List ℕ) (k : ℕ), (∀ d ∈ ds, d < 8) → k < ds.length →
    digitsNat ds / 8 ^ k % 8 = ds.getD k 0
  | [], _, _, hk => absurd hk (by simp)
  | d :: ds, 0, h, _ => by
      have hd := h d (List.mem_cons_self ..)
      simp only [digitsNat, pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
  | d :: ds, k + 1, h, hk => by
      have hd := h d (List.mem_cons_self ..)
      have ih := digitsNat_digit ds k (fun x hx => h x (List.mem_cons_of_mem _ hx))
          (by simpa using hk)
      rw [List.getD_cons_succ, ← ih]
      simp only [digitsNat]
      have e8 : 8 ^ (k + 1) = 8 * 8 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [e8, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem predG_le (k : ℕ) : predG k ≤ 5 := by
  unfold predG
  cases allT[k % 876]? with
  | none => show 0 ≤ 5; omega
  | some t => exact predT_le t

theorem predNatG_digit (k : ℕ) (hk : k < 7884) : predNatG / 8 ^ k % 8 = predG k := by
  unfold predNatG
  have hl : k < ((List.range 7884).map predG).length := by
    rw [List.length_map, List.length_range]
    exact hk
  rw [digitsNat_digit _ k (fun d hd => ?_) hl]
  · rw [Tile.Construction.Passes.Fup.G4Rows.getD_of_lt _ 0 k hl, List.getElem_map,
      List.getElem_range]
  · obtain ⟨k', -, rfl⟩ := List.mem_map.mp hd
    have := predG_le k'
    omega

/-! ## The checker on the generator -/

/-- `Tile.Construction.Passes.Fup.Check.faceOK` with the generated masks. -/
def faceOKG (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow) (p : ℕ) (d : Direction 3) :
    Bool :=
  Tile.Construction.Passes.Fup.Check.code r d == 0 || Tile.Construction.Passes.Fup.Check.idx d ==
      p ||
    Tile.Construction.Passes.Fup.Check.bit (maskOfG (Tile.Construction.Passes.Fup.Check.code r d -
        1)) (Tile.Construction.Passes.Fup.Check.idx d)

def rowOKG (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow) (p : ℕ) : Bool :=
    decide (p < 6) && Tile.Construction.Passes.Fup.Check.dirs.all (faceOKG r p)

def rowsOKG : ℕ → List Tile.Construction.Passes.Fup.PieceGenerated.TileRow → ℕ → Bool
  | 0, _, _ => true
  | m + 1, r :: rs, n => rowOKG r (n % 8) && rowsOKG m rs (n / 8)
  | _ + 1, [], _ => false

/-- **`Tile.Construction.Passes.Fup.Check.fupCheck` on the generator.** -/
def fupCheckG : Bool :=
  rowsOKG 7884 tileRowsG predNatG && (List.range 7888).all fun c =>
      Tile.Construction.Passes.Fup.Check.pairFree (maskOfG c)

theorem nth_eq {α : Type} : ∀ (l : List α) (k : ℕ) (hk : k < l.length) (a : α),
    Tile.Construction.Passes.Fup.Check.nth l k a = l[k]
  | [], _, hk, _ => absurd hk (by simp)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, hk, a => by
      simp only [Tile.Construction.Passes.Fup.Check.nth, List.getElem_cons_succ]
      exact nth_eq xs k (by simpa using hk) a

theorem rowsOKG_of_nth : ∀ (m : ℕ) (rs : List Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (n : ℕ), m ≤ rs.length →
    (∀ k, k < m → rowOKG (Tile.Construction.Passes.Fup.Check.nth rs k
        Tile.Construction.Passes.Fup.Check.blank) (n / 8 ^ k % 8) = true) →
    rowsOKG m rs n = true
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, hm, _ => absurd hm (by simp)
  | m + 1, r :: rs, n, hm, h => by
      simp only [rowsOKG, Bool.and_eq_true]
      refine ⟨by simpa [Tile.Construction.Passes.Fup.Check.nth] using h 0 (by omega),
          rowsOKG_of_nth m rs (n / 8) (by simpa using hm) ?_⟩
      intro k hk
      have := h (k + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      simpa [Tile.Construction.Passes.Fup.Check.nth] using this

theorem code_mk (c : ℕ → ℕ) (d : Direction 3) :
    Tile.Construction.Passes.Fup.Check.code ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩ d =
        c (Tile.Construction.Passes.Fup.Check.idx d) :=
  Stock.dir_cases (fun d => Tile.Construction.Passes.Fup.Check.code ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩
      d = c (Tile.Construction.Passes.Fup.Check.idx d))
    rfl rfl rfl rfl rfl rfl d

theorem faces_idx (t : PhysicalTile 3 FLab) (d : Direction 3) :
    (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d :=
  Stock.dir_cases (fun d => (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d)
      rfl rfl rfl rfl rfl rfl d

/-- **(C1) at a stock row**, from its template's face law. -/
theorem rowOKG_row (k : ℕ) (hk : k < 7884) :
    rowOKG (Tile.Construction.Passes.Fup.Check.nth tileRowsG k
        Tile.Construction.Passes.Fup.Check.blank) (predG k) = true := by
  have hr : k % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : k / 876 < 9 := by omega
  have hk' : 876 * (k / 876) + k % 876 = k := Nat.div_add_mod k 876
  have hl : k % 876 < allT.length := by rw [allT_length]; exact hr
  obtain ⟨ind, hF, hs⟩ := template_law allT[k % 876] (List.getElem_mem hl)
  have hp : predG k = Tile.Construction.Passes.Fup.Check.idx ind := by
    unfold predG
    rw [List.getElem?_eq_getElem hl]
    exact predT_eq _ ind hF hs
  have hlen : k < tileRowsG.length := by rw [tileRowsG_length]; omega
  rw [nth_eq tileRowsG k hlen, tileRowsG_getElem k hlen, hp]
  unfold rowOKG
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨idx_lt6 ind, fun d _ => ?_⟩
  unfold faceOKG
  rw [code_mk (codeG k)]
  have hlab : codeG k (Tile.Construction.Passes.Fup.Check.idx d) =
      portCode ((allT[k % 876] d).map (passLab ⟨k / 876, hj⟩)) := by
    have h1 := labG_pass (k / 876) hj (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hr
    rw [hk'] at h1
    unfold codeG
    rw [h1, tlab_eq (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hl, faces_idx]
  rw [hlab]
  cases hγ : allT[k % 876] d with
  | none => simp [portCode]
  | some γ =>
    have hocc : OccF γ templates0 :=
      tlab_occ (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hr γ
          (by rw [tlab_eq _ _ hl, faces_idx]; exact hγ)
    have hm : maskOfG (enc (passLab ⟨k / 876, hj⟩ γ)) = maskL γ := maskOfG_enc _ γ hocc
    show (enc (passLab ⟨k / 876, hj⟩ γ) + 1 == 0 || Tile.Construction.Passes.Fup.Check.idx d ==
        Tile.Construction.Passes.Fup.Check.idx ind ||
      Tile.Construction.Passes.Fup.Check.bit (maskOfG (enc (passLab ⟨k / 876, hj⟩ γ) + 1 - 1))
          (Tile.Construction.Passes.Fup.Check.idx d)) = true
    rw [Nat.add_sub_cancel, hm]
    by_cases hdi : d = ind
    · subst hdi
      simp
    · have hdir := (hF d γ hγ).2 hdi
      have hb : Tile.Construction.Passes.Fup.Check.bit (maskL γ)
          (Tile.Construction.Passes.Fup.Check.idx d) = true := by
        unfold maskL
        rw [hdir, Direction.opposite_opposite]
        exact bit_pow _
      simp [hb]

/-- **`PassDriverFupContactGen.fupCheck_true'` on the encoded stock.** -/
theorem fupCheckG_true : fupCheckG = true := by
  unfold fupCheckG
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply rowsOKG_of_nth 7884 tileRowsG predNatG (by rw [tileRowsG_length]; decide)
    intro k hk
    rw [predNatG_digit k hk]
    exact rowOKG_row k hk
  · rw [List.all_eq_true]
    intro c _
    exact pairFree_maskOfG c

end Tile.Construction.Passes.Fup.G4Contact
