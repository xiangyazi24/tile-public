/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTableEqsLift
public import Tile.Section4.Round3.R5ChainTdmBox

@[expose] public section


/-!
# A LIFT pass and a TDM pass are the `±7` shears of one unsheared pass (every word)

`R5ChainTableEqsLift` relates the piece tables.  Here the pieces are assembled into
the unsheared pass `uPass p b w` over the word `b :: w` (`n = w.length`, `L = n + 1`
stations) in the leg frame (first LU `(-1, 1, 1)`, stations east at pitch `32`):
the station of suffix length `m` at `32 (n - m)`, the prefix at `32 n`, the segment of
suffix length `m` at `32 m` (east iff `m = n`), the head at `0`.  Then, for every
parity and every word:

* **`tdm_eq_shear`**: the TDM position schedule in its leg frame,
  `(tdmSched p b w u).map (tdmLocal w u)`, is `shearL (-7) (uPass p b w)`;
* **`lift_eq_shear`**: the LIFT pass over the copy word,
  `liftPass p ((b :: w).map fun x => (x, x))` (LIFT_2 / LIFT_3; LIFT_1 on words
  where LFT1 writes back the bit it reads), is `shearL 7 (uPass p b w)`;
* **`out_route_eq`**: OUT's `bterm` return `outRoute p L` is the route part of
  `uPass p b w`, unsheared;
* `lift_tdm_common`: hence one list `U` with `shearL (-7) U` the TDM pass and
  `shearL 7 U` the LIFT pass.

With `R5ChainTableEqs.tdnk_fullSched_positions`, `shearL (-7) (uPass p b w)` is also the
position schedule of the forced pass `TDN.(j+1)` (`PassDriverTdnKPass.fullSched`).

`shearL` mirrors `lift.shear` on positions; that the Python `lift.shear` and
`lift.lift_pass` produce these tiles stays Python (the generators).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTableEqsLiftPass

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverTdnKTables (stationCells prefixCells segCells headCells)
open Tile.Section4.Round3.R5ChainLiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead
  liftPass stations route outPre outSegE outSegW outHead outRoute)
open Tile.Section4.Round3.R5ChainTableEqsLift
open Tile.Section4.Round3.R5ChainTdmBox (sufStations sufStations_lt tdmSched tdmLocal
  stationPart prefixPart segPart headPart tdmLocal_cAt_slot tdmLocal_cAt)

/-! ## 1. Shear algebra -/

theorem sx_apply (d : ℤ) (c : C) : sx d c = (c.1 + d, c.2.1, c.2.2) := rfl

theorem shiftZ_sx (dz d : ℤ) (c : C) : shiftZ dz (sx d c) = sx d (shiftZ dz c) := rfl

theorem adjB_sx (d : ℤ) (a b : C) : adjB (sx d a) (sx d b) = adjB a b := by
  show (((a.1 + d) - (b.1 + d)).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs == 1) = _
  rw [add_sub_add_right_eq_sub]
  rfl

theorem bridgePts_sx (d : ℤ) (A B : C) : bridgePts (sx d A) (sx d B) = sxL d (bridgePts A B) := by
  unfold bridgePts sxL
  simp only [sx_apply]
  split_ifs with h <;> simp [h, List.map_map, Function.comp_def, sx_apply]

theorem bridge_sx (dz d : ℤ) (a b : C) : bridge dz (sx d a) (sx d b) = sxL d (bridge dz a b) := by
  unfold bridge
  rw [shiftZ_sx, shiftZ_sx, adjB_sx, bridgePts_sx]
  split_ifs <;> rfl

theorem shearAux_sx (dz d : ℤ) : ∀ (l : List C) (a : C),
    shearAux dz (sx d a) (sxL d l) = sxL d (shearAux dz a l)
  | [], _ => rfl
  | b :: t, a => by
      show bridge dz (sx d a) (sx d b) ++ shiftZ dz (sx d b) :: shearAux dz (sx d b) (sxL d t) =
        sxL d (bridge dz a b ++ shiftZ dz b :: shearAux dz b t)
      rw [bridge_sx, shiftZ_sx, shearAux_sx dz d t b]
      simp only [sxL, List.map_append, List.map_cons]

theorem getLastD_cons' (a b : C) (l : List C) : (b :: l).getLastD a = l.getLastD b := by
  cases l <;> rfl

theorem shearAux_append (dz : ℤ) : ∀ (B1 B2 : List C) (a : C),
    shearAux dz a (B1 ++ B2) = shearAux dz a B1 ++ shearAux dz (B1.getLastD a) B2
  | [], _, _ => rfl
  | b :: B1, B2, a => by
      show bridge dz a b ++ shiftZ dz b :: shearAux dz b (B1 ++ B2) =
        (bridge dz a b ++ shiftZ dz b :: shearAux dz b B1) ++ shearAux dz ((b :: B1).getLastD a) B2
      rw [shearAux_append dz B1 B2 b, getLastD_cons']
      simp only [List.append_assoc, List.cons_append]

theorem shiftZ_low (dz : ℤ) (c : C) (h : c.2.1 < 13) : shiftZ dz c = c := by
  have : ¬ (13 ≤ c.2.1) := by omega
  simp [shiftZ, this]

theorem bridge_nil (dz : ℤ) (q c : C) (hq : q.2.1 < 13) (hc : c.2.1 < 13)
    (h : adjB q c = true) : bridge dz q c = [] := by
  unfold bridge
  rw [shiftZ_low dz q hq, shiftZ_low dz c hc, if_pos h]

theorem adjB_of_diff (a b : C) (dx dy dw : ℤ) (h1 : a.1 - b.1 = dx) (h2 : a.2.1 - b.2.1 = dy)
    (h3 : a.2.2 - b.2.2 = dw) (h : dx.natAbs + dy.natAbs + dw.natAbs = 1) : adjB a b = true := by
  simp only [adjB, h1, h2, h3, h, beq_self_eq_true]

theorem getLastD_sxL (d : ℤ) (P : List C) (a e : C) (hl : P.getLast? = some e) :
    (sxL d P).getLastD a = sx d e := by
  rw [List.getLastD_eq_getLast?, sxL, List.getLast?_map, hl]
  rfl

/-- A piece moved `d`, sheared after a cell `q` it is glued to below the cut. -/
theorem piece_shear (dz d : ℤ) (q : C) (P R : List C) (c e : C) (hh : P.head? = some c)
    (hl : P.getLast? = some e) (hc : c.2.1 < 13) (hq : q.2.1 < 13)
    (hadj : adjB q (sx d c) = true) :
    shearAux dz q (sxL d P ++ R) = sxL d (shearL dz P) ++ shearAux dz (sx d e) R := by
  rw [shearAux_append, getLastD_sxL d P q e hl]
  congr 1
  cases P with
  | nil => simp at hh
  | cons c' P' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      show bridge dz q (sx d c') ++ shiftZ dz (sx d c') :: shearAux dz (sx d c') (sxL d P') =
        sxL d (shiftZ dz c' :: shearAux dz c' P')
      rw [bridge_nil dz q (sx d c') hq hc hadj, shiftZ_sx, shearAux_sx]
      rfl

/-- The first piece of a pass. -/
theorem piece_shear_start (dz d : ℤ) (P R : List C) (c e : C) (hh : P.head? = some c)
    (hl : P.getLast? = some e) :
    shearL dz (sxL d P ++ R) = sxL d (shearL dz P) ++ shearAux dz (sx d e) R := by
  cases P with
  | nil => simp at hh
  | cons c' P' =>
      show shiftZ dz (sx d c') :: shearAux dz (sx d c') (sxL d P' ++ R) =
        sxL d (shiftZ dz c' :: shearAux dz c' P') ++ shearAux dz (sx d e) R
      rw [shearAux_append, shiftZ_sx, shearAux_sx]
      have hlast : (sxL d P').getLastD (sx d c') = sx d e := by
        rw [← getLastD_cons' (sx d c') (sx d c') (sxL d P')]
        exact getLastD_sxL d (c' :: P') (sx d c') e hl
      rw [hlast]
      rfl

/-- The last piece of a pass, glued to `q` below the cut. -/
theorem piece_shear_end (dz : ℤ) (q : C) (P : List C) (c : C) (hh : P.head? = some c)
    (hc : c.2.1 < 13) (hq : q.2.1 < 13) (hadj : adjB q c = true) :
    shearAux dz q P = shearL dz P := by
  cases P with
  | nil => simp at hh
  | cons c' P' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      show bridge dz q c' ++ shiftZ dz c' :: shearAux dz c' P' = _
      rw [bridge_nil dz q c' hq hc hadj]
      rfl

/-! ## 2. The unsheared pass -/

/-- Stations of `v`: the station of suffix length `m` at `32 (n - m)`. -/
def stationsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * ((n : ℤ) - t.2)) (Q t.1)

/-- Return segments of `v`: the one of suffix length `m` at `32 m`, east iff `m = n`. -/
def segsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * (t.2 : ℤ)) (Q (decide (t.2 = n)))

/-- The unsheared return over `b :: w`: prefix, segments, head. -/
def uRoute (p b : Bool) (w : List Bool) : List C :=
  sxL (32 * (w.length : ℤ)) (uPre p) ++ segsOf (uSeg p) w.length (b :: w) ++ uHead p

/-- **The unsheared pass** over `b :: w` at parity `p`, in the leg frame. -/
def uPass (p b : Bool) (w : List Bool) : List C :=
  stationsOf (uSt p) w.length (b :: w) ++ uRoute p b w

theorem stationsOf_cons (Q : Bool → List C) (n : ℕ) (b : Bool) (w : List Bool) :
    stationsOf Q n (b :: w) = sxL (32 * ((n : ℤ) - w.length)) (Q b) ++ stationsOf Q n w := by
  simp only [stationsOf, sufStations, List.flatMap_cons]

theorem segsOf_cons (Q : Bool → List C) (n : ℕ) (b : Bool) (w : List Bool) :
    segsOf Q n (b :: w) = sxL (32 * (w.length : ℤ)) (Q (decide (w.length = n))) ++ segsOf Q n w := by
  simp only [segsOf, sufStations, List.flatMap_cons]

theorem stations_shear (dz : ℤ) (p : Bool) (n : ℕ) (R : List C) : ∀ (v : List Bool) (q : C),
    q = (31 + 32 * ((n : ℤ) - v.length), 1, 0) →
    shearAux dz q (stationsOf (uSt p) n v ++ R) =
      stationsOf (fun b => shearL dz (uSt p b)) n v ++ shearAux dz (31 + 32 * (n : ℤ), 1, 0) R
  | [], q, hq => by
      subst hq
      simp [stationsOf, sufStations]
  | b :: w, q, hq => by
      subst hq
      obtain ⟨hh, hl⟩ := u_ends.1 p b
      have hadj : adjB (31 + 32 * ((n : ℤ) - ((b :: w).length : ℤ)), 1, 0)
          (sx (32 * ((n : ℤ) - (w.length : ℤ))) (-1, 1, 1)) = true :=
        adjB_of_diff _ _ 0 0 (-1)
          (by show (31 + 32 * ((n : ℤ) - ((b :: w).length : ℤ))) -
                (-1 + 32 * ((n : ℤ) - (w.length : ℤ))) = 0
              simp only [List.length_cons]; push_cast; ring)
          (by show (1 : ℤ) - 1 = 0; norm_num) (by show (0 : ℤ) - 1 = -1; norm_num) (by decide)
      rw [stationsOf_cons, stationsOf_cons, List.append_assoc, List.append_assoc,
        piece_shear dz (32 * ((n : ℤ) - (w.length : ℤ)))
          (31 + 32 * ((n : ℤ) - ((b :: w).length : ℤ)), 1, 0) _ _ _ _ hh hl
          (by norm_num) (by norm_num) hadj,
        stations_shear dz p n R w (sx (32 * ((n : ℤ) - (w.length : ℤ))) (31, 1, 0)) rfl]

theorem segs_shear (dz : ℤ) (p : Bool) (n : ℕ) (R : List C) : ∀ (v : List Bool) (q : C),
    q = (-1 + 32 * (v.length : ℤ), 8, 5) →
    shearAux dz q (segsOf (uSeg p) n v ++ R) =
      segsOf (fun e => shearL dz (uSeg p e)) n v ++ shearAux dz (-1, 8, 5) R
  | [], q, hq => by
      subst hq
      simp [segsOf, sufStations]
  | b :: w, q, hq => by
      subst hq
      obtain ⟨hh, hl⟩ := u_ends.2.2.1 p (decide (w.length = n))
      have hadj : adjB (-1 + 32 * ((b :: w).length : ℤ), 8, 5)
          (sx (32 * (w.length : ℤ)) (31, 8, 4)) = true :=
        adjB_of_diff _ _ 0 0 1
          (by show (-1 + 32 * ((b :: w).length : ℤ)) - (31 + 32 * (w.length : ℤ)) = 0
              simp only [List.length_cons]; push_cast; ring)
          (by show (8 : ℤ) - 8 = 0; norm_num) (by show (5 : ℤ) - 4 = 1; norm_num) (by decide)
      rw [segsOf_cons, segsOf_cons, List.append_assoc, List.append_assoc,
        piece_shear dz (32 * (w.length : ℤ)) (-1 + 32 * ((b :: w).length : ℤ), 8, 5) _ _ _ _
          hh hl (by norm_num) (by norm_num) hadj,
        segs_shear dz p n R w (sx (32 * (w.length : ℤ)) (-1, 8, 5)) rfl]

/-- **The shear of the unsheared pass, piece by piece** (any `dz`): no bridge crosses
a piece boundary, every boundary being below the cut. -/
theorem uPass_shear (dz : ℤ) (p b : Bool) (w : List Bool) :
    shearL dz (uPass p b w) =
      stationsOf (fun b => shearL dz (uSt p b)) w.length (b :: w) ++
        sxL (32 * (w.length : ℤ)) (shearL dz (uPre p)) ++
        segsOf (fun e => shearL dz (uSeg p e)) w.length (b :: w) ++ shearL dz (uHead p) := by
  obtain ⟨hh, hl⟩ := u_ends.1 p b
  obtain ⟨ph, pl⟩ := u_ends.2.1 p
  have hH := u_ends.2.2.2 p
  have hadjP : adjB (31 + 32 * (w.length : ℤ), 1, 0) (sx (32 * (w.length : ℤ)) (31, 2, 0)) = true :=
    adjB_of_diff _ _ 0 (-1) 0
      (by show (31 + 32 * (w.length : ℤ)) - (31 + 32 * (w.length : ℤ)) = 0; ring)
      (by show (1 : ℤ) - 2 = -1; norm_num) (by show (0 : ℤ) - 0 = 0; norm_num) (by decide)
  have hadjH : adjB (-1, 8, 5) (-1, 8, 6) = true :=
    adjB_of_diff _ _ 0 0 (-1) (by show (-1 : ℤ) - (-1) = 0; norm_num)
      (by show (8 : ℤ) - 8 = 0; norm_num) (by show (5 : ℤ) - 6 = -1; norm_num) (by decide)
  have hq : sx (32 * (w.length : ℤ)) (31, 8, 5) = (-1 + 32 * ((b :: w).length : ℤ), 8, 5) :=
    Prod.ext (by show (31 : ℤ) + 32 * (w.length : ℤ) = -1 + 32 * ((b :: w).length : ℤ)
                 simp only [List.length_cons]; push_cast; ring) rfl
  unfold uPass uRoute
  rw [stationsOf_cons, stationsOf_cons]
  simp only [List.append_assoc]
  rw [piece_shear_start dz _ _ _ _ _ hh hl,
    stations_shear dz p w.length _ w (sx (32 * ((w.length : ℤ) - (w.length : ℤ))) (31, 1, 0)) rfl,
    piece_shear dz (32 * (w.length : ℤ)) (31 + 32 * (w.length : ℤ), 1, 0) _ _ _ _ ph pl
      (by norm_num) (by norm_num) hadjP,
    segs_shear dz p w.length _ (b :: w) _ hq,
    piece_shear_end dz (-1, 8, 5) _ _ hH (by norm_num) (by norm_num) hadjH]

/-! ## 3. The TDM side -/

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **The TDM pass in its leg frame is the TDN pieces assembled** like `uPass`. -/
theorem tdm_local_eq (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).map (tdmLocal w u) =
      stationsOf (stationCells p) w.length (b :: w) ++ sxL (32 * (w.length : ℤ)) (prefixCells p) ++
        segsOf (segCells p) w.length (b :: w) ++ headCells p := by
  unfold tdmSched
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · unfold stationPart stationsOf
        rw [List.map_flatMap]
        congr 1
        funext t
        try beta_reduce
        rw [List.map_map]
        unfold sxL
        congr 1
        funext c
        show tdmLocal w u (Tile.Section4.Round3.PassDriverTdnKPass.cAt u
          (Tile.Section4.Round3.PassDriverTdnKPass.slot c t.2)) = _
        rw [tdmLocal_cAt_slot, sx_apply]
        congr 1
        ring
      · unfold prefixPart sxL
        rw [List.map_map]
        congr 1
        funext c
        show tdmLocal w u (Tile.Section4.Round3.PassDriverTdnKPass.cAt u c) = _
        rw [tdmLocal_cAt, sx_apply]
    · unfold segPart segsOf
      rw [List.map_flatMap]
      apply flatMap_congr_mem
      intro t ht
      try beta_reduce
      have hlt := sufStations_lt _ t ht
      simp only [List.length_cons] at hlt
      rw [List.map_map]
      unfold sxL
      congr 1
      funext c
      show tdmLocal w u (Tile.Section4.Round3.PassDriverTdnKPass.cAt u
        (Tile.Section4.Round3.PassDriverTdnKPass.slot c (w.length - t.2))) = _
      rw [tdmLocal_cAt_slot, sx_apply]
      have hc : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
      rw [hc]
      congr 1
      ring
  · unfold headPart
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (headCells p)]
    congr 1
    funext c
    show tdmLocal w u (Tile.Section4.Round3.PassDriverTdnKPass.cAt u
      (Tile.Section4.Round3.PassDriverTdnKPass.slot c w.length)) = c
    rw [tdmLocal_cAt_slot]
    show (c.1 - 32 * (w.length : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) = c
    rw [sub_add_cancel]

/-- **The TDM pass (any `TDM.j`, and `TDN.(j+1)`, whose positions it is) is the `-7`
shear of `uPass`**, every parity and word. -/
theorem tdm_eq_shear (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).map (tdmLocal w u) = shearL (-7) (uPass p b w) := by
  obtain ⟨t1, t2, t3, t4⟩ := tdn_pieces_shear
  rw [uPass_shear, tdm_local_eq]
  have h1 : (fun b => shearL (-7) (uSt p b)) = stationCells p := funext fun b => t1 p b
  have h3 : (fun e => shearL (-7) (uSeg p e)) = segCells p := funext fun e => t3 p e
  rw [h1, h3, t2 p, t4 p]

/-! ## 4. The LIFT side -/

theorem sxL_sxL (a d : ℤ) (l : List C) : sxL a (sxL d l) = sxL (d + a) l := by
  unfold sxL
  rw [List.map_map]
  congr 1
  funext c
  show (c.1 + d + a, c.2.1, c.2.2) = (c.1 + (d + a), c.2.1, c.2.2)
  rw [add_assoc]

theorem stations_dup (st : Bool → Bool → List C) : ∀ (v : List Bool) (i : ℕ),
    stations st i (v.map fun x => (x, x)) =
      (sufStations v).flatMap fun t => sxL (32 * ((i : ℤ) + v.length - 1 - t.2)) (st t.1 t.1)
  | [], _ => rfl
  | b :: w, i => by
      show (st b b).map (sx (32 * (i : ℤ))) ++ stations st (i + 1) (w.map fun x => (x, x)) = _
      rw [stations_dup st w (i + 1)]
      simp only [sufStations, List.flatMap_cons, List.length_cons]
      congr 1
      · show sxL _ _ = sxL _ _
        congr 1
        push_cast; ring
      · congr 1
        funext t
        congr 1
        push_cast; ring

theorem segs_rest (Q : Bool → List C) (n : ℕ) : ∀ (v : List Bool), v.length ≤ n →
    segsOf Q n v = (List.range v.length).reverse.flatMap fun (k : ℕ) => sxL (32 * (k : ℤ)) (Q false)
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      rw [segsOf_cons, segs_rest Q n w (by omega)]
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hd]
      simp only [List.length_cons, List.range_succ, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.flatMap_cons]

/-- The keyed return of `lift.keyed_route` over `w.length + 1` stations, as pieces in
the `uPass` layout. -/
theorem route_eq (pre segE segW head : List C) (b : Bool) (w : List Bool) :
    route pre segE segW head (w.length + 1) =
      sxL (32 * (w.length : ℤ)) (sxL 31 pre) ++
        segsOf (fun e => sxL 31 (if e then segE else segW)) w.length (b :: w) ++
        sxL (-1) head := by
  have hd : decide (w.length = w.length) = true := decide_eq_true rfl
  have ht : (if (true = true) then segE else segW) = segE := if_pos rfl
  have hf : (if (false = true) then segE else segW) = segW := if_neg (by decide)
  rw [segsOf_cons, segs_rest _ w.length w le_rfl, hd, ht, hf, sxL_sxL, sxL_sxL]
  unfold route
  simp only [Nat.add_sub_cancel, List.append_assoc]
  have e1 : (31 : ℤ) + 32 * (w.length : ℤ) = 32 * ((w.length + 1 : ℕ) : ℤ) - 1 := by
    push_cast; ring
  rw [e1]
  unfold sxL
  simp only [List.append_cancel_left_eq, List.append_cancel_right_eq]
  congr 1
  funext k
  rw [List.map_map]
  congr 1
  funext c
  show (c.1 + (32 * ((k : ℤ) + 1) - 1), c.2.1, c.2.2) = (c.1 + 31 + 32 * (k : ℤ), c.2.1, c.2.2)
  congr 1
  ring

/-- **A LIFT pass over a copy word is the `+7` shear of `uPass`**, every parity and word. -/
theorem lift_eq_shear (p b : Bool) (w : List Bool) :
    liftPass p ((b :: w).map fun x => (x, x)) = shearL 7 (uPass p b w) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lift_pieces_shear
  rw [uPass_shear]
  have h1 : (fun b => shearL 7 (uSt p b)) = fun b => liftSt p b b := funext fun b => l1 p b
  have h3 : (fun e => shearL 7 (uSeg p e)) =
      fun e => sxL 31 (if e then liftSegE p else liftSegW p) := by
    funext e
    cases e
    · exact l4 p
    · exact l3 p
  rw [h1, h3, l2 p, l5 p]
  unfold liftPass
  have hlen : ((b :: w).map fun x => (x, x)).length = w.length + 1 := by simp
  rw [hlen, route_eq _ _ _ _ b w, stations_dup]
  simp only [List.append_assoc]
  congr 1
  unfold stationsOf
  congr 1
  funext t
  congr 1
  simp only [List.length_cons]
  push_cast
  ring

/-- **OUT's `bterm` return is the unsheared route of `uPass`.** -/
theorem out_route_eq (p b : Bool) (w : List Bool) :
    outRoute p (w.length + 1) = uRoute p b w := by
  obtain ⟨o1, o2, o3, o4⟩ := out_pieces_eq
  have h3 : uSeg p = fun e => sxL 31 (if e then outSegE p else outSegW p) := by
    funext e
    cases e
    · exact o3 p
    · exact o2 p
  unfold outRoute uRoute
  rw [route_eq _ _ _ _ b w, h3, o1 p, o4 p]

/-- **One unsheared pass, two shears**: the TDM pass is its `-7` shear and the LIFT
pass over the copy word its `+7` shear. -/
theorem lift_tdm_common (p b : Bool) (w : List Bool) (u : Position 3) :
    ∃ U : List C, shearL (-7) U = (tdmSched p b w u).map (tdmLocal w u) ∧
      shearL 7 U = liftPass p ((b :: w).map fun x => (x, x)) :=
  ⟨uPass p b w, (tdm_eq_shear p b w u).symm, (lift_eq_shear p b w).symm⟩

end Tile.Section4.Round3.R5ChainTableEqsLiftPass

#print axioms Tile.Section4.Round3.R5ChainTableEqsLiftPass.uPass_shear
#print axioms Tile.Section4.Round3.R5ChainTableEqsLiftPass.tdm_eq_shear
#print axioms Tile.Section4.Round3.R5ChainTableEqsLiftPass.lift_eq_shear
#print axioms Tile.Section4.Round3.R5ChainTableEqsLiftPass.out_route_eq
#print axioms Tile.Section4.Round3.R5ChainTableEqsLiftPass.lift_tdm_common
