/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F12Turns
import Tile.MW17.Lemmas.F12Stop
import Mathlib.Data.Finset.Max
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# P9: the forward branch

The P9 case of the proof of MW17 Lemma 5.10 (the forward branch).  `full_visible` is R6 at P9: the
omitted edge does not hide glue `j` (the omitted-edge fact of the repaired Lemma 5.10, see
`docs/errata/mw17.md`).  `leaf` assembles the enclosing branch `D` of `P9Data` with its
nowhere-h-successful, same-visible-glue and turn clauses; the departure step it uses is
`local_departure` in this file.  The file is complete: no `sorry`, no `admit`, no `native_decide`,
no new axiom.
-/

namespace MW17.LeafP9

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop MW17.Turns

variable {Label : Type*} [DecidableEq Label]

def backW (P A : List (PTile Label)) (i j : ℕ) : List (PTile Label) :=
  (A.drop (j + 1)).map (trT (ps P i - ps P j))

def di (P A : List (PTile Label)) (i j L : ℕ) : List (PTile Label) :=
  (backW P A i j).take (L + 1)

/-- The first family, for the reference Q z = pumpL P i j (n + 1). -/
def Fam4 (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side) (i j n : ℕ)
    (H : List (PTile Label)) : Prop :=
  HSuccessful S m H ∧ ∃ r, j < r ∧ r + 1 ≤ n ∧ r + 1 < H.length ∧
    H.take (r + 1) = (pumpL P i j (n + 1)).take (r + 1) ∧
    TurnAt S s (pumpL P i j (n + 1)) r (tl H (r + 1)) ∧
    Visible H j ∧ SameVisibleGlueOnEll S m H P

/-- The forward translate of D_i[0..a] S. -/
def fwd (P : List (PTile Label)) (i j : ℕ) (X : List (PTile Label)) : List (PTile Label) :=
  X.map (trT (ps P j - ps P i))

structure P9Data (S : System 2 Label) (m : ℕ+) (P A U Sx : List (PTile Label)) (s : Side)
    (i j n L a t : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hn : j + 2 ≤ n
  memA : Fam4 S m P s i j n A
  latest : ∀ H, Fam4 S m P s i j n H → ¬ TurnsFrom S s H A
  agreeA : A.take (j + 2) = pumpL P i j (j + 2)
  hL : L + 1 ≤ (backW P A i j).length
  ha : a + 2 ≤ (di P A i j L).length
  hU : U = P.take (i + 1) ++ (di P A i j L).take (a + 1) ++ Sx
  memU : HSuccessful S m U
  turnU : TurnAt S s (P.take (i + 1) ++ di P A i j L) (i + 1 + a) (tl Sx 0)
  hSx : t + 1 ≤ Sx.length
  visU : Visible U i
  sameU : SameVisibleGlueOnEll S m U P
  grows : GrowsFrom S S.seedState (P.take (j + 1) ++
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t))
  low : NowhereHSuccessful m (P.take (j + 1) ++ fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take t))
  same : SameVisibleGlueOnEll S m
    (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)) P
  visJ : Visible (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)) j
  stop : (S.seed (trT (ps P j - ps P i) (tl Sx t)).1 ≠ none ∨
           ∃ b ∈ P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t),
             b.1 = (trT (ps P j - ps P i) (tl Sx t)).1) ∨
         (mid2 (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
             (j + a + t + 1) 0 = ell2 S m ∧
           ∀ u, HasGlue P u → mid2 P u 0 = ell2 S m →
             mid2 (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
               (j + a + t + 1) 1 < mid2 P u 1)

def branchD (P A Sx : List (PTile Label)) (i j L a t : ℕ) : List (PTile Label) :=
  fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1))

private theorem p9v_tl_take {X : List (PTile Label)} {q r : ℕ}
    (hq : q < r) : tl (X.take r) q = tl X q := by
  simp only [tl, List.getD, List.getElem?_take_of_lt hq]

private theorem p9v_tl_append_left {X Y : List (PTile Label)} {q : ℕ}
    (hq : q < X.length) : tl (X ++ Y) q = tl X q := by
  simp only [tl, List.getD, List.getElem?_append_left hq]

private theorem p9v_tl_append_right {X Y : List (PTile Label)} {q : ℕ}
    (hq : X.length ≤ q) : tl (X ++ Y) q = tl Y (q - X.length) := by
  simp only [tl, List.getD, List.getElem?_append_right hq]

private theorem p9v_tl_map {X : List (PTile Label)} {q : ℕ}
    (v : MW17.Pos) (hq : q < X.length) :
    tl (X.map (trT v)) q = trT v (tl X q) := by
  simp [tl, List.getD, hq]

private theorem p9v_tl_head {P R : List (PTile Label)} {k q : ℕ}
    (hk : k + 1 ≤ P.length) (hq : q < k + 1) :
    tl (P.take (k + 1) ++ R) q = tl P q := by
  have hl : (P.take (k + 1)).length = k + 1 := by
    simp only [List.length_take, Nat.min_eq_left hk]
  rw [p9v_tl_append_left (by omega : q < (P.take (k + 1)).length)]
  exact p9v_tl_take hq

private theorem p9v_tl_tail {P R : List (PTile Label)} {k q : ℕ}
    (hk : k + 1 ≤ P.length) :
    tl (P.take (k + 1) ++ R) (k + 1 + q) = tl R q := by
  have hl : (P.take (k + 1)).length = k + 1 := by
    simp only [List.length_take, Nat.min_eq_left hk]
  have hq : (P.take (k + 1)).length ≤ k + 1 + q := by omega
  rw [p9v_tl_append_right hq, hl]
  simp

private theorem p9v_tl_append_take {X Y : List (PTile Label)} {r q : ℕ}
    (hq : q < (X ++ Y.take r).length) :
    tl (X ++ Y.take r) q = tl (X ++ Y) q := by
  by_cases hx : q < X.length
  · rw [p9v_tl_append_left hx, p9v_tl_append_left hx]
  · have hx' : X.length ≤ q := by omega
    have hqr : q - X.length < r := by
      simp only [List.length_append, List.length_take] at hq
      omega
    rw [p9v_tl_append_right hx', p9v_tl_append_right hx']
    exact p9v_tl_take hqr

private theorem p9v_tl_forward_tail
    {P X Y : List (PTile Label)} {k q r : ℕ} (v : MW17.Pos)
    (hk : k + 1 ≤ P.length) (hq : q < (X ++ Y.take r).length) :
    tl (P.take (k + 1) ++ (X ++ Y.take r).map (trT v)) (k + 1 + q) =
      trT v (tl (X ++ Y) q) := by
  rw [p9v_tl_tail hk, p9v_tl_map v hq, p9v_tl_append_take hq]


private theorem p9g_tl_drop (X : List (PTile Label)) (r q : ℕ) :
    tl (X.drop r) q = tl X (r + q) := by
  simp only [tl, List.getD, List.getElem?_drop]

private theorem p9g_eq_of_tl {X Y : List (PTile Label)}
    (hl : X.length = Y.length)
    (ht : ∀ q, q < X.length → tl X q = tl Y q) : X = Y := by
  apply List.ext_getElem hl
  intro q hq hq'
  simpa [tl, List.getD, hq, hq'] using ht q hq

private theorem take_eq_of_take_eq
    {P Q : List (PTile Label)} {n m : ℕ}
    (h : P.take n = Q.take n) (hm : m ≤ n) :
    P.take m = Q.take m := by
  have h' := congrArg (fun X : List (PTile Label) => X.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using h'

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg (fun X : List (PTile Label) => tl X k) h
  simpa only [p9v_tl_take hk] using h'

private theorem ps_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    ps P k = ps Q k :=
  congrArg Prod.fst (tl_eq_of_take_eq h hk)

private theorem p9g_tl_mem {X : List (PTile Label)} {k : ℕ}
    (hk : k < X.length) : tl X k ∈ X := by
  simpa [tl, List.getD, hk] using List.getElem_mem hk

private theorem path_take {S : System 2 Label} {X : List (PTile Label)}
    (h : IsPath S X) (r : ℕ) : IsPath S (X.take r) := by
  have hr := List.length_take_le r X
  have hx := List.length_take_le' r X
  constructor
  · intro k hk
    have hkr : k + 1 < r := by omega
    have hkx : k + 1 < X.length := by omega
    rw [p9v_tl_take (by omega : k < r), p9v_tl_take hkr]
    exact h.1 k hkx
  · intro k q hk hq he
    have hkr : k < r := by omega
    have hqr : q < r := by omega
    have hkx : k < X.length := by omega
    have hqx : q < X.length := by omega
    change (tl (X.take r) k).1 = (tl (X.take r) q).1 at he
    rw [p9v_tl_take hkr, p9v_tl_take hqr] at he
    exact h.2 k q hkx hqx he

private theorem take_succ_tile (X : List (PTile Label)) {k : ℕ}
    (hk : k < X.length) : X.take (k + 1) = X.take k ++ [tl X k] := by
  simpa [tl, List.getD, hk] using List.take_succ_eq_append_getElem hk

private theorem path_at {S : System 2 Label} {X : List (PTile Label)}
    (h : IsPath S X) {k : ℕ} (hk : k + 1 < X.length) :
    IsPath S (X.take (k + 1) ++ [tl X (k + 1)]) := by
  rw [← take_succ_tile X hk]
  exact path_take h (k + 1 + 1)

private theorem p9g_alen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    j + 1 + (a + 2) ≤ A.length := by
  have hd : a + 2 ≤ (backW P A i j).length :=
    h.ha.trans (List.length_take_le' (L + 1) (backW P A i j))
  simp only [backW, List.length_map, List.length_drop] at hd
  omega

private theorem p9g_xlen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    ((di P A i j L).take (a + 1)).length = a + 1 := by
  have ha0 : a + 1 ≤ (di P A i j L).length := by have := h.ha; omega
  exact List.length_take_of_le ha0

private theorem p9g_front
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t q : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hq : q ≤ j) : tl A q = tl P q := by
  have he : tl (A.take (j + 2)) q = tl (pumpL P i j (j + 2)) q := by
    rw [h.agreeA]
  rw [p9v_tl_take (by omega : q < j + 2),
    tl_pumpL P (by omega : q < j + 2),
    pumpW_of_le P h.pair.1 hq] at he
  exact he

private theorem p9g_Afirst
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl A (j + 1) = pumpW P i j (j + 1) := by
  have he : tl (A.take (j + 2)) (j + 1) = tl (pumpL P i j (j + 2)) (j + 1) := by
    rw [h.agreeA]
  rw [p9v_tl_take (by omega : j + 1 < j + 2),
    tl_pumpL P (by omega : j + 1 < j + 2)] at he
  exact he

private theorem p9g_di_fwd
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t k : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hk : k < a + 2) :
    trT (ps P j - ps P i) (tl (di P A i j L) k) = tl A (j + 1 + k) := by
  have hkdi : k < (di P A i j L).length := by have := h.ha; omega
  have hkL : k < L + 1 := by
    have hh := List.length_take_le (L + 1) (backW P A i j)
    change (di P A i j L).length ≤ L + 1 at hh
    omega
  have hkback : k < (backW P A i j).length := by
    have hh := List.length_take_le' (L + 1) (backW P A i j)
    change (di P A i j L).length ≤ (backW P A i j).length at hh
    omega
  have hkdrop : k < (A.drop (j + 1)).length := by
    simpa only [backW, List.length_map] using hkback
  unfold di
  rw [p9v_tl_take hkL]
  unfold backW
  rw [p9v_tl_map (ps P i - ps P j) hkdrop, p9g_tl_drop,
    trT_trT, show (ps P i - ps P j) + (ps P j - ps P i) = 0 by abel,
    trT_zero]

private theorem p9g_fwdX
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    fwd P i j ((di P A i j L).take (a + 1)) =
      (A.drop (j + 1)).take (a + 1) := by
  have hx := p9g_xlen h
  have hA := p9g_alen h
  have ha : a + 1 ≤ (A.drop (j + 1)).length := by
    simp only [List.length_drop]
    omega
  apply p9g_eq_of_tl
  · simp only [fwd, List.length_map, hx, List.length_take, Nat.min_eq_left ha]
  · intro k hk
    have hk0 : k < a + 1 := by simpa only [fwd, List.length_map, hx] using hk
    change tl (((di P A i j L).take (a + 1)).map
      (trT (ps P j - ps P i))) k = tl ((A.drop (j + 1)).take (a + 1)) k
    rw [p9v_tl_map (ps P j - ps P i) (by omega),
      p9v_tl_take hk0, p9v_tl_take hk0, p9g_tl_drop]
    exact p9g_di_fwd h (by omega)

private theorem p9g_ulen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    U.length = i + 1 + (a + 1 + Sx.length) := by
  have hi : i + 1 ≤ P.length := by
    have hij : i < j := h.pair.1
    have hj : j + 1 < P.length := h.pair.2.1
    omega
  have hx := p9g_xlen h
  rw [h.hU]
  simp only [List.length_append, List.length_take, Nat.min_eq_left hi] at *
  omega

private theorem p9g_Dlen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    (branchD P A Sx i j L a t).length = a + t + 2 := by
  have ha0 : a + 1 ≤ (di P A i j L).length := by have := h.ha; omega
  simp only [branchD, fwd, List.length_map, List.length_append,
    List.length_take, Nat.min_eq_left ha0, Nat.min_eq_left h.hSx]
  omega

private theorem p9g_Dsource
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t k : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hk : k < (branchD P A Sx i j L a t).length) :
    tl (branchD P A Sx i j L a t) k =
      trT (ps P j - ps P i) (tl U (i + 1 + k)) := by
  let X := (di P A i j L).take (a + 1)
  have hi : i + 1 ≤ P.length := by
    have hij : i < j := h.pair.1
    have hj : j + 1 < P.length := h.pair.2.1
    omega
  have hUeq : U = P.take (i + 1) ++ (X ++ Sx) := by
    simpa only [X, List.append_assoc] using h.hU
  have hUt : tl U (i + 1 + k) = tl (X ++ Sx) k := by
    rw [hUeq]
    exact p9v_tl_tail hi
  have hk' : k < (X ++ Sx.take (t + 1)).length := by
    simpa only [branchD, fwd, List.length_map, X] using hk
  change tl ((X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) k =
    trT (ps P j - ps P i) (tl U (i + 1 + k))
  rw [p9v_tl_map (ps P j - ps P i) hk',
    p9v_tl_append_take hk', hUt]

private theorem p9g_Dconcat
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    branchD P A Sx i j L a t =
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t) ++
        [trT (ps P j - ps P i) (tl Sx t)] := by
  have ht : t < Sx.length := by have := h.hSx; omega
  rw [branchD, take_succ_tile Sx ht]
  simp only [fwd, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem p9g_Ddrop
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    (branchD P A Sx i j L a t).dropLast =
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t) := by
  rw [p9g_Dconcat h, List.dropLast_concat]

private theorem p9g_Dfirst
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl (branchD P A Sx i j L a t) 0 = tl A (j + 1) := by
  let X := (di P A i j L).take (a + 1)
  have hx : X.length = a + 1 := p9g_xlen h
  have hxp : 0 < X.length := by omega
  have hall : 0 < (X ++ Sx.take (t + 1)).length := by
    rw [List.length_append]
    omega
  change tl ((X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) 0 =
    tl A (j + 1)
  rw [p9v_tl_map (ps P j - ps P i) hall, p9v_tl_append_left hxp]
  change trT (ps P j - ps P i) (tl ((di P A i j L).take (a + 1)) 0) =
    tl A (j + 1)
  rw [p9v_tl_take (by omega : 0 < a + 1)]
  simpa only [Nat.add_zero] using p9g_di_fwd h (k := 0) (by omega)

private theorem p9g_EB
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    let E := P.take (j + 1) ++ branchD P A Sx i j L a t
    let B := P.take (j + 1) ++
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx)
    E.length ≤ B.length ∧ E.take E.length = B.take E.length := by
  let X := (di P A i j L).take (a + 1)
  let E := P.take (j + 1) ++ (X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))
  let B := P.take (j + 1) ++ (X ++ Sx).map (trT (ps P j - ps P i))
  change E.length ≤ B.length ∧ E.take E.length = B.take E.length
  have hj : j + 1 ≤ P.length := Nat.le_of_lt h.pair.2.1
  have hplen : (P.take (j + 1)).length = j + 1 := List.length_take_of_le hj
  have hx : X.length = a + 1 := p9g_xlen h
  have hy : (X ++ Sx.take (t + 1)).length = a + 1 + (t + 1) := by
    simp only [List.length_append, hx, List.length_take, Nat.min_eq_left h.hSx]
  have hv : (X ++ Sx).length = a + 1 + Sx.length := by
    simp only [List.length_append, hx]
  have he : E.length = j + 1 + (a + 1 + (t + 1)) := by
    simp only [E, List.length_append, List.length_map, hplen, hy]
  have hb : B.length = j + 1 + (a + 1 + Sx.length) := by
    simp only [B, List.length_append, List.length_map, hplen, hv]
  have hlen : E.length ≤ B.length := by have := h.hSx; omega
  refine ⟨hlen, ?_⟩
  rw [List.take_length]
  apply p9g_eq_of_tl
  · simp only [List.length_take, Nat.min_eq_left hlen]
  · intro k hk
    rw [p9v_tl_take hk]
    by_cases hk0 : k < j + 1
    · have he0 : tl E k = tl P k := p9v_tl_head hj hk0
      have hb0 : tl B k = tl P k := p9v_tl_head hj hk0
      exact he0.trans hb0.symm
    · have hq : k - (j + 1) < (X ++ Sx.take (t + 1)).length := by
        rw [hy]
        omega
      have hq' : k - (j + 1) < (X ++ Sx).length := by
        rw [hv]
        have := h.hSx
        omega
      change tl (P.take (j + 1) ++
        (X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) k =
        tl (P.take (j + 1) ++ (X ++ Sx).map (trT (ps P j - ps P i))) k
      rw [show k = j + 1 + (k - (j + 1)) by omega,
        p9v_tl_forward_tail (ps P j - ps P i) hj hq,
        p9v_tl_tail hj, p9v_tl_map (ps P j - ps P i) hq']


private def AngleTurn (s : Side) (W : List (PTile Label)) (k : ℕ) (x : PTile Label) : Prop :=
  match s with
  | .plus =>
      0 < tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k) ∧
      tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k) <
        tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k)
  | .minus =>
      0 < tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k) ∧
      tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k) <
        tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k)

private structure LocalDeparture (s : Side) (A B : List (PTile Label)) (β : ℕ) : Prop where
  pos : 0 < β
  lenA : β + 1 < A.length
  lenB : β + 1 < B.length
  pre : B.take (β + 1) = A.take (β + 1)
  angle : AngleTurn s A β (tl B (β + 1))

private theorem angle_of_turn {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {k : ℕ} {x : PTile Label}
    (h : TurnAt S s W k x) : AngleTurn s W k x := by
  cases s <;> exact ⟨h.2.2.2.1, h.2.2.2.2⟩

private theorem turn_of_angle {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {k : ℕ} {x : PTile Label}
    (hk : 0 < k) (hlen : k + 1 < W.length)
    (hp : IsPath S (W.take (k + 1) ++ [x]))
    (ha : AngleTurn s W k x) : TurnAt S s W k x := by
  cases s <;> exact ⟨hk, hlen, hp, ha.1, ha.2⟩

private theorem local_departure
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    LocalDeparture s A
      (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx))
      (j + 1 + a) := by
  let v := ps P j - ps P i
  let R := P.take (i + 1) ++ di P A i j L
  let B := P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx)
  let C := P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1))
  let β := j + 1 + a
  let k := i + 1 + a
  change LocalDeparture s A B β
  have hij : i < j := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by omega
  have hPjlen : (P.take (j + 1)).length = j + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hDi : a + 2 ≤ (di P A i j L).length := h.ha
  have hSx : 0 < Sx.length := by have := h.hSx; omega
  have hAlen := p9g_alen h
  have hB : B = C ++ fwd P i j Sx := by
    simp only [B, C, fwd, List.map_append, List.append_assoc]
  have hClen : C.length = β + 1 := by
    simp only [C, fwd, List.length_append, List.length_map]
    rw [hPjlen, List.length_take, Nat.min_eq_left (by omega)]
    dsimp [β]
    omega
  have hBlen : B.length = β + 1 + Sx.length := by
    rw [hB, List.length_append, hClen]
    simp only [fwd, List.length_map]
  have hpref : P.take (j + 1) = A.take (j + 1) := by
    apply p9g_eq_of_tl
    · simp only [List.length_take]
      omega
    · intro q hq
      have hq' : q < j + 1 := by simpa only [hPjlen] using hq
      rw [p9v_tl_take hq', p9v_tl_take hq']
      exact (p9g_front h (by omega : q ≤ j)).symm
  have hCA : C = A.take (β + 1) := by
    dsimp only [C]
    rw [p9g_fwdX h, hpref]
    have e : β + 1 = (j + 1) + (a + 1) := by dsimp [β]; omega
    rw [e]
    exact (List.take_add (l := A) (i := j + 1) (j := a + 1)).symm
  have hpre : B.take (β + 1) = A.take (β + 1) := by
    calc
      B.take (β + 1) = (C ++ fwd P i j Sx).take C.length := by rw [hB, hClen]
      _ = C := by simp
      _ = A.take (β + 1) := hCA
  have hshift : ∀ q, q < a + 2 →
      ps A (j + 1 + q) = ps R (i + 1 + q) + v := by
    intro q hq
    have hd := congrArg Prod.fst (p9g_di_fwd h (k := q) hq)
    have hr : tl R (i + 1 + q) = tl (di P A i j L) q :=
      p9v_tl_tail hiP
    change (tl (di P A i j L) q).1 + v = ps A (j + 1 + q) at hd
    change ps A (j + 1 + q) = (tl R (i + 1 + q)).1 + v
    rw [hr]
    exact hd.symm
  have hcur : ps A β = ps R k + v := by
    exact hshift a (by omega)
  have hnext : ps A (β + 1) = ps R (k + 1) + v := by
    simpa only [β, k, Nat.add_assoc] using hshift (a + 1) (by omega)
  have hprev : ps A (β - 1) = ps R (k - 1) + v := by
    by_cases ha0 : a = 0
    · have eβ : β - 1 = j := by dsimp [β]; omega
      have ek : k - 1 = i := by dsimp [k]; omega
      have hAj : ps A j = ps P j :=
        congrArg Prod.fst (p9g_front h (q := j) le_rfl)
      have hRi : ps R i = ps P i := by
        exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
      rw [eβ, ek, hAj, hRi]
      dsimp [v]
      abel
    · have eβ : β - 1 = j + 1 + (a - 1) := by dsimp [β]; omega
      have ek : k - 1 = i + 1 + (a - 1) := by dsimp [k]; omega
      rw [eβ, ek]
      exact hshift (a - 1) (by omega)
  have hBx : tl B (β + 1) = trT v (tl Sx 0) := by
    rw [hB, p9v_tl_append_right (by omega : C.length ≤ β + 1),
      show β + 1 - C.length = 0 by omega]
    change tl (Sx.map (trT v)) 0 = trT v (tl Sx 0)
    exact p9v_tl_map v hSx
  have hx : (tl B (β + 1)).1 = (tl Sx 0).1 + v := by
    rw [hBx]
    rfl
  have hin : ps A (β - 1) - ps A β = ps R (k - 1) - ps R k := by
    rw [hprev, hcur]
    abel
  have hnxt : ps A (β + 1) - ps A β = ps R (k + 1) - ps R k := by
    rw [hnext, hcur]
    abel
  have hact : (tl B (β + 1)).1 - ps A β = (tl Sx 0).1 - ps R k := by
    rw [hx, hcur]
    abel
  have htR : TurnAt S s R k (tl Sx 0) := h.turnU
  have hang : AngleTurn s A β (tl B (β + 1)) := by
    have ht := angle_of_turn htR
    cases s <;> simpa only [AngleTurn, hin, hnxt, hact] using ht
  refine ⟨?_, ?_, ?_, hpre, hang⟩
  · dsimp [β]
    omega
  · dsimp [β]
    omega
  · omega

private theorem compose_angle {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {a b : ℕ}
    (d : LocalDeparture s W1 W2 b)
    (hpath3 : IsPath S W3)
    (ha : a + 1 < W3.length)
    (h23 : W3.take (a + 1) = W2.take (a + 1))
    (t23 : TurnAt S s W2 a (tl W3 (a + 1))) :
    min a b + 1 < W1.length ∧ min a b + 1 < W3.length ∧
      W3.take (min a b + 1) = W1.take (min a b + 1) ∧
      TurnAt S s W1 (min a b) (tl W3 (min a b + 1)) := by
  rcases lt_trichotomy a b with hab | hab | hba
  · rw [Nat.min_eq_left (by omega : a ≤ b)]
    have hlen : a + 1 < W1.length := by have := d.lenA; omega
    have hp : W3.take (a + 1) = W1.take (a + 1) :=
      h23.trans (take_eq_of_take_eq d.pre (by omega))
    have hprev : ps W2 (a - 1) = ps W1 (a - 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hcur : ps W2 a = ps W1 a :=
      ps_eq_of_take_eq d.pre (by omega)
    have hnext : ps W2 (a + 1) = ps W1 (a + 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hpos : 0 < a := by cases s <;> exact t23.1
    have hp' : IsPath S (W1.take (a + 1) ++ [tl W3 (a + 1)]) := by
      simpa only [hp] using path_at hpath3 ha
    have hang : AngleTurn s W1 a (tl W3 (a + 1)) := by
      have ht := angle_of_turn t23
      cases s <;> simpa only [AngleTurn, hprev, hcur, hnext] using ht
    exact ⟨hlen, ha, hp, turn_of_angle hpos hlen hp' hang⟩
  · subst a
    rw [Nat.min_self]
    have hp : W3.take (b + 1) = W1.take (b + 1) := h23.trans d.pre
    have hprev : ps W2 (b - 1) = ps W1 (b - 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hcur : ps W2 b = ps W1 b :=
      ps_eq_of_take_eq d.pre (by omega)
    have hp' : IsPath S (W1.take (b + 1) ++ [tl W3 (b + 1)]) := by
      simpa only [hp] using path_at hpath3 ha
    have hang : AngleTurn s W1 b (tl W3 (b + 1)) := by
      have h12 := d.angle
      have h23' := angle_of_turn t23
      cases s with
      | plus =>
          dsimp only [AngleTurn] at h12 h23' ⊢
          rw [hprev, hcur] at h23'
          exact ⟨h12.1, lt_trans h12.2 h23'.2⟩
      | minus =>
          dsimp only [AngleTurn] at h12 h23' ⊢
          rw [hprev, hcur] at h23'
          exact ⟨h23'.1, lt_trans h23'.2 h12.2⟩
    exact ⟨d.lenA, ha, hp, turn_of_angle d.pos d.lenA hp' hang⟩
  · rw [Nat.min_eq_right (by omega : b ≤ a)]
    have hb : b + 1 < W3.length := by omega
    have hp : W3.take (b + 1) = W1.take (b + 1) :=
      (take_eq_of_take_eq h23 (by omega)).trans d.pre
    have hs : tl W3 (b + 1) = tl W2 (b + 1) :=
      tl_eq_of_take_eq h23 (by omega)
    have hp' : IsPath S (W1.take (b + 1) ++ [tl W3 (b + 1)]) := by
      simpa only [hp] using path_at hpath3 hb
    have hang : AngleTurn s W1 b (tl W3 (b + 1)) := by
      simpa only [hs] using d.angle
    exact ⟨d.lenA, hb, hp, turn_of_angle d.pos d.lenA hp' hang⟩

private theorem same_of_not_lower
    {S : System 2 Label} {m : ℕ+} {P W : List (PTile Label)} {v : ℕ}
    (hv : VisibleGlueOn P (ell2 S m) v)
    (hvW : HasGlue W v) (hm : mid2 W v = mid2 P v)
    (hn : ¬ LowerVisibleGlueOnEll S m W P) :
    SameVisibleGlueOnEll S m W P := by
  classical
  refine ⟨v, hv, hvW, ?_, ?_⟩
  · rw [hm]
    exact hv.2.1
  · intro q hq hqv hqell hqlo
    let F : Finset ℕ := (Finset.range W.length).filter
      (fun u => HasGlue W u ∧ mid2 W u 0 = ell2 S m)
    have memF : ∀ u, HasGlue W u → mid2 W u 0 = ell2 S m → u ∈ F := by
      intro u hu he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hu, he⟩
      change u + 1 < W.length at hu
      omega
    have hF : F.Nonempty := ⟨q, memF q hq hqell⟩
    obtain ⟨r, hr, hmin⟩ :=
      Finset.exists_min_image F (fun u => mid2 W u 1) hF
    have hr' : HasGlue W r ∧ mid2 W r 0 = ell2 S m :=
      (Finset.mem_filter.mp hr).2
    have hrvis : VisibleGlueOn W (ell2 S m) r := by
      refine ⟨hr'.1, hr'.2, ?_⟩
      intro u hu _ he hlo
      exact (not_lt_of_ge (hmin u (memF u hu he))) hlo
    have hrq : mid2 W r 1 ≤ mid2 W q 1 := hmin q (memF q hq hqell)
    have hrv : mid2 W r 1 < mid2 P v 1 := by
      have hm1 := congrFun hm 1
      omega
    apply hn
    refine ⟨r, hrvis, ?_⟩
    intro u hu
    by_cases huv : u = v
    · simpa only [huv] using hrv
    · have hnot := hv.2.2 u hu.1 huv hu.2.1
      omega

private theorem turn_clause_of_local
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    {D B : List (PTile Label)}
    (dep : LocalDeparture s A B (j + 1 + a))
    (hEB : (P.take (j + 1) ++ D).take (P.take (j + 1) ++ D).length =
      B.take (P.take (j + 1) ++ D).length)
    (hEBlen : (P.take (j + 1) ++ D).length ≤ B.length) :
    ∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp)
        (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P := by
  classical
  intro Rp b hb hW hturns
  let E := P.take (j + 1) ++ D
  let C := P.take (j + 1) ++ D.take (b + 1)
  let W := C ++ Rp
  change HSuccessful S m W at hW
  change TurnsFrom S s W E at hturns
  change ¬ Visible W j ∨ LowerVisibleGlueOnEll S m W P
  change E.take E.length = B.take E.length at hEB
  change E.length ≤ B.length at hEBlen
  have hjP : j + 1 < P.length := h.pair.2.1
  have hPlen : (P.take (j + 1)).length = j + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hDlen : (D.take (b + 1)).length = b + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hClen : C.length = j + 1 + b + 1 := by
    simp only [C, List.length_append, hPlen, hDlen]
    omega
  have hE : E = C ++ D.drop (b + 1) := by
    simp only [E, C, List.append_assoc, List.take_append_drop]
  have hWC : W.take C.length = C := by simp [W]
  have hEC : E.take C.length = C := by rw [hE]; simp
  have hCW : C.length ≤ W.length := by simp [W]
  have hCE : C.length ≤ E.length := by rw [hE]; simp
  have hWE : W.take (j + 1 + b + 1) = E.take (j + 1 + b + 1) := by
    rw [← hClen, hWC, hEC]
  have hWP : W.take (j + 1) = P.take (j + 1) := by
    simpa only [W, C, List.append_assoc, hPlen] using
      (show ((P.take (j + 1)) ++ (D.take (b + 1) ++ Rp)).take
          (P.take (j + 1)).length = P.take (j + 1) by simp)
  by_cases hV : Visible W j
  · right
    by_contra hnot
    obtain ⟨v, hv, _⟩ := h.hvis
    have hvi : v < i := h.pair.2.2.1 v hv
    have hij : i < j := h.pair.1
    have hvW : HasGlue W v := by
      change v + 1 < W.length
      omega
    have hm : mid2 W v = mid2 P v := by
      unfold mid2
      rw [ps_eq_of_take_eq hWP (by omega : v < j + 1),
        ps_eq_of_take_eq hWP (by omega : v + 1 < j + 1)]
    have hsame : SameVisibleGlueOnEll S m W P :=
      same_of_not_lower hv hvW hm hnot
    rcases hturns with ⟨α, hαW, hαpre, hαturn⟩
    have htE : TurnAt S s E α (tl W (α + 1)) := by
      cases s <;> simpa [TurnAt] using hαturn
    have hαE : α + 1 < E.length := by cases s <;> exact htE.2.1
    have hαpos : 0 < α := by cases s <;> exact htE.1
    have hαge : j + 1 + b ≤ α :=
      turn_index_ge hWE (by omega) (by omega) hαW htE
    have hαB : α + 1 < B.length := by omega
    have hpreEB : E.take (α + 1) = B.take (α + 1) :=
      take_eq_of_take_eq hEB (by omega)
    have hpreWB : W.take (α + 1) = B.take (α + 1) := hαpre.trans hpreEB
    have hprev : ps E (α - 1) = ps B (α - 1) :=
      ps_eq_of_take_eq hEB (by omega)
    have hcur : ps E α = ps B α := ps_eq_of_take_eq hEB (by omega)
    have hnext : ps E (α + 1) = ps B (α + 1) :=
      ps_eq_of_take_eq hEB (by omega)
    have htB : TurnAt S s B α (tl W (α + 1)) := by
      have hp : IsPath S (B.take (α + 1) ++ [tl W (α + 1)]) := by
        simpa only [hpreWB] using path_at hW.1.1 hαW
      have hang : AngleTurn s B α (tl W (α + 1)) := by
        have ht := angle_of_turn htE
        cases s <;> simpa only [AngleTurn, hprev, hcur, hnext] using ht
      exact turn_of_angle hαpos hαB hp hang
    obtain ⟨hμA, hμW, hμpre, hμturn⟩ :=
      compose_angle dep hW.1.1 hαW hpreWB htB
    have hjμ : j < min α (j + 1 + a) := lt_min (by omega) (by omega)
    have hWA : TurnsFrom S s W A := by
      refine ⟨min α (j + 1 + a), hμW, hμpre, ?_⟩
      cases s <;> simpa [TurnAt] using hμturn
    rcases h.memA.2 with ⟨ρ, hjρ, hρn, hρA, hρpre, hρturn, _, _⟩
    obtain ⟨_, hηW, hηpre, hηturn⟩ :=
      compose (S := S) (s := s)
        (W1 := pumpL P i j (n + 1)) (W2 := A) (W3 := W)
        (a := min α (j + 1 + a)) (b := ρ)
        hρA hρpre hρturn hμW hμpre hμturn
    have hjη : j < min (min α (j + 1 + a)) ρ := lt_min hjμ hjρ
    have hηρ : min (min α (j + 1 + a)) ρ ≤ ρ := Nat.min_le_right _ _
    have hFam : Fam4 S m P s i j n W := by
      refine ⟨hW, min (min α (j + 1 + a)) ρ,
        hjη, ?_, hηW, hηpre, hηturn, hV, hsame⟩
      omega
    exact h.latest W hFam hWA
  · exact Or.inl hV


/-- R6 at P9: the omitted edge does not hide glue j. -/
theorem full_visible {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {s : Side} {i j n L a t : ℕ}
    (h : P9Data S m P A U Sx s i j n L a t) :
    Visible (P.take (j + 1) ++ branchD P A Sx i j L a t) j := by
  let d : MW17.Pos := ps P j - ps P i
  let X := (di P A i j L).take (a + 1)
  let V := X ++ Sx
  let Y := X ++ Sx.take t
  let Y' := X ++ Sx.take (t + 1)
  let C := P.take (j + 1) ++ Y.map (trT d)
  let E := P.take (j + 1) ++ Y'.map (trT d)
  have hj0 : j + 1 < P.length := h.pair.2.1
  have hij : i < j := h.pair.1
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  have hjlen : (P.take (j + 1)).length = j + 1 := by
    simp only [List.length_take, Nat.min_eq_left hjP]
  have hilen : (P.take (i + 1)).length = i + 1 := by
    simp only [List.length_take, Nat.min_eq_left hiP]
  have hX : X.length = a + 1 := by
    have ha0 : a + 1 ≤ (di P A i j L).length := by
      have ha := h.ha
      omega
    simp only [X, List.length_take, Nat.min_eq_left ha0]
  have ht : t ≤ Sx.length := by have ht' := h.hSx; omega
  have hY : Y.length = a + 1 + t := by
    simp only [Y, List.length_append, List.length_take, hX, Nat.min_eq_left ht]
  have hY' : Y'.length = a + 1 + (t + 1) := by
    simp only [Y', List.length_append, List.length_take, hX,
      Nat.min_eq_left h.hSx]
  have hV : V.length = a + 1 + Sx.length := by
    simp only [V, List.length_append, hX]
  have hC : C.length = j + 1 + (a + 1 + t) := by
    simp only [C, List.length_append, List.length_map, hjlen, hY]
  have hE : E.length = j + 1 + (a + 1 + (t + 1)) := by
    simp only [E, List.length_append, List.length_map, hjlen, hY']
  have hUeq : U = P.take (i + 1) ++ V := by
    simpa only [V, X, List.append_assoc] using h.hU
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq, List.length_append, hilen, hV]
  have hUt (q : ℕ) : tl U (i + 1 + q) = tl V q := by
    rw [hUeq]
    exact p9v_tl_tail hiP
  have hEt (q : ℕ) (hq : q < Y'.length) :
      tl E (j + 1 + q) = trT d (tl V q) := by
    exact p9v_tl_forward_tail d hjP hq
  have hCt (q : ℕ) (hq : q < Y.length) :
      tl C (j + 1 + q) = trT d (tl V q) := by
    exact p9v_tl_forward_tail d hjP hq
  have hsame (q : ℕ) (hq : q < C.length) : tl E q = tl C q := by
    by_cases hqj : q < j + 1
    · have he : tl E q = tl P q := p9v_tl_head hjP hqj
      have hc : tl C q = tl P q := p9v_tl_head hjP hqj
      exact he.trans hc.symm
    · have hr : q - (j + 1) < Y.length := by rw [hY]; rw [hC] at hq; omega
      have hr' : q - (j + 1) < Y'.length := by rw [hY']; rw [hY] at hr; omega
      rw [show q = j + 1 + (q - (j + 1)) by omega, hEt _ hr', hCt _ hr]
  have hmid (q : ℕ) (hq : q + 1 < C.length) : mid2 E q = mid2 C q := by
    change (tl E q).1 + (tl E (q + 1)).1 = (tl C q).1 + (tl C (q + 1)).1
    rw [hsame q (by omega), hsame (q + 1) hq]
  have hEp (q : ℕ) (hq : q < Y'.length) :
      ps E (j + 1 + q) = ps U (i + 1 + q) + d := by
    change (tl E (j + 1 + q)).1 = (tl U (i + 1 + q)).1 + d
    rw [hEt q hq, hUt q]
    rfl
  have hEj : ps E j = ps P j := by
    exact congrArg Prod.fst (p9v_tl_head hjP (by omega : j < j + 1))
  have hUi : ps U i = ps P i := by
    rw [hUeq]
    exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
  have hEj1 : ps E (j + 1) = ps U (i + 1) + d := by
    simpa only [Nat.add_zero] using hEp 0 (by rw [hY']; omega)
  have hmidJ : mid2 E j = mid2 U i + (d + d) := by
    simp only [mid2]
    rw [hEj, hEj1, hUi]
    dsimp [d]
    abel
  have hmidLast : mid2 E (j + 1 + (a + t)) =
      mid2 U (i + 1 + (a + t)) + (d + d) := by
    simp only [mid2]
    rw [hEp (a + t) (by rw [hY']; omega)]
    rw [show j + 1 + (a + t) + 1 = j + 1 + (a + t + 1) by omega]
    rw [hEp (a + t + 1) (by rw [hY']; omega)]
    rw [show i + 1 + (a + t + 1) = i + 1 + (a + t) + 1 by omega]
    abel
  have hCvis : Visible C j := by
    simpa only [C, Y, X, d, fwd] using h.visJ
  change Visible E j
  refine ⟨?_, ?_, ?_⟩
  · change j + 1 < E.length
    rw [hE]
    omega
  · change (tl E (j + 1)).1 1 = (tl E j).1 1
    rw [hsame (j + 1) (by rw [hC]; omega), hsame j (by rw [hC]; omega)]
    exact hCvis.2.1
  · intro q hq hqj hbad
    by_cases hqc : q + 1 < C.length
    · apply hCvis.2.2 q hqc hqj
      rw [hmid q hqc, hmid j hCvis.1] at hbad
      exact hbad
    · have hlast : q = j + 1 + (a + t) := by
        change q + 1 < E.length at hq
        rw [hE] at hq
        rw [hC] at hqc
        omega
      subst q
      have hu : HasGlue U (i + 1 + (a + t)) := by
        change i + 1 + (a + t) + 1 < U.length
        rw [hUlen]
        have ht' := h.hSx
        omega
      apply h.visU.2.2 (i + 1 + (a + t)) hu (by omega)
      rw [hmidLast, hmidJ] at hbad
      simp only [Pi.add_apply] at hbad
      exact ⟨by omega, by omega⟩


private theorem p9g_mem_tl {X : List (PTile Label)} {x : PTile Label}
    (hx : x ∈ X) : ∃ q, q < X.length ∧ tl X q = x := by
  obtain ⟨q, hq, he⟩ := List.getElem_of_mem hx
  exact ⟨q, hq, by simpa [tl, List.getD, hq] using he⟩

private theorem p9g_Dlast
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl (branchD P A Sx i j L a t)
        ((branchD P A Sx i j L a t).length - 1) =
      trT (ps P j - ps P i) (tl Sx t) := by
  let C := fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)
  let z := trT (ps P j - ps P i) (tl Sx t)
  have hd : branchD P A Sx i j L a t = C ++ [z] := p9g_Dconcat h
  have he : tl (C ++ [z]) C.length = z := by
    rw [p9v_tl_append_right (by omega : C.length ≤ C.length)]
    simp [tl]
  simpa only [hd, List.length_append, List.length_singleton, Nat.add_sub_cancel] using he

private theorem p9_enclosing_from_structure
    {S : System 2 Label} {m : ℕ+} {P A U Sx D : List (PTile Label)}
    {s : Side} {i j n L a t : ℕ}
    (h : P9Data S m P A U Sx s i j n L a t)
    (hDdef : D = branchD P A Sx i j L a t)
    (hlenD : D.length = a + t + 2)
    (hsource : ∀ q, q < D.length →
      tl D q = trT (ps P j - ps P i) (tl U (i + 1 + q)))
    (hbound : ∀ q, q < D.length → i + 1 + q < U.length)
    (hdrop : D.dropLast = fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take t))
    (hzero : tl D 0 = tl A (j + 1))
    (hAj : tl A j = tl P j)
    (hAsucc : tl A (j + 1) = pumpW P i j (j + 1))
    (hlast : tl D (D.length - 1) =
      trT (ps P j - ps P i) (tl Sx t)) :
    EnclosingBranch S m P j D := by
  let d : MW17.Pos := ps P j - ps P i
  let E := P.take (j + 1) ++ D
  have hD2 : 2 ≤ D.length := by rw [hlenD]; omega
  have hj0 : j + 1 < P.length := h.pair.2.1
  have hij : i < j := h.pair.1
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  have hElen : E.length = j + 1 + D.length := by
    simp only [E, List.length_append, List.length_take, Nat.min_eq_left hjP]
  have hDne : D ≠ [] := by
    intro he
    rw [he] at hD2
    simp at hD2
  have hDpath : IsPath S D := by
    constructor
    · intro q hq
      rw [hsource q (by omega), hsource (q + 1) hq]
      have hu : i + 1 + q + 1 < U.length := by
        have hb := hbound (q + 1) hq
        omega
      have hb := h.memU.1.1.1 (i + 1 + q) hu
      simpa only [Nat.add_assoc] using interacts_translate d hb
    · intro q r hq hr hp
      change (tl D q).1 = (tl D r).1 at hp
      rw [hsource q hq, hsource r hr] at hp
      change ps U (i + 1 + q) + d = ps U (i + 1 + r) + d at hp
      have he := h.memU.1.1.2 (i + 1 + q) (i + 1 + r)
        (hbound q hq) (hbound r hr) (add_right_cancel hp)
      omega
  have hDinv : ∀ x ∈ D, x.2 ∈ S.tileSet := by
    intro x hx
    obtain ⟨q, hq, he⟩ := p9g_mem_tl hx
    rw [← he, hsource q hq]
    have hi := h.memU.1.2.2.2.2 (tl U (i + 1 + q))
      (p9g_tl_mem (hbound q hq))
    simpa only [trT] using hi
  have hpos0 : ps D 0 = ps P (j + 1) := by
    change (tl D 0).1 = ps P (j + 1)
    rw [hzero, hAsucc]
    exact pump_succ_pos h.pair.1
      h.pair.2.2.2.2.1.2 h.pair.2.2.2.2.2.1.2
  have hAlen : j + 1 < A.length := by
    obtain ⟨r, hjr, _, hrA, _, _, _, _⟩ := h.memA.2
    omega
  have hbond : Interacts S (tl P j) (tl D 0) := by
    have hb := h.memA.1.1.1.1 j hAlen
    rw [hAj, ← hzero] at hb
    exact hb
  have hfront (q : ℕ) (hq : q < j + 1) : ps E q = ps P q := by
    exact congrArg Prod.fst (p9v_tl_head hjP hq)
  have htail (q : ℕ) (hq : q < D.length) :
      ps E (j + 1 + q) = ps U (i + 1 + q) + d := by
    change (tl (P.take (j + 1) ++ D) (j + 1 + q)).1 =
      (tl U (i + 1 + q)).1 + d
    rw [p9v_tl_tail hjP, hsource q hq]
    rfl
  have hUi : ps U i = ps P i := by
    change (tl U i).1 = (tl P i).1
    rw [h.hU, List.append_assoc]
    exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
  have hEzero : ps E (j + 1) = ps D 0 := by
    have ht := p9v_tl_tail (P := P) (R := D) (k := j) (q := 0) hjP
    simpa only [Nat.add_zero, ps, E] using congrArg Prod.fst ht
  have hnb : ∀ q, q + 2 < E.length → ps E (q + 2) ≠ ps E q := by
    intro q hq hback
    by_cases hbefore : q + 2 ≤ j
    · rw [hfront (q + 2) (by omega), hfront q (by omega)] at hback
      have he := h.hP.1.1.2 (q + 2) q (by omega) (by omega) hback
      omega
    · by_cases hseam : q + 2 = j + 1
      · have hx : ps E (q + 2) = ps P (q + 2) := by
          rw [hseam, hEzero, hpos0]
        rw [hx, hfront q (by omega)] at hback
        have he := h.hP.1.1.2 (q + 2) q (by omega) (by omega) hback
        omega
      · have hqj : j ≤ q := by omega
        by_cases heq : q = j
        · subst q
          have hE2 : ps E (j + 2) = ps U (i + 2) + d := by
            simpa only [Nat.add_assoc] using htail 1 (by omega)
          have hEj : ps E j = ps U i + d := by
            rw [hfront j (by omega), hUi]
            dsimp [d]
            abel
          rw [hE2, hEj] at hback
          have hi2 : i + 2 < U.length := by
            have hb := hbound 1 (by omega)
            omega
          have he := h.memU.1.1.2 (i + 2) i hi2 (by omega)
            (add_right_cancel hback)
          omega
        · let r := q - (j + 1)
          have hqr : j + 1 + r = q := by dsimp [r]; omega
          have hr2 : r + 2 < D.length := by
            rw [hElen] at hq
            dsimp [r]
            omega
          have hE0 : ps E q = ps U (i + 1 + r) + d := by
            rw [← hqr]
            exact htail r (by omega)
          have hE2 : ps E (q + 2) = ps U (i + 1 + (r + 2)) + d := by
            rw [show q + 2 = j + 1 + (r + 2) by omega]
            exact htail (r + 2) hr2
          rw [hE2, hE0] at hback
          have he := h.memU.1.1.2 (i + 1 + (r + 2)) (i + 1 + r)
            (hbound (r + 2) hr2) (hbound r (by omega)) (add_right_cancel hback)
          omega
  have hgrows : GrowsFrom S S.seedState (P.take (j + 1) ++ D.dropLast) := by
    rw [hdrop]
    exact h.grows
  have hvis : Visible (P.take (j + 1) ++ D.dropLast) j := by
    rw [hdrop]
    exact h.visJ
  have hmidEnd : mid2 E (j + a + t + 1) = mid2 D (D.length - 2) := by
    change (tl E (j + a + t + 1)).1 + (tl E (j + a + t + 1 + 1)).1 =
      (tl D (D.length - 2)).1 + (tl D (D.length - 2 + 1)).1
    rw [show j + a + t + 1 = j + 1 + (D.length - 2) by omega]
    rw [show j + 1 + (D.length - 2) + 1 = j + 1 + (D.length - 2 + 1) by omega]
    rw [p9v_tl_tail hjP, p9v_tl_tail hjP]
  have hfull : (P.take (j + 1) ++ fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take (t + 1))) = E := by
    dsimp [E]
    rw [hDdef]
    rfl
  refine ⟨h.hP, ?_, h.pair.2.1, hDne, hDpath, hDinv, hnb,
    hgrows, hpos0, hbond, hvis, ?_⟩
  · obtain ⟨v, hv, _⟩ := h.hvis
    have hvi := h.pair.2.2.1 v hv
    exact ⟨v, hv, by omega⟩
  · rcases h.stop with hcollision | hcross
    · left
      rcases hcollision with hseed | ⟨x, hx, hxp⟩
      · left
        change S.seed (tl D (D.length - 1)).1 ≠ none
        rw [hlast]
        exact hseed
      · have hx' : x ∈ P.take (j + 1) ++ D.dropLast := by
          rw [hdrop]
          exact hx
        rcases List.mem_append.mp hx' with hxP | hxD
        · right
          refine ⟨x, hxP, ?_⟩
          change x.1 = (tl D (D.length - 1)).1
          rw [hlast]
          exact hxp
        · exfalso
          obtain ⟨q, hq, he⟩ := p9g_mem_tl hxD
          have hdl : D.dropLast.length = D.length - 1 := by
            rw [List.dropLast_eq_take, List.length_take]
            omega
          rw [hdl] at hq
          have hqt : tl D.dropLast q = tl D q := by
            rw [List.dropLast_eq_take]
            exact p9v_tl_take hq
          have hqx : tl D q = x := hqt.symm.trans he
          have hpos : ps D q = ps D (D.length - 1) := by
            change (tl D q).1 = (tl D (D.length - 1)).1
            rw [hqx, hlast]
            exact hxp
          have heq := hDpath.2 q (D.length - 1) (by omega) (by omega) hpos
          omega
    · right
      rw [hfull] at hcross
      refine ⟨hD2, ?_, ?_⟩
      · exact (congrFun hmidEnd 0).symm.trans hcross.1
      · intro q hq hqell
        rw [← congrFun hmidEnd 1]
        exact hcross.2 q hq hqell

/-- The leaf. -/
theorem leaf {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    let D := branchD P A Sx i j L a t
    EnclosingBranch S m P j D ∧
      NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
        HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
        TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp) (P.take (j + 1) ++ D) →
        ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
          LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P) ∧
      Visible (P.take (j + 1) ++ D) j := by
  let D := branchD P A Sx i j L a t
  change EnclosingBranch S m P j D ∧
    NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp) (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P) ∧
    Visible (P.take (j + 1) ++ D) j
  have hlen : D.length = a + t + 2 := p9g_Dlen h
  have hd : D.dropLast = fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take t) := p9g_Ddrop h
  have hbound : ∀ q, q < D.length → i + 1 + q < U.length := by
    intro q hq
    have hu := p9g_ulen h
    have hs := h.hSx
    omega
  have henc : EnclosingBranch S m P j D :=
    p9_enclosing_from_structure h rfl hlen
      (fun q hq => p9g_Dsource h hq) hbound hd
      (p9g_Dfirst h) (p9g_front h le_rfl) (p9g_Afirst h) (p9g_Dlast h)
  obtain ⟨hEBlen, hEB⟩ := p9g_EB h
  refine ⟨henc, ?_, ?_, ?_, full_visible h⟩
  · rw [hd]
    exact h.low
  · rw [hd]
    exact h.same
  · exact turn_clause_of_local h (local_departure h) hEB hEBlen

end MW17.LeafP9
