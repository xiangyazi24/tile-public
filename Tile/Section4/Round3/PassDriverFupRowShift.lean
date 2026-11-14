/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRouteShiftBase
public import Tile.Section4.Round3.PassDriverFUPStockShiftData
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-!
# The FUP row condition from the pass relabelling (structural)

Pass `j` of the FUP stock is pass `0` relabelled: row `s + 876` carries `psi` of the code of row `s`
on every face (`shift_fwd`), row `s - 876` carries `tau` of the code of row `s` (`shift_back`); `psi`
and `tau` are maps on codes alone.  Two linear checks of the stock establish this, a third records
which codes occur in pass `0` (`pass0_mask`), and a fourth, per pass-`0` face, follows the face code
along the passes (`census`).  From these, the receivers of row `r + 876 j` are those of row `r`
shifted by `876 j` (`rowShift_struct`): a stock row carries the relabelled code exactly when the
row `876 j` below carries the code (`bucket_shift`, increasing buckets with the same members are
equal).  No route is read and no receiver is compared row by row.

The exceptions are the designed ones: the launch tile's `zm` face (`launchZmB`, label shared with
the previous pass) and, at the last pass, the head's last `zp` face (it meets the FAN face), which is
only needed before the last pass.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupRouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverFUPPieceGenerated

/-! ## Increasing lists -/

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem pairwise_map_add (n : ℕ) {a : List ℕ} (h : a.Pairwise (· < ·)) :
    (a.map (· + n)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hlt => Nat.add_lt_add_right hlt n

/-- **A bucket of a relabelled code is the shifted bucket.**  If row `s` carries `w` exactly when
row `s - n` carries `v`, the increasing bucket of `w` is that of `v` plus `n`. -/
theorem bucket_shift {N n v w : ℕ} {code : ℕ → ℕ} {B : ℕ → List ℕ}
    (hB : ∀ u s, s ∈ B u ↔ s < N ∧ code s = u) (hinc : ∀ u, (B u).Pairwise (· < ·))
    (hfwd : ∀ s, s < N → code s = v → s + n < N ∧ code (s + n) = w)
    (hback : ∀ s, s < N → code s = w → n ≤ s ∧ code (s - n) = v) :
    B w = (B v).map (· + n) := by
  apply eq_of_mem_iff (hinc w) (pairwise_map_add n (hinc v))
  intro s
  rw [hB, List.mem_map]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨hn, hv⟩ := hback s hs hc
    exact ⟨s - n, (hB v _).2 ⟨by omega, hv⟩, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htN, htv⟩ := (hB v t).1 ht
    exact hfwd t htN htv

/-- Adjacent elements increase. -/
def incB : List ℕ → Bool
  | a :: b :: l => decide (a < b) && incB (b :: l)
  | _ => true

theorem pairwise_of_incB : ∀ l : List ℕ, incB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
      simp only [incB, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := pairwise_of_incB (b :: l) h.2
      refine List.Pairwise.cons (fun c hc => ?_) ih
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-! ## The stock as face codes -/

/-- The face code of stock row `s` in direction `e` (`0` for a blank face or past the end). -/
def fcode (s : ℕ) (e : Direction 3) : ℕ := faceCode (inventoryTileAt s e)

/-- `fcode` through the literal trees, for the kernel checks. -/
noncomputable def fcodeF (s : ℕ) (e : Direction 3) : ℕ := faceCode (fastTileAt s e)

theorem fcodeF_eq : fcodeF = fcode := by
  funext s e
  simp only [fcodeF, fcode, fastTileAt_eq]

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets (`PassDriverFUPStock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing (`PassDriverFUPStock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

/-! ## The relabelling, checked on the stock -/

/-- One pass forward, on codes. -/
noncomputable def psi (u : ℕ) : ℕ := (psiTree.get? u).getD 0

/-- One pass back, on codes. -/
noncomputable def tau (u : ℕ) : ℕ := (tauTree.get? u).getD 0

/-- `j` passes forward. -/
noncomputable def psiIter : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => psi (psiIter k v)

/-- `j` passes back. -/
noncomputable def tauIter : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => tau (tauIter k v)

theorem psi_zero : psi 0 = 0 := by decide +kernel

theorem psiIter_zero : ∀ k, psiIter k 0 = 0
  | 0 => rfl
  | k + 1 => by rw [psiIter, psiIter_zero k, psi_zero]

/-! One check per pass, read through the literal trees. -/

private theorem shiftA_0 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 0 + i.val + 876) e == psi (fcodeF (876 * 0 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_1 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 1 + i.val + 876) e == psi (fcodeF (876 * 1 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_2 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 2 + i.val + 876) e == psi (fcodeF (876 * 2 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_3 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 3 + i.val + 876) e == psi (fcodeF (876 * 3 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_4 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 4 + i.val + 876) e == psi (fcodeF (876 * 4 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_5 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 5 + i.val + 876) e == psi (fcodeF (876 * 5 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_6 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 6 + i.val + 876) e == psi (fcodeF (876 * 6 + i.val) e)) = true := by
  decide +kernel

private theorem shiftA_7 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 7 + i.val + 876) e == psi (fcodeF (876 * 7 + i.val) e)) = true := by
  decide +kernel

private theorem shiftB_0 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 0 + i.val) e == tau (fcodeF (876 * 0 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_1 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 1 + i.val) e == tau (fcodeF (876 * 1 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_2 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 2 + i.val) e == tau (fcodeF (876 * 2 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_3 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 3 + i.val) e == tau (fcodeF (876 * 3 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_4 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 4 + i.val) e == tau (fcodeF (876 * 4 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_5 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 5 + i.val) e == tau (fcodeF (876 * 5 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_6 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 6 + i.val) e == tau (fcodeF (876 * 6 + i.val + 876) e)) = true := by
  decide +kernel

private theorem shiftB_7 : ∀ i : Fin 876, (directions 3).all (fun e =>
    fcodeF (876 * 7 + i.val) e == tau (fcodeF (876 * 7 + i.val + 876) e)) = true := by
  decide +kernel

private theorem pass0_mask : ∀ i : Fin 876,
    (directions 3).all (fun e => (pass0Mask e).testBit (fcodeF i.val e)) = true := by
  decide +kernel

private theorem fan_codes : (directions 3).all (fun e =>
    fcodeF 7884 e == fanCodeA e && fcodeF 7885 e == fanCodeB e) = true := by
  decide +kernel

theorem all_dir {P : Direction 3 → Bool} (h : (directions 3).all P = true) (e : Direction 3) :
    P e = true :=
  List.all_eq_true.mp h e (mem_directions e)

/-- **Row `s + 876` carries `psi` of the codes of row `s`.** -/
theorem shift_fwd (s : ℕ) (hs : s < 7008) (e : Direction 3) :
    fcode (s + 876) e = psi (fcode s e) := by
  rw [← fcodeF_eq]
  have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hq : s / 876 < 8 := by omega
  have key : ∀ b, b < 8 → (directions 3).all (fun e =>
      fcodeF (876 * b + s % 876 + 876) e == psi (fcodeF (876 * b + s % 876) e)) = true := by
    intro b hb
    match b, hb with
    | 0, _ => exact shiftA_0 ⟨s % 876, hm⟩
    | 1, _ => exact shiftA_1 ⟨s % 876, hm⟩
    | 2, _ => exact shiftA_2 ⟨s % 876, hm⟩
    | 3, _ => exact shiftA_3 ⟨s % 876, hm⟩
    | 4, _ => exact shiftA_4 ⟨s % 876, hm⟩
    | 5, _ => exact shiftA_5 ⟨s % 876, hm⟩
    | 6, _ => exact shiftA_6 ⟨s % 876, hm⟩
    | 7, _ => exact shiftA_7 ⟨s % 876, hm⟩
    | n + 8, h => exact absurd h (by omega)
  have h := beq_iff_eq.mp (all_dir (key _ hq) e)
  rwa [Nat.div_add_mod] at h

/-- **Row `s - 876` carries `tau` of the codes of row `s`.** -/
theorem shift_back (s : ℕ) (h1 : 876 ≤ s) (h2 : s < 7884) (e : Direction 3) :
    fcode (s - 876) e = tau (fcode s e) := by
  rw [← fcodeF_eq]
  have hm : (s - 876) % 876 < 876 := Nat.mod_lt _ (by decide)
  have hq : (s - 876) / 876 < 8 := by omega
  have key : ∀ b, b < 8 → (directions 3).all (fun e =>
      fcodeF (876 * b + (s - 876) % 876) e ==
        tau (fcodeF (876 * b + (s - 876) % 876 + 876) e)) = true := by
    intro b hb
    match b, hb with
    | 0, _ => exact shiftB_0 ⟨(s - 876) % 876, hm⟩
    | 1, _ => exact shiftB_1 ⟨(s - 876) % 876, hm⟩
    | 2, _ => exact shiftB_2 ⟨(s - 876) % 876, hm⟩
    | 3, _ => exact shiftB_3 ⟨(s - 876) % 876, hm⟩
    | 4, _ => exact shiftB_4 ⟨(s - 876) % 876, hm⟩
    | 5, _ => exact shiftB_5 ⟨(s - 876) % 876, hm⟩
    | 6, _ => exact shiftB_6 ⟨(s - 876) % 876, hm⟩
    | 7, _ => exact shiftB_7 ⟨(s - 876) % 876, hm⟩
    | n + 8, h => exact absurd h (by omega)
  have h := beq_iff_eq.mp (all_dir (key _ hq) e)
  rw [Nat.div_add_mod, Nat.sub_add_cancel h1] at h
  exact h

theorem in_pass0Mask (s : ℕ) (hs : s < 876) (e : Direction 3) :
    (pass0Mask e).testBit (fcode s e) = true := by
  rw [← fcodeF_eq]
  exact all_dir (pass0_mask ⟨s, hs⟩) e

theorem fan_eq (e : Direction 3) : fcode 7884 e = fanCodeA e ∧ fcode 7885 e = fanCodeB e := by
  rw [← fcodeF_eq]
  have h := all_dir fan_codes e
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem shift_iter (s : ℕ) (e : Direction 3) :
    ∀ k, s + 876 * k < 7884 → fcode (s + 876 * k) e = psiIter k (fcode s e)
  | 0, _ => rfl
  | k + 1, hk => by
      rw [show s + 876 * (k + 1) = s + 876 * k + 876 by ring, shift_fwd _ (by omega),
        shift_iter s e k (by omega)]
      rfl

theorem shift_back_iter (s : ℕ) (e : Direction 3) :
    ∀ k, 876 * k ≤ s → s < 7884 → fcode (s - 876 * k) e = tauIter k (fcode s e)
  | 0, _, _ => rfl
  | k + 1, hk, hs => by
      rw [show s - 876 * (k + 1) = s - 876 * k - 876 by omega,
        shift_back _ (by omega) (by omega), shift_back_iter s e k (by omega) hs]
      rfl

/-! ## The census of the pass-`0` faces -/

/-- The face `d` of pass-`0` row `r` keeps its receivers for `m` passes: its code is blank, or
it occurs in no pass from `p` on (`tau^p` of it is blank) and no FAN row, and its relabelled codes
`psi^k` (`k = 1..m`) are not blank and occur in no pass-`0` row and no FAN row on the receiving
side. -/
noncomputable def faceOK (p m r : ℕ) (d : Direction 3) : Bool :=
  let v := fcodeF r d
  let e := d.opposite
  v == 0 || (tauIter p v == 0 && v != fanCodeA e && v != fanCodeB e &&
    (List.range m).all fun k =>
      let w := psiIter (k + 1) v
      w != 0 && !(pass0Mask e).testBit w && w != fanCodeA e && w != fanCodeB e)

/-- The head's last `zp` face meets the FAN face at the last pass. -/
def headLastZpB (r : ℕ) (d : Direction 3) : Bool :=
  decide (d = zp) && (r == 432 || r == 875)

/-- The census of one pass-`0` row (the head's last `zp` face is received by the next pass's
launch, so its code occurs in passes `0` and `1`). -/
noncomputable def censusB (r : ℕ) : Bool :=
  !decide (r < 876) || (directions 3).all fun d =>
    launchZmB r d || faceOK 1 8 r d || (headLastZpB r d && faceOK 2 7 r d)

private theorem census_0 : ∀ r : Fin 128, censusB (128 * 0 + r.val) = true := by
  decide +kernel

private theorem census_1 : ∀ r : Fin 128, censusB (128 * 1 + r.val) = true := by
  decide +kernel

private theorem census_2 : ∀ r : Fin 128, censusB (128 * 2 + r.val) = true := by
  decide +kernel

private theorem census_3 : ∀ r : Fin 128, censusB (128 * 3 + r.val) = true := by
  decide +kernel

private theorem census_4 : ∀ r : Fin 128, censusB (128 * 4 + r.val) = true := by
  decide +kernel

private theorem census_5 : ∀ r : Fin 128, censusB (128 * 5 + r.val) = true := by
  decide +kernel

private theorem census_6 : ∀ r : Fin 128, censusB (128 * 6 + r.val) = true := by
  decide +kernel

theorem census (r : ℕ) (hr : r < 876) : censusB r = true :=
  blocks_cover (fun n => censusB n = true) census_0 census_1 census_2 census_3 census_4 census_5
    census_6 ⟨r, hr⟩

/-! ## Receivers shift along the passes -/

theorem faceOK_mono {p m m' r : ℕ} {d : Direction 3} (hm : m' ≤ m)
    (h : faceOK p m r d = true) : faceOK p m' r d = true := by
  unfold faceOK at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, fun k hk => h2 k (by omega)⟩

theorem faceOK_spec {p m r : ℕ} {d : Direction 3} (h : faceOK p m r d = true) :
    fcode r d = 0 ∨ (tauIter p (fcode r d) = 0 ∧ fcode r d ≠ fanCodeA d.opposite ∧
      fcode r d ≠ fanCodeB d.opposite ∧ ∀ k, k < m →
        psiIter (k + 1) (fcode r d) ≠ 0 ∧
        (pass0Mask d.opposite).testBit (psiIter (k + 1) (fcode r d)) = false ∧
        psiIter (k + 1) (fcode r d) ≠ fanCodeA d.opposite ∧
        psiIter (k + 1) (fcode r d) ≠ fanCodeB d.opposite) := by
  unfold faceOK at h
  rw [fcodeF_eq] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, h3, fun k hk => ?_⟩
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h4 k hk
    exact ⟨a, b, c, d⟩

/-- **The receivers of row `r + 876 j` are those of row `r` shifted by `876 j`**, for a pass-`0`
face that keeps its receivers for `j` passes. -/
theorem rowShift_struct (p j r : ℕ) (hp : 1 ≤ p) (hpj : p + j ≤ 9) (hr : r < 876)
    (d : Direction 3) (hok : faceOK p j r d = true) : RowShiftDir (876 * j) r d := by
  unfold RowShiftDir
  have hj : j ≤ 8 := by omega
  have hw : fcode (r + 876 * j) d = psiIter j (fcode r d) := shift_iter r d j (by omega)
  rw [stockR_fcode, stockR_fcode, hw]
  by_cases hv0 : fcode r d = 0
  · rw [hv0, psiIter_zero]
    simp
  rcases faceOK_spec hok with h0 | ⟨ht, hA, hB, hk⟩
  · exact absurd h0 hv0
  set e := d.opposite with he
  set v := fcode r d with hv
  have hw0 : psiIter j v ≠ 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · exact hv0
    · have := (hk (j - 1) (by omega)).1
      rwa [Nat.sub_add_cancel hjp] at this
  rw [if_neg hw0, if_neg hv0]
  apply Array.toList_inj.mp
  rw [Array.toList_map]
  -- a row carrying `v` in direction `e` lies in the first `p` passes
  have hpass0 : ∀ s, s < stockCount → fcode s e = v → s < 876 * p := by
    intro s hs hsv
    by_contra hge
    have hs' : s < 7886 := hs
    by_cases hfan : 7884 ≤ s
    · rcases (show s = 7884 ∨ s = 7885 by omega) with rfl | rfl
      · exact hA (hsv.symm.trans (fan_eq e).1)
      · exact hB (hsv.symm.trans (fan_eq e).2)
    · have h1 := shift_back_iter s e p (by omega) (by omega)
      rw [hsv, ht] at h1
      have h2 := shift_iter (s - 876 * p) e p (by omega)
      rw [h1, psiIter_zero, Nat.sub_add_cancel (by omega), hsv] at h2
      exact hv0 h2
  -- going back one pass along the relabelled codes
  have hstep : ∀ k, k < j → tau (psiIter (k + 1) v) = psiIter k v := by
    intro k hkj
    have h1 := shift_back (r + 876 * (k + 1)) (by omega) (by omega) d
    rw [shift_iter r d (k + 1) (by omega),
      show r + 876 * (k + 1) - 876 = r + 876 * k by omega, shift_iter r d k (by omega)] at h1
    exact h1.symm
  have aux : ∀ k, k ≤ j → ∀ s, s < stockCount → fcode s e = psiIter k v →
      876 * k ≤ s ∧ fcode (s - 876 * k) e = v := by
    intro k
    induction k with
    | zero => intro _ s _ hs; exact ⟨Nat.zero_le _, by simpa [psiIter] using hs⟩
    | succ k ih =>
      intro hkj s hs hsu
      obtain ⟨hu0, hm, hfa, hfb⟩ := hk k (by omega)
      have hs' : s < 7886 := hs
      have h876 : 876 ≤ s := by
        by_contra hlt
        have := in_pass0Mask s (by omega) e
        rw [hsu] at this
        rw [this] at hm
        exact Bool.noConfusion hm
      have h7884 : s < 7884 := by
        by_contra hge
        rcases (show s = 7884 ∨ s = 7885 by omega) with rfl | rfl
        · exact hfa (hsu.symm.trans (fan_eq e).1)
        · exact hfb (hsu.symm.trans (fan_eq e).2)
      have hb := shift_back s h876 h7884 e
      rw [hsu, hstep k (by omega)] at hb
      obtain ⟨h1, h2⟩ := ih (by omega) (s - 876) (by omega) hb
      refine ⟨by omega, ?_⟩
      rw [show s - 876 * (k + 1) = s - 876 - 876 * k by omega]
      exact h2
  exact bucket_shift (N := stockCount) (code := fun s => fcode s e)
    (B := fun u => (indexBucket (directionRows e) u).toList)
    (fun u s => mem_bucket e u s) (bucket_inc e)
    (fun s hs hsv => by
      have h0 := hpass0 s hs hsv
      refine ⟨by change s + 876 * j < 7886; omega, ?_⟩
      show fcode (s + 876 * j) e = psiIter j v
      rw [shift_iter s e j (by omega)]
      exact congrArg (psiIter j) hsv)
    (fun s hs hsw => aux j le_rfl s hs hsw)

/-- **The row condition of every pass-`0` face**, from the census: the launch `zm` face is the
designed exception; the head's last `zp` face keeps its receivers before the last pass. -/
theorem rowShift_census (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (d : Direction 3) : launchZmB r d = true ∨ RowShiftDir (876 * j) r d := by
  have h := census r hr
  unfold censusB at h
  rw [show (!decide (r < 876)) = false by simp [hr], Bool.false_or] at h
  have hd := all_dir h d
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
  rcases hd with (hz | hf) | ⟨hl, hf⟩
  · exact Or.inl hz
  · exact Or.inr (rowShift_struct 1 j r le_rfl (by omega) hr d (faceOK_mono (by omega) hf))
  · simp only [headLastZpB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq] at hl
    have hj7 : j ≤ 7 := by omega
    exact Or.inr (rowShift_struct 2 j r (by decide) (by omega) hr d (faceOK_mono hj7 hf))

end Tile.Section4.Round3.PassDriverFupRouteShift
