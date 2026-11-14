/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectSites
public import Tile.Section4.Round3.PassDriverBFScan

@[expose] public section


/-!
# The site formula: station `siteBit` is the `p4` bit of flag site `k`

`R5SelectSites.siteBit n w k = 131 + 180 w + 6k + 6⌊k/n⌋ + 6⌊k/4n⌋` was checked there
against the physical CB/P replay.  This file proves it on the word:

`written_site`: for every content with fifteen counters of width `w` and full segments
(`Content.WF`), every marks `mk`, record `1 ≤ r ≤ n`, segment `s` and ordinal `j < n`,
bit `siteBit n w (4n(r-1) + ns + j)` of the station row `true :: (render c mk).flatMap encF`
(header station, then the encoding) is the T mark of flag `j` of segment `s` of record `r`:
`decide (mk.live = some (r, s)) && decide (mk.t = some j)`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectSiteIndex

open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Paper.SideEncoder (Mark)

/-- The bit row of a word. -/
def bits (l : List Sym) : List Bool := l.flatMap encF

@[simp] theorem bits_nil : bits [] = [] := rfl
theorem bits_cons (x : Sym) (l : List Sym) : bits (x :: l) = encF x ++ bits l := by
  simp [bits]
theorem bits_append (l₁ l₂ : List Sym) : bits (l₁ ++ l₂) = bits l₁ ++ bits l₂ := by
  simp [bits, List.flatMap_append]

theorem encF_flag_len (m : Mark) (e t : Bool) : (encF (Sym.flag m e t)).length = 6 := rfl

theorem len_bits_single (x : Sym) (hx : ∀ b a, x ≠ Sym.cnt b a) : (bits [x]).length = 6 := by
  cases x <;> simp_all [bits, encF, enc]

theorem len_flagSyms (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark), (bits (flagSyms L em t i ms)).length = 6 * ms.length
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      rw [flagSyms, bits_cons, List.length_append, len_flagSyms L em t (i + 1) ms,
        encF_flag_len]
      simp; ring

theorem flagSyms_get (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark) (j : ℕ), (flagSyms L em t i ms)[j]? =
      ms[j]?.map fun m => Sym.flag m (L && decide (em = some (i + j))) (L && decide (t = some (i + j)))
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms, 0 => by simp [flagSyms]
  | i, m :: ms, j + 1 => by
      rw [flagSyms, List.getElem?_cons_succ, flagSyms_get L em t (i + 1) ms j,
        List.getElem?_cons_succ]
      simp only [show i + 1 + j = i + (j + 1) by omega]

/-- Bit `6j + q` of a row of six-bit symbols is bit `q` of symbol `j`. -/
theorem bits_get6 : ∀ (l : List Sym), (∀ x ∈ l, (encF x).length = 6) →
    ∀ (j q : ℕ), q < 6 → (bits l)[6 * j + q]? = l[j]?.bind fun x => (encF x)[q]?
  | [], _, j, q, _ => by simp
  | x :: l, h, 0, q, hq => by
      rw [bits_cons, List.getElem?_append_left (by rw [h x (by simp)]; omega)]
      simp
  | x :: l, h, j + 1, q, hq => by
      rw [bits_cons, List.getElem?_append_right (by rw [h x (by simp)]; omega), h x (by simp)]
      rw [show 6 * (j + 1) + q - 6 = 6 * j + q by omega,
        bits_get6 l (fun y hy => h y (by simp [hy])) j q hq]
      simp

theorem flagSyms_six (L : Bool) (em t : Option ℕ) (i : ℕ) (ms : List Mark) :
    ∀ x ∈ flagSyms L em t i ms, (encF x).length = 6 := by
  induction ms generalizing i with
  | nil => simp [flagSyms]
  | cons m ms ih =>
      intro x hx
      rw [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih (i + 1) x hx

theorem len_cbSyms (ss : Option ℕ) (w : ℕ) :
    ∀ (i : ℕ) (cs : List (List (Bool × Bool))), (∀ x ∈ cs, x.length = w) →
      (bits (cbSyms ss i cs)).length = cs.length * (6 + 12 * w)
  | _, [], _ => by simp [cbSyms]
  | i, c :: cs, h => by
      rw [cbSyms, bits_cons, bits_append, List.length_append, List.length_append,
        len_cbSyms ss w (i + 1) cs (fun x hx => h x (by simp [hx]))]
      have hc : (bits (c.map fun x => Sym.cnt x.1 x.2)).length = 12 * c.length := by
        clear h
        induction c with
        | nil => simp
        | cons y ys ih => rw [List.map_cons, bits_cons, List.length_append, ih]; simp [encF]; ring
      rw [hc, h c (by simp)]
      simp [encF]; ring

theorem len_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : (bits (segSyms c live em t r s)).length = 6 + 6 * (c.tab r s).length := by
  rw [segSyms, bits_cons, List.length_append, len_flagSyms]; rfl

theorem len_recSyms (c : Content) (hwf : c.WF) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) :
    (bits (recSyms c mk r)).length = 30 + 24 * c.n := by
  rw [recSyms, bits_cons, segsOf]
  simp only [bits_append, List.length_append, len_segSyms, hwf r _ hr.1 hr.2]
  simp [encF, enc]; ring

theorem recsFrom_split (c : Content) (mk : Marks) :
    ∀ (k a l : ℕ), recsFrom c mk a (k + l) = recsFrom c mk a k ++ recsFrom c mk (a + k) l
  | 0, a, l => by simp [recsFrom]
  | k + 1, a, l => by
      rw [show k + 1 + l = (k + l) + 1 by omega, recsFrom, recsFrom_split c mk k (a + 1) l,
        recsFrom]
      simp [show a + 1 + k = a + (k + 1) by omega]

theorem len_recsFrom (c : Content) (hwf : c.WF) (mk : Marks) :
    ∀ (k a : ℕ), 1 ≤ a → a + k ≤ c.n + 1 →
      (bits (recsFrom c mk a k)).length = k * (30 + 24 * c.n)
  | 0, a, _, _ => by simp [recsFrom]
  | k + 1, a, ha, hk => by
      rw [recsFrom, bits_append, List.length_append, len_recSyms c hwf mk a ⟨ha, by omega⟩,
        len_recsFrom c hwf mk k (a + 1) (by omega) (by omega)]
      ring

/-- The segments of a record before segment `s`, and the ones after. -/
theorem segsOf_split (c : Content) (hwf : c.WF) (live : Option (ℕ × Fin 4)) (em t : Option ℕ)
    (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ X Y, segsOf c live em t r = X ++ segSyms c live em t r s ++ Y ∧
      (bits X).length = s.val * (6 + 6 * c.n) := by
  have hl : ∀ s', (bits (segSyms c live em t r s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf r s' hr.1 hr.2]
  fin_cases s
  · exact ⟨[], segSyms c live em t r 1 ++ segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp⟩
  · exact ⟨segSyms c live em t r 0, segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [hl]⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1, segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1 ++ segSyms c live em t r 2, [],
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩

/-- The word around the flags of segment `s` of record `r`. -/
theorem render_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ A R, render c mk = A ++ flagSyms (decide (mk.live = some (r, s))) mk.em mk.t 0 (c.tab r s) ++ R ∧
      (bits A).length = 126 + 180 * w + (r - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) := by
  obtain ⟨X, Y, hXY, hX⟩ := segsOf_split c hwf mk.live mk.em mk.t r hr s
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (r - 1) ++ (recSyms c mk r ++ recsFrom c mk (r + 1) (c.n - r)) := by
    have h1 := recsFrom_split c mk (r - 1) 1 (c.n - r + 1)
    rw [show r - 1 + (c.n - r + 1) = c.n by omega, show 1 + (r - 1) = r by omega] at h1
    rw [h1, recsFrom]
  refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
      recsFrom c mk 1 (r - 1) ++ [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))] ++
      X ++ [Sym.SEG (decide (mk.live = some (r, s)))],
    Y ++ recsFrom c mk (r + 1) (c.n - r) ++ postSyms c, ?_, ?_⟩
  · rw [render, hsplit, recSyms, hXY, segSyms]
    simp [List.append_assoc]
  · simp only [bits_append, List.length_append, hX,
      len_recsFrom c hwf mk (r - 1) 1 le_rfl (by omega), preSyms,
      len_cbSyms mk.sstar w 0 c.cb hw, hcb]
    simp [bits, encF, enc]
    ring

/-- **The site formula on the word.**  Bit `siteBit n w k` of the station row is the T mark
of flag site `k = 4n(r-1) + ns + j`. -/
theorem written_site (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4)
    (j : ℕ) (hj : j < c.n) :
    (true :: bits (render c mk))[R5SelectSites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s.val + j)]? =
      some (decide (mk.live = some (r, s)) && decide (mk.t = some j)) := by
  obtain ⟨A, R, hAR, hA⟩ := render_split c hwf w hcb hw mk r hr s
  have hn : 0 < c.n := by omega
  have hs := s.isLt
  have hk1 : (4 * c.n * (r - 1) + c.n * s.val + j) / c.n = 4 * (r - 1) + s.val := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = j + c.n * (4 * (r - 1) + s.val) by ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have hk2 : (4 * c.n * (r - 1) + c.n * s.val + j) / (4 * c.n) = r - 1 := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = (c.n * s.val + j) + 4 * c.n * (r - 1) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
  have hpos : R5SelectSites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s.val + j) =
      (bits A).length + (6 * j + 4) + 1 := by
    unfold R5SelectSites.siteBit
    rw [hk1, hk2, hA]
    ring
  rw [hpos, List.getElem?_cons_succ, hAR, bits_append, bits_append,
    List.getElem?_append_left (by
      rw [List.length_append, len_flagSyms, hwf r s hr.1 hr.2]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    bits_get6 _ (flagSyms_six _ _ _ _ _) j 4 (by norm_num), flagSyms_get]
  have hjl : j < (c.tab r s).length := by rw [hwf r s hr.1 hr.2]; exact hj
  rw [List.getElem?_eq_getElem hjl]
  simp [encF, enc]

end Tile.Section4.Round3.R5SelectSiteIndex

#print axioms Tile.Section4.Round3.R5SelectSiteIndex.written_site
