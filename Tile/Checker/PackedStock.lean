/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.PackedTable
public import Tile.Checker.FiniteSingletonTraceCertificate
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# A receiver index for large stocks, checked in linear time

`PortIndex` (`FiniteSingletonTraceCertificate`) asks for the exact port graph of a
stock: for every face direction and port, the set of stock tiles showing that port
on that face.  For stocks of a few hundred thousand types the list-based index of
the counter R1 is too slow for the kernel.  This module gives an index whose check
is a handful of linear passes over packed tables (`PackedTable`).

## The data (`Stock`)

* `N` rows; row `i` has face code `code i k` in direction index `k` (`dirIdx`:
  `xm xp ym yp zm zp` = `0 … 5`); code `0` is a blank face and code `c > 0` is the
  label `c - 1` of `Fin L`.
* The `M` nonblank faces (*incidences*), sorted by `(code, direction, row)`:
  incidence `j` is face `incDir j` of row `incRow j`.
* `start c`: the first incidence of code `c`, for `c ≤ L + 1`.

## The checks (`Checks`)

codes are `≤ L`; the incidences are strictly sorted (hence distinct), lie in the
stock, are nonblank, and sit in the range `[start c, start (c + 1))` of their own
code; `start` is monotone and ends at `M`; and the number of nonblank faces of the
stock, counted row by row, is `M`.  Counting plus distinctness shows that every
nonblank face of the stock *is* an incidence, so the incidences of code `c` in
direction `k` are exactly the stock tiles with label `c - 1` on face `k`
(`mem_fibreSet_iff`).  This gives the exact `PortIndex` (`portIndex_checkB`).
-/

set_option autoImplicit false

namespace Tile.Checker.PackedStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.PackedTable

/-! ## Direction indices -/

/-- The index of a face direction: `2 * axis + (1 if positive)`. -/
def dirIdx (d : Direction 3) : ℕ :=
  2 * d.axis.val + (match d.sign with | .negative => 0 | .positive => 1)

/-- The direction with a given index (`k < 6`). -/
def dirOfIdx (k : ℕ) : Direction 3 :=
  ⟨⟨(k / 2) % 3, Nat.mod_lt _ (by norm_num)⟩, if k % 2 = 0 then .negative else .positive⟩

/-- The index of the opposite direction. -/
def opIdx (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

theorem dirIdx_lt : ∀ d : Direction 3, dirIdx d < 6 := by decide

theorem dirOfIdx_dirIdx : ∀ d : Direction 3, dirOfIdx (dirIdx d) = d := by decide

theorem dirIdx_dirOfIdx (k : ℕ) (hk : k < 6) : dirIdx (dirOfIdx k) = k := by
  interval_cases k <;> rfl

theorem dirIdx_injective : Function.Injective dirIdx := by
  intro a b h
  rw [← dirOfIdx_dirIdx a, ← dirOfIdx_dirIdx b, h]

theorem dirIdx_opposite : ∀ d : Direction 3, dirIdx d.opposite = opIdx (dirIdx d) := by decide

theorem opIdx_lt (k : ℕ) (hk : k < 6) : opIdx k < 6 := by
  unfold opIdx; split_ifs <;> omega

/-! ## Ports -/

section Ports

variable (L : ℕ)

/-- The port of a face code: `0` is blank, `c ∈ [1, L]` is the label `c - 1`. -/
def decodePort (c : ℕ) : GluePort (Fin L) :=
  if h : 0 < c ∧ c ≤ L then some ⟨c - 1, by omega⟩ else none

/-- The face code of a port. -/
def faceCode : GluePort (Fin L) → ℕ
  | none => 0
  | some l => l.val + 1

theorem decodePort_faceCode (p : GluePort (Fin L)) : decodePort L (faceCode L p) = p := by
  cases p with
  | none => simp [decodePort, faceCode]
  | some l =>
      have h : 0 < l.val + 1 ∧ l.val + 1 ≤ L := ⟨by omega, l.isLt⟩
      change decodePort L (l.val + 1) = some l
      unfold decodePort
      rw [dif_pos h]
      simp only [Option.some.injEq]
      apply Fin.ext
      simp

theorem faceCode_decodePort (c : ℕ) (hc : c ≤ L) : faceCode L (decodePort L c) = c := by
  unfold decodePort
  split_ifs with h
  · simp [faceCode]; omega
  · simp [faceCode]; omega

theorem decodePort_eq_some (c : ℕ) (l : Fin L) (hc : c ≤ L) :
    decodePort L c = some l ↔ c = l.val + 1 := by
  constructor
  · intro h
    have := congrArg (faceCode L) h
    rw [faceCode_decodePort L c hc] at this
    simpa [faceCode] using this
  · rintro rfl
    exact decodePort_faceCode L (some l)

theorem decodePort_zero : decodePort L 0 = none := by simp [decodePort]

end Ports

/-! ## The stock data -/

/-- The packed description of a stock and of its sorted incidences. -/
structure Stock (L : ℕ) where
  N : ℕ
  M : ℕ
  code : ℕ → ℕ → ℕ
  incRow : ℕ → ℕ
  incDir : ℕ → ℕ
  start : ℕ → ℕ

namespace Stock

variable {L : ℕ} (S : Stock L)

/-- The tile of row `i`. -/
def tile (i : ℕ) : TileType 3 (GluePort (Fin L)) :=
  fun d => decodePort L (S.code i (dirIdx d))

/-- The stock: the tiles of rows `0 … N - 1`. -/
def tileSet : Finset (TileType 3 (GluePort (Fin L))) :=
  (Finset.range S.N).image S.tile

/-- The code of incidence `j`. -/
def incCode (j : ℕ) : ℕ := S.code (S.incRow j) (S.incDir j)

/-- The sort key of incidence `j`: code, then direction, then row. -/
def incKey (j : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (S.incCode j) 8) (S.incDir j)) S.N)
    (S.incRow j)

/-- `1` for a nonblank code, `0` for blank. -/
def nb (c : ℕ) : ℕ := cond (Nat.beq c 0) 0 1

/-- The number of nonblank faces of row `i`. -/
def faceCount (i : ℕ) : ℕ :=
  Nat.add (nb (S.code i 0)) (Nat.add (nb (S.code i 1)) (Nat.add (nb (S.code i 2))
    (Nat.add (nb (S.code i 3)) (Nat.add (nb (S.code i 4)) (nb (S.code i 5))))))

/-! ### Per-index Boolean checks (each is decided by the kernel in chunks) -/

/-- Row check: all six codes are at most `L`. -/
def rowOK (i : ℕ) : Bool :=
  Nat.ble (S.code i 0) L && Nat.ble (S.code i 1) L && Nat.ble (S.code i 2) L &&
    Nat.ble (S.code i 3) L && Nat.ble (S.code i 4) L && Nat.ble (S.code i 5) L

/-- Incidence check: in the stock, nonblank, inside its own code range, and (for
`j + 1 < M`) strictly before the next incidence. -/
def incOK (j : ℕ) : Bool :=
  Nat.blt (S.incRow j) S.N && Nat.blt (S.incDir j) 6 && !(Nat.beq (S.incCode j) 0) &&
    Nat.ble (S.start (S.incCode j)) j && Nat.blt j (S.start (Nat.add (S.incCode j) 1)) &&
    (Nat.ble S.M (Nat.add j 1) || Nat.blt (S.incKey j) (S.incKey (Nat.add j 1)))

/-- Range check at code `c`: `start` does not decrease. -/
def startOK (c : ℕ) : Bool := Nat.ble (S.start c) (S.start (Nat.add c 1))

/-- **The checks of a packed stock.** -/
structure Checks : Prop where
  rows : ∀ i, i < S.N → S.rowOK i = true
  incs : ∀ j, j < S.M → S.incOK j = true
  starts : ∀ c, c < L + 1 → S.startOK c = true
  top : S.start (L + 1) = S.M
  count : sumFrom S.faceCount 0 S.N = S.M

/-! ### Fibres -/

/-- The rows showing code `c` on face `k`, read off the incidences of code `c`. -/
def fibreRows (k c : ℕ) : List ℕ :=
  ((List.range' (S.start c) (Nat.sub (S.start (Nat.add c 1)) (S.start c))).filter
    (fun j => Nat.beq (S.incDir j) k)).map S.incRow

/-- The tiles showing code `c` on face `k`. -/
def fibreSet (k c : ℕ) : Finset (TileType 3 (GluePort (Fin L))) :=
  ((S.fibreRows k c).map S.tile).toFinset

variable {S}

theorem Checks.code_le (h : S.Checks) (i k : ℕ) (hi : i < S.N) (hk : k < 6) : S.code i k ≤ L := by
  have := h.rows i hi
  simp only [rowOK, Bool.and_eq_true, ble_iff] at this
  interval_cases k <;> omega

theorem Checks.inc (h : S.Checks) (j : ℕ) (hj : j < S.M) :
    S.incRow j < S.N ∧ S.incDir j < 6 ∧ S.incCode j ≠ 0 ∧
      S.start (S.incCode j) ≤ j ∧ j < S.start (S.incCode j + 1) ∧
      (j + 1 < S.M → S.incKey j < S.incKey (j + 1)) := by
  have := h.incs j hj
  simp only [incOK, Bool.and_eq_true, Bool.or_eq_true, blt_iff, ble_iff, not_beq_iff,
    raw_add] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  refine ⟨h1, h2, h3, h4, h5, fun hlt => ?_⟩
  rcases h6 with h6 | h6
  · omega
  · exact h6

theorem Checks.start_mono (h : S.Checks) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L + 1) :
    S.start a ≤ S.start b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 := ih (by omega) (by omega)
        have h2 := h.starts b (by omega)
        simp only [startOK, ble_iff, raw_add] at h2
        omega

theorem Checks.key_strictMono (h : S.Checks) (j j' : ℕ) (hjj : j < j') (hj' : j' < S.M) :
    S.incKey j < S.incKey j' := by
  induction j' with
  | zero => omega
  | succ j' ih =>
      have hstep := (h.inc j' (by omega)).2.2.2.2.2 hj'
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjj) with rfl | hlt
      · exact hstep
      · exact lt_trans (ih hlt (by omega)) hstep

/-- Two incidences with the same row and direction are the same incidence. -/
theorem Checks.inc_injective (h : S.Checks) (j j' : ℕ) (hj : j < S.M) (hj' : j' < S.M)
    (hrow : S.incRow j = S.incRow j') (hdir : S.incDir j = S.incDir j') : j = j' := by
  have hkey : S.incKey j = S.incKey j' := by
    simp [incKey, incCode, hrow, hdir]
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd hkey (ne_of_lt (h.key_strictMono j j' hlt hj'))
  · exact heq
  · exact absurd hkey.symm (ne_of_lt (h.key_strictMono j' j hgt hj))

/-- The code ranges are disjoint: an incidence index lies in the range of one code. -/
theorem Checks.code_of_range (h : S.Checks) (j c c' : ℕ) (hc : c ≤ L) (hc' : c' ≤ L)
    (h1 : S.start c ≤ j) (h2 : j < S.start (c + 1))
    (h1' : S.start c' ≤ j) (h2' : j < S.start (c' + 1)) : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · have := h.start_mono (c + 1) c' hlt (by omega); omega
  · exact heq
  · have := h.start_mono (c' + 1) c hgt (by omega); omega

theorem nb_eq (c : ℕ) : nb c = if c ≠ 0 then 1 else 0 := by
  unfold nb
  cases h : Nat.beq c 0
  · have := (beq_false_iff c 0).1 h
    simp [this]
  · have := (beq_iff c 0).1 h
    simp [this]

theorem faceCount_eq (i : ℕ) :
    S.faceCount i = ((Finset.range 6).filter (fun k => S.code i k ≠ 0)).card := by
  simp only [faceCount, raw_add, nb_eq, Finset.card_filter, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- The set of nonblank faces of the stock has `M` elements. -/
theorem Checks.card_faces (h : S.Checks) :
    (((Finset.range S.N) ×ˢ (Finset.range 6)).filter
      (fun p : ℕ × ℕ => S.code p.1 p.2 ≠ 0)).card = S.M := by
  rw [← h.count, sumFrom_eq, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add, faceCount_eq, Finset.card_filter]

/-- Every nonblank face of the stock is an incidence. -/
theorem Checks.exists_inc (h : S.Checks) (i k : ℕ) (hi : i < S.N) (hk : k < 6)
    (hc : S.code i k ≠ 0) : ∃ j, j < S.M ∧ S.incRow j = i ∧ S.incDir j = k := by
  set B := ((Finset.range S.N) ×ˢ (Finset.range 6)).filter
    (fun p : ℕ × ℕ => S.code p.1 p.2 ≠ 0)
  set A := (Finset.range S.M).image (fun j => (S.incRow j, S.incDir j))
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hjM := Finset.mem_range.mp hj
    obtain ⟨h1, h2, h3, -⟩ := h.inc j hjM
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1, h2⟩, h3⟩
  have hA : A.card = S.M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' hjj
    simp only [Prod.mk.injEq] at hjj
    exact h.inc_injective j j' (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') hjj.1 hjj.2
  have hAB' : A = B := Finset.eq_of_subset_of_card_le hAB (by rw [hA, h.card_faces])
  have hmem : (i, k) ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hi, hk⟩, hc⟩
  rw [← hAB'] at hmem
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
  simp only [Prod.mk.injEq] at hjeq
  exact ⟨j, Finset.mem_range.mp hj, hjeq.1, hjeq.2⟩

/-- **The fibre of a nonblank code is exact.** -/
theorem Checks.mem_fibreRows_iff (h : S.Checks) (k c : ℕ) (hk : k < 6) (hc0 : c ≠ 0)
    (hcL : c ≤ L) (i : ℕ) :
    i ∈ S.fibreRows k c ↔ i < S.N ∧ S.code i k = c := by
  simp only [fibreRows, List.mem_map, List.mem_filter, List.mem_range'_1, beq_iff,
    raw_add, raw_sub]
  constructor
  · rintro ⟨j, ⟨⟨hj1, hj2⟩, hdir⟩, rfl⟩
    have hjM : j < S.M := by
      have := h.start_mono (c + 1) (L + 1) (by omega) le_rfl
      rw [h.top] at this
      omega
    obtain ⟨hrow, _, hcode0, hs1, hs2, -⟩ := h.inc j hjM
    have hcode : S.incCode j ≤ L := by
      unfold incCode; exact h.code_le _ _ hrow (by omega)
    have heq := h.code_of_range j c (S.incCode j) hcL hcode hj1 (by omega) hs1 hs2
    refine ⟨hrow, ?_⟩
    rw [heq]
    simp [incCode, hdir]
  · rintro ⟨hi, hcode⟩
    obtain ⟨j, hjM, hrow, hdir⟩ := h.exists_inc i k hi hk (by omega)
    obtain ⟨-, -, -, hs1, hs2, -⟩ := h.inc j hjM
    have hjc : S.incCode j = c := by simp [incCode, hrow, hdir, hcode]
    rw [hjc] at hs1 hs2
    exact ⟨j, ⟨⟨hs1, by omega⟩, hdir⟩, hrow⟩

/-- Membership in the stock. -/
theorem mem_tileSet (t : TileType 3 (GluePort (Fin L))) :
    t ∈ S.tileSet ↔ ∃ i, i < S.N ∧ S.tile i = t := by
  simp [tileSet]

theorem tile_apply (i : ℕ) (d : Direction 3) : S.tile i d = decodePort L (S.code i (dirIdx d)) :=
  rfl

theorem Checks.mem_fibreSet_iff (h : S.Checks) (d : Direction 3) (l : Fin L)
    (t : TileType 3 (GluePort (Fin L))) :
    t ∈ S.fibreSet (dirIdx d) (l.val + 1) ↔ t ∈ S.tileSet ∧ t d = some l := by
  simp only [fibreSet, List.mem_toFinset, List.mem_map, mem_tileSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hiN, hcode⟩ :=
      (h.mem_fibreRows_iff (dirIdx d) (l.val + 1) (dirIdx_lt d) (by omega) l.isLt i).1 hi
    refine ⟨⟨i, hiN, rfl⟩, ?_⟩
    rw [tile_apply, hcode]
    exact decodePort_faceCode L (some l)
  · rintro ⟨⟨i, hiN, rfl⟩, hport⟩
    refine ⟨i, ?_, rfl⟩
    rw [tile_apply, decodePort_eq_some L _ l (h.code_le _ _ hiN (dirIdx_lt d))] at hport
    exact (h.mem_fibreRows_iff (dirIdx d) (l.val + 1) (dirIdx_lt d) (by omega) l.isLt i).2
      ⟨hiN, hport⟩

/-! ### The port index -/

variable (S)

/-- **The port index of a packed stock.**  Blank ports are answered by filtering
(never evaluated); labelled ports by the incidence fibre. -/
def portIndex : PortIndex 3 (Fin L) where
  keys := Finset.univ
  fiber := fun key =>
    match key.2 with
    | none => S.tileSet.filter (fun t => t key.1 = none)
    | some l => S.fibreSet (dirIdx key.1) (l.val + 1)

theorem portIndex_lookup (key : PortKey 3 (Fin L)) :
    (S.portIndex).lookup key = (S.portIndex).fiber key := by
  simp [PortIndex.lookup, portIndex]

variable {S}

/-- **The packed index is the exact port graph of the stock.** -/
theorem Checks.portIndex_checkB (h : S.Checks) : (S.portIndex).checkB S.tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true_iff.mpr
  ext entry
  rcases entry with ⟨⟨d, port⟩, t⟩
  simp only [PortIndex.proposedEntries, Finset.mem_biUnion, Finset.mem_image,
    PortIndex.mem_expectedPortEntries_iff]
  constructor
  · rintro ⟨⟨d', port'⟩, -, t', ht', heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    cases port' with
    | none =>
        simp only [portIndex, Finset.mem_filter] at ht'
        exact ht'
    | some l =>
        exact (h.mem_fibreSet_iff d' l t').1 ht'
  · rintro ⟨ht, hport⟩
    refine ⟨(d, port), Finset.mem_univ _, t, ?_, rfl⟩
    cases port with
    | none =>
        simp only [portIndex, Finset.mem_filter]
        exact ⟨ht, hport⟩
    | some l =>
        exact (h.mem_fibreSet_iff d l t).2 ⟨ht, hport⟩

/-- The receivers of a face, through the packed index: a blank face has none, and a
labelled face has the fibre of its code in the opposite direction. -/
theorem Checks.indexedIncoming_eq (h : S.Checks) {Sys : System 3 (Fin L)}
    (hstr : ∀ l, 0 < Sys.glue.strength l) (i : ℕ) (hi : i < S.N) (k : ℕ) (hk : k < 6) :
    indexedIncoming Sys S.portIndex (S.tile i) (dirOfIdx k) =
      (((if S.code i k = 0 then [] else S.fibreRows (opIdx k) (S.code i k)).map
          S.tile).toFinset) := by
  have hcode : S.tile i (dirOfIdx k) = decodePort L (S.code i k) := by
    rw [tile_apply, dirIdx_dirOfIdx k hk]
  have hle := h.code_le i k hi hk
  unfold indexedIncoming
  rw [hcode]
  by_cases h0 : S.code i k = 0
  · simp [h0, decodePort_zero]
  · obtain ⟨l, hl⟩ : ∃ l : Fin L, decodePort L (S.code i k) = some l :=
      ⟨⟨S.code i k - 1, by omega⟩, (decodePort_eq_some L _ _ hle).2 (by simp; omega)⟩
    have hcl : S.code i k = l.val + 1 := (decodePort_eq_some L _ _ hle).1 hl
    simp only [hl, hstr, if_true, h0, if_false, portIndex_lookup]
    simp only [portIndex, fibreSet, dirIdx_opposite, dirIdx_dirOfIdx k hk, hcl]

end Stock

end Tile.Checker.PackedStock
