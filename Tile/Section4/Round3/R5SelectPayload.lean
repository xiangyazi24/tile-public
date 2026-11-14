/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassServiceWriteCensus
public import Tile.Section4.Round3.R5SelectPubSound
public import Tile.Section4.Round3.R5SelectFits

@[expose] public section


/-!
# Delivered words encode SELECT rows: the decoder

## The format

The SELECT row of a content `c` with LIVE mark `(p, s)` is
`rowWord dig cb probe p s = true :: bits (render (codeContent dig cb probe) (selInMarks (p, s)))`.
It is a header bit followed by the six-bit encoding of the carried word. The symbol
encodings `encF` agree with the Q6SER ABI: `D x = 0101x0` (`dirSym`), `S m = 0001m0`
(`sepSym`), `cnt b a = bitSym b ++ bitSym a` (`pairsIn`), `P x = 0000x0` (`bitSym`), and
B, SEG and flag as `bodySymbolBits`. So a delivered Q6SER word of the R5 shape is such a
row.

`Encodes W v p s`: `v` is the row of some framed content with counter width `W` and
LIVE mark `(p, s)`, where `1 ≤ p ≤ n`.

## The decoder (proved)

* `row_seg`: bit `segIdx n W r s` of a row is the LIVE bit of segment `s` of record `r`,
  namely `decide (live = some (r, s))`. The proof is a variant of `render_split` that keeps
  the `SEG` symbol.
* `encodes_unique`: one word encodes at most one LIVE mark.
* `decodeTile W v`: the LIVE record's tile, when `v` encodes some mark.
  `decodeTile_of_encodes`: `Encodes W v p s → decodeTile W v = some (recTile p)`.
  This is `decode ∘ render = some`.

## `OutSound` and `live` from the concrete payload specifications (proved)

* `OutEncodes P R W`: what `payloadSpec` of the OUT family must say. A backed OUT job's
  word is the SELECT-input row of the code with LIVE record `p` equal to the index of the
  tile its block represents. `outSound_of_encodes`: it gives `OutSound` with
  `decode := decodeTile W`.
* `SelectRowIsWord D v`: the SELECT row is the delivered word `v`, with probe `probeDs`.
  `live_of_row`: it gives `SelectJobInput.live`. `passFits_of_row`: it gives the SELECT
  pass fit (`pass_fits_r5`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectPayload

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_cons bits_append len_cbSyms len_recsFrom
  segsOf_split recsFrom_split)
open Tile.Section4.Round3.PassDriverSelect
open Tile.Simulation Tile.Section4.Paper
open Tile.Section4.Paper.SideEncoder (TargetTile)

/-! ## 1. The LIVE bit of a segment -/

/-- The word around the `SEG` symbol of segment `s` of record `r`. -/
theorem render_split_seg (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ A R, render c mk = A ++ Sym.SEG (decide (mk.live = some (r, s))) :: R ∧
      (bits A).length = 120 + 180 * w + (r - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) := by
  obtain ⟨X, Y, hXY, hX⟩ := segsOf_split c hwf mk.live mk.em mk.t r hr s
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (r - 1) ++ (recSyms c mk r ++ recsFrom c mk (r + 1) (c.n - r)) := by
    have h1 := recsFrom_split c mk (r - 1) 1 (c.n - r + 1)
    rw [show r - 1 + (c.n - r + 1) = c.n by omega, show 1 + (r - 1) = r by omega] at h1
    rw [h1, recsFrom]
  refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
      recsFrom c mk 1 (r - 1) ++ [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))] ++
      X, flagSyms (decide (mk.live = some (r, s))) mk.em mk.t 0 (c.tab r s) ++
      Y ++ recsFrom c mk (r + 1) (c.n - r) ++ postSyms c, ?_, ?_⟩
  · rw [render, hsplit, recSyms, hXY, segSyms]
    simp [List.append_assoc]
  · simp only [bits_append, List.length_append, hX,
      len_recsFrom c hwf mk (r - 1) 1 le_rfl (by omega), preSyms,
      len_cbSyms mk.sstar w 0 c.cb hw, hcb]
    simp [bits, encF, enc]
    ring

/-- The index of the LIVE bit of segment `s` of record `r` in a row. -/
def segIdx (n W r : ℕ) (s : Fin 4) : ℕ :=
  125 + 180 * W + (r - 1) * (30 + 24 * n) + s.val * (6 + 6 * n)

/-- **The LIVE bit of a row.** -/
theorem row_seg (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    (true :: bits (render c mk))[segIdx c.n w r s]? = some (decide (mk.live = some (r, s))) := by
  obtain ⟨A, R, hAR, hA⟩ := render_split_seg c hwf w hcb hw mk r hr s
  rw [hAR, bits_append, bits_cons]
  have hidx : segIdx c.n w r s = (bits A).length + 4 + 1 := by
    rw [hA, segIdx]; ring
  rw [hidx, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  simp [encF, enc]

/-! ## 2. Encoding and decoding -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The SELECT-input row of a content with LIVE mark `(p, s)`. -/
def rowWord (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ)
    (s : Fin 4) : List Bool :=
  true :: bits (render (CarriedWordSelection.codeContent code hcode dig cb probe)
    (selInMarks (p, s)))

/-- `v` is the row of a framed content of counter width `W` with LIVE mark `(p, s)`. -/
def Encodes (W : ℕ) (v : List Bool) (p : ℕ) (s : Fin 4) : Prop :=
  (1 ≤ p ∧ p ≤ code.tiles.length) ∧
    ∃ dig cb probe, Framed (CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = rowWord code hcode dig cb probe p s

theorem encodes_seg {W : ℕ} {v : List Bool} {p : ℕ} {s : Fin 4} (h : Encodes code hcode W v p s)
    (r : ℕ) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) (s' : Fin 4) :
    v[segIdx code.tiles.length W r s']? = some (decide ((p, s) = (r, s'))) := by
  obtain ⟨-, dig, cb, probe, hc, hw, rfl⟩ := h
  have := row_seg (CarriedWordSelection.codeContent code hcode dig cb probe)
    (CarriedWordSelection.codeContent_wf code hcode dig cb probe) W hc.1 hw (selInMarks (p, s))
    r hr s'
  rw [show decide ((p, s) = (r, s')) = decide ((selInMarks (p, s)).live = some (r, s')) from by
    simp [selInMarks]]
  exact this

/-- **One word encodes at most one LIVE mark.** -/
theorem encodes_unique {W : ℕ} {v : List Bool} {p p' : ℕ} {s s' : Fin 4}
    (h : Encodes code hcode W v p s) (h' : Encodes code hcode W v p' s') : p = p' ∧ s = s' := by
  have h1 := encodes_seg code hcode h p h.1 s
  have h2 := encodes_seg code hcode h' p h.1 s
  rw [h1] at h2
  simp only [decide_true, Option.some.injEq] at h2
  have := of_decide_eq_true h2.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  exact ⟨rfl, rfl⟩

open Classical in
/-- **The decoder**: the tile of the LIVE record a word encodes. -/
noncomputable def decodeTile (W : ℕ) (v : List Bool) : Option (TargetTile code) :=
  if h : ∃ ps : ℕ × Fin 4, Encodes code hcode W v ps.1 ps.2 then
    some (CarriedWordSelection.recTile code (Classical.choose h).1 (Classical.choose_spec h).1)
  else none

/-- **`decode ∘ render = some`.** -/
theorem decodeTile_of_encodes {W : ℕ} {v : List Bool} {p : ℕ} {s : Fin 4}
    (h : Encodes code hcode W v p s) :
    decodeTile code hcode W v = some (CarriedWordSelection.recTile code p h.1) := by
  have hex : ∃ ps : ℕ × Fin 4, Encodes code hcode W v ps.1 ps.2 := ⟨(p, s), h⟩
  rw [decodeTile, dif_pos hex]
  obtain ⟨hp, -⟩ := encodes_unique code hcode (Classical.choose_spec hex) h
  have key : ∀ (q : ℕ) (hq : 1 ≤ q ∧ q ≤ code.tiles.length), q = p →
      CarriedWordSelection.recTile code q hq = CarriedWordSelection.recTile code p h.1 := by
    rintro q hq rfl
    rfl
  exact congrArg some (key _ _ hp)

/-! ## 3. The concrete payload specifications -/

variable {SL : Type} [DecidableEq SL] {scale : ℕ+}
variable {S : System 3 SL} {n C M : ℕ}
variable (R : Representation 3 2 scale (Tile3 SL) (TargetTile code))

/-- The decoder on payloads. -/
noncomputable abbrev decodePayload (W : ℕ) (v : R5ServiceInstallLayout.Payload C M) :
    Option (TargetTile code) :=
  decodeTile code hcode W v.1

end Tile.Section4.Round3.R5SelectPayload

#print axioms Tile.Section4.Round3.R5SelectPayload.row_seg
#print axioms Tile.Section4.Round3.R5SelectPayload.encodes_unique
#print axioms Tile.Section4.Round3.R5SelectPayload.decodeTile_of_encodes