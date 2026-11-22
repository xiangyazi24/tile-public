/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Codec
public import Tile.Construction.Passes.Fup.G4Length
public import Tile.Construction.Passes.Fup.RowType
import all Tile.Construction.Passes.Fup.G4Codec
import all Tile.Construction.Passes.Fup.G4Length
import all Tile.Construction.Passes.Fup.RowType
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
# G4 step 2: the encoded stock rows, their face codes, buckets and the pass shift

`tileRowsG := (fupRows ++ [fanRowT .even, fanRowT .odd]).map encodeRow`: the typed FUP rows
(`Tile.Construction.Passes.Fup.TypedFamily.fupRows`, pass `j` of every template) and FAN's two
launch tiles (G4-b), encoded face by face with the arithmetic codec
(`Tile.Construction.Passes.Fup.G4Codec.enc`; code `0` blank, `enc x + 1` for label `x`, as
`Tile.Construction.Passes.Fup.PieceGenerated.decodePort` reads it).  Nothing here evaluates
`templates0`, `fupRows` or `tileRowsG`: a row is reached by index arithmetic (`fupRows_get`, a
`flatMap` over passes of constant length `876`), and a face code by the codec.

* **Codes of a pass row** (`codeG_shift`): row `876 j + r` carries on face `i` the code `c0 r i +
  876 j`, where `c0 r i` is the pass-`0` code of template `r` (`0` if blank); the one exception is a
  launch face in the last pass (`j = 8`), which carries FAN's launch code `7885 + p`
  (`codeG_last_launch`).  Pass-`0` codes are at most `1752`; above `876` exactly on a launch face (a
  launch hands over to pass `j + 1`'s LU input, `c0_cases`).
* **Buckets** (`bucketG e u`, the rows with code `u` on face `e`): a definition over `List.range
  7886`, never evaluated; `mem_bucketG` and `bucketG_sorted` are what the literal bucket
  certificates gave (`PassDriverFupBucketGen.mem_bucketGen`, `bucketGen_sorted`).
* **The pass shift of a bucket** (`bucketG_shift`, the content of
  `PassDriverFupRowShift.rowShift_struct`): `bucketG e (c + 876 j) = (bucketG e c).map (· + 876 j)`
  for a pass-`0` code `c = c0 r i`, unless a pass-`0` launch face `e` carries `c + 876` (pass `j -
  1`'s launch hands `c` over).  The proof is arithmetic on the decomposition of a row index
  (`codeG_decomp`), with the generic `bucket_shift` of `PassDriverFupRowShift` (restated here; that
  module reads the literal stock).

Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)
open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)
open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)
open Tile.Construction.Passes.Fup.G4LabCensus (OccF)
open Tile.Construction.Passes.Fup.G4Length (templates0_length)
open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

/-! ## Lists -/

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- A `flatMap` of lists of length `n` has length `n` times the number of blocks. -/
theorem length_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ L : List α, (L.flatMap f).length = n * L.length
  | [] => by simp
  | a :: L => by
      rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const n f hf L,
          List.length_cons,
        Nat.left_distrib, Nat.mul_one]
      omega

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-! ## The encoded stock -/

/-- The port code of a face: `0` blank, `enc x + 1` for label `x`. -/
def portCode : Option FupLab → ℕ
  | none => 0
  | some x => enc x + 1

/-- The typed stock rows: the FUP rows (`876 j + r` is template `r` in pass `j`), then FAN's two
launch tiles (rows `7884`, `7885`). -/
def stockRowsT : List (List (Option FupLab)) := fupRows ++ [fanRowT .even, fanRowT .odd]

theorem stockRowsT_def : stockRowsT = fupRows ++ [fanRowT .even, fanRowT .odd] := by
  rw [stockRowsT]

/-- Face `i` of a typed row (`xm, xp, ym, yp, zm, zp`). -/
def faceAt (row : List (Option FupLab)) (i : ℕ) : Option FupLab := row.getD i none

/-- A typed row as six face codes. -/
def encodeRow (row : List (Option FupLab)) : TileRow :=
  ⟨portCode (faceAt row 0), portCode (faceAt row 1), portCode (faceAt row 2),
    portCode (faceAt row 3), portCode (faceAt row 4), portCode (faceAt row 5)⟩

/-- **The encoded stock**: `tileRows := encode fupRows`, with FAN's two launch rows. -/
def tileRowsG : List TileRow := stockRowsT.map encodeRow

/-- The label of stock row `s` on face `i` (`none` past the end). -/
def labG (s i : ℕ) : Option FupLab := faceAt (stockRowsT.getD s []) i

/-- **The face code of stock row `s` on face `i`.** -/
def codeG (s i : ℕ) : ℕ := portCode (labG s i)

/-- The label of pass-`0` template `r` on face `i`. -/
def tlab (r i : ℕ) : Option FLab := (templates0.getD r []).getD i none

/-- The pass-`0` code of template `r` on face `i` (`0` blank; a launch gets pass `1`'s LU code). -/
def c0 (r i : ℕ) : ℕ := portCode ((tlab r i).map (passLab 0))

/-- Pass `j`'s block of the FUP rows: the templates relabelled by `passLab j`. -/
def passBlock (j : Fin 9) : List (List (Option FupLab)) := templates0.map fun r =>
    r.map (Option.map (passLab j))

/-- `fupRows` as a `flatMap` of the named blocks (by unfolding; nothing is evaluated). -/
theorem fupRows_eq : fupRows = (List.finRange 9).flatMap passBlock := by
  rw [fupRows]
  exact congrArg (fun f => (List.finRange 9).flatMap f) (funext fun j => by rw [passBlock])

theorem passBlock_length (j : Fin 9) : (passBlock j).length = 876 := by
  unfold passBlock
  rw [List.length_map, templates0_length]

theorem fupRows_length : fupRows.length = 7884 := by
  rw [fupRows_eq, length_flatMap_const 876 passBlock passBlock_length (List.finRange 9),
      List.length_finRange]

theorem stockRowsT_length : stockRowsT.length = 7886 := by
  rw [stockRowsT_def, List.length_append, fupRows_length] <;> rfl

theorem tileRowsG_length : tileRowsG.length = 7886 := by
  unfold tileRowsG
  rw [List.length_map, stockRowsT_length]

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

/-! ## The codec across passes -/

/-- Pass `j`'s LU input at parity `p` (what pass `j - 1`'s launch hands over). -/
def luLab (p : Parity) : FLab := .inl (.rdr p idS (.lo false 3))

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem dec0_lu (q : Parity) : dec0 (enc0 (luLab q)) = luLab q := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-! ## Face codes of the stock rows -/

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

/-! ## Buckets -/

/-- **The bucket of code `u` on face `e`**: the stock rows carrying `u` there, in increasing order
(a definition; never evaluated). -/
def bucketG (e u : ℕ) : List ℕ := (List.range 7886).filter fun s => decide (codeG s e = u)

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

/-! ## Increasing lists (as `PassDriverFupRowShift`, which reads the literal stock) -/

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

/-- A bucket of a relabelled code is the shifted bucket. -/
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

/-! ## The pass shift of a bucket -/

/-- **The bucket of a pass-`0` code `c` shifted `j` passes is the bucket of `c` shifted by `876
j`**, unless a pass-`0` launch face `e` carries `c + 876` (then pass `j - 1`'s launch also carries
`c + 876 j`). -/
theorem bucketG_shift (j r i e : ℕ) (hj : j < 9) (hr : r < 876) (hu : c0 r i ≠ 0)
    (hju : j < 8 ∨ c0 r i ≤ 876) (hexc : ∀ r', r' < 876 → c0 r' e ≠ c0 r i + 876) :
    bucketG e (c0 r i + 876 * j) = (bucketG e (c0 r i)).map (· + 876 * j) := by
  have hu1 : c0 r i ≤ 1752 := c0_le r i hr
  apply bucket_shift (N := 7886) (code := fun s => codeG s e) (B := bucketG e)
    (fun u s => mem_bucketG e u s) (fun u => bucketG_sorted e u)
  · intro s hs hsu
    have hs' : s < 7884 := by
      refine Classical.byContradiction fun hge => ?_
      have hk := codeG_fan (s - 7884) e (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at hk
      omega
    rcases codeG_decomp s e hs' with ⟨-, hc⟩ | ⟨h0, -, hc⟩ | ⟨-, -, hc, -⟩
    · omega
    · have hle := c0_le (s % 876) e (Nat.mod_lt _ (by decide))
      have hdm := Nat.div_add_mod s 876
      refine ⟨by omega, ?_⟩
      rw [show s + 876 * j = 876 * (s / 876 + j) + s % 876 by omega,
        codeG_shift (s / 876 + j) (by omega) (s % 876) e (Nat.mod_lt _ (by decide)) (by omega),
        if_neg h0]
      omega
    · omega
  · intro s hs hsw
    have hs' : s < 7884 := by
      refine Classical.byContradiction fun hge => ?_
      have hk := codeG_fan (s - 7884) e (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at hk
      omega
    rcases codeG_decomp s e hs' with ⟨-, hc⟩ | ⟨h0, -, hc⟩ | ⟨-, -, hc, -⟩
    · omega
    · have hle := c0_le (s % 876) e (Nat.mod_lt _ (by decide))
      have hdm := Nat.div_add_mod s 876
      have hne : s / 876 + 1 ≠ j := by
        intro hj0
        exact hexc (s % 876) (Nat.mod_lt _ (by decide)) (by omega)
      refine ⟨by omega, ?_⟩
      rw [show s - 876 * j = 876 * (s / 876 - j) + s % 876 by omega,
        codeG_shift (s / 876 - j) (by omega) (s % 876) e (Nat.mod_lt _ (by decide)) (by omega),
        if_neg h0]
      omega
    · omega

end Tile.Construction.Passes.Fup.G4Rows
