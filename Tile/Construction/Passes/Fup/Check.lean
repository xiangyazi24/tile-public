/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.PieceGenerated
public import Tile.Checker.IndexTree
public import Tile.Construction.Passes.Fup.CheckBase
public import Tile.Construction.Passes.Fup.G4Contact
import all Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section


/-!
# FUP: a linear contact checker over the FUP rows, and its soundness

The FUP stock (`Tile.Construction.Passes.Fup.PieceGenerated.tileRows`, rows `0 … 7883`; rows `7884`,
`7885` are the two FAN launch rows that `Tile.Construction.Passes.Fup.Restrict` removes) exists only
as a numeric table.  This module states the FUP-internal half of the whole-U* contact law
conditional on one Boolean `fupCheck`, and proves that implication once;
`Tile.Construction.Passes.Fup.CheckRun` evaluates `fupCheck` in the kernel.

## The data

* `predNat` (base 8, digit `k`) assigns every row `k < 7884` its input face (`0 … 5` for `xm, xp,
  ym, yp, zm, zp`): the receiving face of the row's template
  (`Tile.Construction.Passes.Fup.G4Contact.predNatG`).
* `maskOf c` is a six-bit mask of directions for every label `c < 7888`: the producing face of the
  label the codec decodes (`Tile.Construction.Passes.Fup.G4Contact.maskOfG`).

## The check

`fupCheck` reads every row once:

* (C1) every non-input face `d` of row `k` carrying label `c` has bit `idx d` set in `maskOf c`;
* (C2) no mask `maskOf c` has two opposite bits.

## Soundness (`child_input`)

If row `k` carries `c` on a non-input face `d` and row `k'` carries `c` on `d.opposite`, then the
input of row `k'` is `d.opposite`: otherwise (C1) at row `k'` sets the bit of `d.opposite` in
`maskOf c`, and (C1) at row `k` sets the bit of `d`, against (C2).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry
open Tile.Checker.IndexTree
open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm
    zp)

/-! ## 1. Data (from the generator) -/

/-- The assigned input faces of the FUP rows, base 8, row `k` at digit `k`
(`0 … 5` = `xm, xp, ym, yp, zm, zp`): each template's receiving face
(`Tile.Construction.Passes.Fup.G4Contact.predNatG`). -/
def predNat : Nat := Tile.Construction.Passes.Fup.G4Contact.predNatG

/-! ## 2. The checker -/

/-- The mask of label `c`: the producing face of the label the codec decodes (`0` past `7888`). -/
def maskOf (c : Nat) : Nat := Tile.Construction.Passes.Fup.G4Contact.maskOfG c

theorem mem_dirs : ∀ d : Direction 3, d ∈ dirs := by decide

def dirOf : Nat → Option (Direction 3)
  | 0 => some xm
  | 1 => some xp
  | 2 => some ym
  | 3 => some yp
  | 4 => some zm
  | 5 => some zp
  | _ => none

theorem idx_lt : ∀ d : Direction 3, idx d < 6 := by decide

theorem idx_opposite : ∀ d : Direction 3, idx d.opposite = oppIdx (idx d) := by decide

theorem dirOf_idx : ∀ d : Direction 3, dirOf (idx d) = some d := by decide

theorem toPhysical_code (r : TileRow) (d : Direction 3) :
    r.toPhysical d = decodePort (code r d) := by
  simp only [TileRow.toPhysical, Tile.Construction.Passes.Fup.PieceGenerated.mk, code]
  split_ifs <;> rfl

theorem decodePort_some {n : Nat} {l : Label} (h : decodePort n = some l) : n = l.val + 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    by_cases hn : n < 7888
    · simp only [decodePort, dif_pos hn, Option.some.injEq] at h
      subst h
      rfl
    · simp only [decodePort, dif_neg hn] at h
      cases h

/-- The local property of a face `d` of row `r` with input index `p`. -/
def faceOK (r : TileRow) (p : Nat) (d : Direction 3) : Bool :=
  code r d == 0 || idx d == p || bit (maskOf (code r d - 1)) (idx d)

/-- The local property of a row with input index `p`. -/
def rowOK (r : TileRow) (p : Nat) : Bool :=
  decide (p < 6) && dirs.all (faceOK r p)

/-- The first `m` rows, with the input indices read off the base-8 digits of `n`. -/
def rowsOK : Nat → List TileRow → Nat → Bool
  | 0, _, _ => true
  | m + 1, r :: rs, n => rowOK r (n % 8) && rowsOK m rs (n / 8)
  | _ + 1, [], _ => false

/-- **The FUP contact checker**: one pass over the rows, one over the masks. -/
def fupCheck : Bool :=
  rowsOK 7884 tileRows predNat &&
    (List.range 7888).all fun c => pairFree (maskOf c)

/-! ## 3. Soundness -/

/-- The physical (numeric-label) tile of FUP row `k`. -/
def rowTile (k : Nat) : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile :=
    (nth tileRows k blank).toPhysical

/-- The assigned input face of row `k`. -/
def predOf (k : Nat) : Option (Direction 3) := dirOf (predNat / 8 ^ k % 8)

theorem rowsOK_nth : ∀ (m : Nat) (rs : List TileRow) (n : Nat), rowsOK m rs n = true →
    ∀ k, k < m → rowOK (nth rs k blank) (n / 8 ^ k % 8) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ + 1, [], _, h, _, _ => by simp [rowsOK] at h
  | m + 1, r :: rs, n, h, k, hk => by
    simp only [rowsOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa [nth] using h.1
    | succ k =>
      have := rowsOK_nth m rs (n / 8) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa [nth] using this

/-- **(C1) at a row**: every row `k < 7884` has an input face, and every other nonblank face sets
its own bit in the mask of its label. -/
theorem out_mask (hc : fupCheck = true) (k : Nat) (hk : k < 7884) :
    ∃ p, predOf k = some p ∧ ∀ (d : Direction 3) (l : Label), rowTile k d = some l → d ≠ p →
      bit (maskOf l.val) (idx d) = true := by
  simp only [fupCheck, Bool.and_eq_true] at hc
  obtain ⟨hrows, -⟩ := hc
  have hr := rowsOK_nth 7884 tileRows predNat hrows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hp6, hfaces⟩ := hr
  have hsome : ∃ p, dirOf ((predNat / 8 ^ k % 8)) = some p := by
    generalize (predNat / 8 ^ k % 8) = n at hp6 ⊢
    match n, hp6 with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
    | 5, _ => exact ⟨_, rfl⟩
    | n + 6, h => exact absurd h (by omega)
  obtain ⟨p, hp⟩ := hsome
  refine ⟨p, hp, ?_⟩
  intro d l hl hdp
  have hf := hfaces d (mem_dirs d)
  unfold rowTile at hl
  rw [toPhysical_code] at hl
  have hcode := decodePort_some hl
  have hip : idx d ≠ (predNat / 8 ^ k % 8) := by
    intro h
    apply hdp
    have := dirOf_idx d
    rw [h, hp] at this
    exact (Option.some.inj this).symm
  simp only [faceOK, hcode, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (h0 | h1) | h2
  · omega
  · exact absurd h1 hip
  · simpa using h2

/-- **(C2)**: no mask has two opposite bits. -/
theorem pair_free (hc : fupCheck = true) (c : Nat) (hc' : c < 7888) (g : Nat) (hg : g < 6) :
    ¬ (bit (maskOf c) g = true ∧ bit (maskOf c) (oppIdx g) = true) := by
  simp only [fupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 c hc'
  simp only [pairFree, List.all_eq_true, List.mem_range] at h
  have h' := h g hg
  rintro ⟨h1, h2⟩
  rw [h1, h2] at h'
  exact absurd h' (by decide)

/-- **Soundness of `fupCheck`**: if row `k` carries label `l` on a non-input face `d` and row `k'`
carries `l` on `d.opposite`, then the input face of row `k'` is `d.opposite`. -/
theorem child_input (hc : fupCheck = true) {k k' : Nat} (hk : k < 7884) (hk' : k' < 7884)
    {p : Direction 3} (hp : predOf k = some p) {d : Direction 3} {l : Label}
    (hd : rowTile k d = some l) (hdp : d ≠ p) (hd' : rowTile k' d.opposite = some l) :
    predOf k' = some d.opposite := by
  obtain ⟨p0, hp0, hk0⟩ := out_mask hc k hk
  rw [hp] at hp0
  cases hp0
  have h1 := hk0 d l hd hdp
  obtain ⟨p', hp', hk1⟩ := out_mask hc k' hk'
  by_cases he : d.opposite = p'
  · rw [hp', he]
  · exfalso
    have h2 := hk1 d.opposite l hd' he
    rw [idx_opposite] at h2
    exact pair_free hc l.val l.isLt (idx d) (idx_lt d) ⟨h1, h2⟩

end Tile.Construction.Passes.Fup.Check

#print axioms Tile.Construction.Passes.Fup.Check.out_mask
#print axioms Tile.Construction.Passes.Fup.Check.child_input
