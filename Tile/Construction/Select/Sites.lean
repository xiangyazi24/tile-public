/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommitLegal
public import Tile.Construction.Model.Repr
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Race.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The R5 SELECT commit sites and the positional §7 layout (P15, A7)

## Where the SELECT row keeps a tile identity

The physical SELECT row carries **no tile-id bits**.  A flag of the carried word is the
six-bit symbol `[1, eligible, final, EM, T, 0]`
(`Tile.Construction.Passes.Out.CarriedWord.Sym.flag`, `Tile.Construction.Select.Select.encF`,
`b2.py` lines 28–66), and segment `s` of record `r` lists one flag per target tile, in the code's
enumeration order (`Tile.Construction.Passes.Out.CarriedWord.flagSyms`,
`Tile.Construction.Select.CarriedWordSelection.codeTab`).  The selected tile is therefore
the **ordinal of the taken flag inside its segment**; SELECT writes only the take/skip value of each
LIVE flag's p4 bit (`b2.py` `sel`: `p4 := 1` at the take, `0` elsewhere, non-LIVE flags copied).  So
`CommitLayout.entry` has nothing physical to read: the payload bit cells of
`CommitDecoderPayload` (`bitOf`, `width`, `bitCell`) have no counterpart, and the entry
reader that matches the machine is the fixed table `cand` below (the source analysis §3,
"recommended simplification").  With it the late-entry kind of
`Tile.Construction.Native.CommitLegal.FirstDecode.firstDecode_cases` cannot occur, and no bit-cell
clause is owed (`Tile.Construction.Native.CommitLegal.commitLegal_positional`).

## The site formula

Enumerate every flag of the word in scan order: record `r = 1..n`, segment `s = 0..3`,
flag `j = 0..n-1`, site `k = 4n(r-1) + ns + j < 4n²`, candidate `j = k % n`.  The whole
row is `1 + bitsF(word)` bit stations (a header station, then six bits per symbol; the
counter pairs twelve), and the word is
`D D · CB · S · B0 · records · S · P · S · E` with fifteen counters of width `w`.  The p4
bit of site `k` is station

  `siteBit n w k = 131 + 180 w + 6k + 6⌊k/n⌋ + 6⌊k/4n⌋`

(`1` header `+ 108 + 180w` for `D D · CB · S` `+ 6` for `B0` `+ 6` record header
`+ 6` segment header `+ 4` for p4, plus `(30 + 24n)(r-1) + (6 + 6n)s + 6j`).  Checked
against the physical CB/P replay (`design-round5/cbp/cases/cbp-replay-*.json`,
`choice_cells`, 16 cases with a take): the recorded choice cells `(13025,-2,0)`,
`(87905,-2,0)`, `(18017,-2,0)`, `(92897,-2,0)` for `(n,w) = (2,1), (2,14), (3,1), (3,14)`
are stations `407, 2747, 563, 2903` of a row with station origin `1 + 32i`, and these are
`siteBit` of the first flag of the LIVE segment (record 2 segment E, resp. record 3
segment S) in each case, on all four sides.  The choice tile is the `R1_SA` cell
`(0,-1,0)` of its station (`PassDriverSelectGenerated`), so in the R5 native S frame the
commit cell is `Tile.Construction.Model.Repr.selectCommitRel L a (siteBit n w k) = (px + 32 i, yd +
16, 0)` with `px = -(32L + 17)`, `yd = -a + 1` (the source analysis, the source analysis §0).  Side
`d` is the `d`-fold quarter turn `(x, y, z) ↦ (y, -x, z)` of the native frame (the race generator's
`rot_pos`, `Tile.Construction.Model.Scale.rot1`), and the block offset is
`Tile.Construction.Model.Repr.blockOff`.

## Results

* `siteBit_strictMono`, `siteBit_add_le_wordLength` — the arithmetic, for every `n, w, wh`;
* `station_bounded` — every commit cell of every side lies strictly inside the block
  (`|coordinate| < c/2`), for every `n`;
* `layoutSeparated` — **`Tile.Construction.Native.CommitLegal.Separated`** for the positional R5
  layout, for every `n`, every side and every classifier: stations are never the centre (different
  `z`: `0` against the race centre's `-14`), and distinct in-range sites of one side are
  distinct cells;
* `cand_mem` — the entry table names inventory tiles;
* `commitLegal_r5` — A7 for the positional R5 layout from `SeedRooted`,
  `TakeLastPositional` and `TakeAuthenticated` (no bit-cell or entry clause).

The take/pass classifiers `IsTake`/`IsPass`, the seed table `seedOf` and the side gate
`sideOf` stay parameters here (they are the finite effect-aware SELECT table and the race
stock's claim tiles).  The relation between the size parameter `n` of the geometry and
`code.tiles.length` is not in Lean; `cand` reads `code.tiles[k % n]?`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Sites

open Tile.Geometry Tile.ATAM Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Race.Generated (pos)

/-! ## 1. The p4 bit station of a flag site -/

/-- The p4 bit station of scan-order flag site `k` (records of `n` tiles, counter width
`w`), counting the row's header station as station `0`. -/
def siteBit (n w k : ℕ) : ℕ := 131 + 180 * w + 6 * k + 6 * (k / n) + 6 * (k / (4 * n))

/-- The number of flag sites of a word with `n` records. -/
def siteCount (n : ℕ) : ℕ := 4 * n * n

theorem siteBit_strictMono (n w : ℕ) : StrictMono (siteBit n w) := by
  intro j k hjk
  unfold siteBit
  have h1 : j / n ≤ k / n := Nat.div_le_div_right hjk.le
  have h2 : j / (4 * n) ≤ k / (4 * n) := Nat.div_le_div_right hjk.le
  omega

/-- Every site's p4 station lies at least 20 stations before the end of the row. -/
theorem siteBit_add_le_wordLength (n w wh k : ℕ) (hk : k < siteCount n) :
    siteBit n w k + 20 ≤ Tile.Construction.Model.Scale.wordLength n w wh := by
  unfold siteCount at hk
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have h1 : k / n < 4 * n := (Nat.div_lt_iff_lt_mul hn).2 (by
    calc k < 4 * n * n := hk
      _ = 4 * n * n := rfl)
  have h2 : k / (4 * n) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring)
  unfold siteBit Tile.Construction.Model.Scale.wordLength
  have hsq : n ^ 2 = n * n := sq n
  have hk' : k < 4 * (n * n) := by
    calc k < 4 * n * n := hk
      _ = 4 * (n * n) := by ring
  rw [hsq]
  generalize n * n = m at hk' ⊢
  omega

/-! ## 2. Rotation and the commit cell -/

/-- One quarter turn `(x, y, z) ↦ (y, -x, z)` (`Tile.Construction.Model.Scale.rot1`, the race
generator's `rot_pos`). -/
def rotQ (p : Position 3) : Position 3 := pos (p 1) (-(p 0)) (p 2)

/-- Side `j`'s frame: `j` quarter turns. -/
def rotQn (j : ℕ) (p : Position 3) : Position 3 := rotQ^[j % 4] p

theorem rotQ_injective : Function.Injective rotQ := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [rotQ, pos] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> omega

theorem rotQn_injective (j : ℕ) : Function.Injective (rotQn j) :=
  rotQ_injective.iterate _

theorem rotQ_z (p : Position 3) : rotQ p 2 = p 2 := by simp [rotQ, pos]

theorem rotQn_z (j : ℕ) (p : Position 3) : rotQn j p 2 = p 2 := by
  unfold rotQn
  induction j % 4 generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, rotQ_z]

/-- The native (side-0) commit cell of site `k`. -/
def commitNative (n k : ℕ) : Position 3 :=
  Tile.Construction.Model.Repr.selectCommitRel (Tile.Construction.Model.Scale.wordLengthR5 n)
      (Tile.Construction.Model.Scale.radiusR5 n)
    (siteBit n (Tile.Construction.Model.Scale.widths n).1 k)

/-- **The SELECT commit cell of site `k` on side `d`**, as a block offset. -/
def station (n : ℕ) (d : Fin 4) (k : ℕ) : Blocks.Offset 3
    (Tile.Construction.Model.Repr.blockScale n) :=
  Tile.Construction.Model.Repr.blockOff n (rotQn d (commitNative n k))

/-! ## 3. Everything lies strictly inside the block -/

/-- Strictly inside the centred block: every coordinate has absolute value `< c/2`. -/
def Bounded (n : ℕ) (p : Position 3) : Prop :=
  ∀ i, -Tile.Construction.Model.Repr.halfScale n < p i ∧ p i <
      Tile.Construction.Model.Repr.halfScale n

theorem bounded_rotQ {n : ℕ} {p : Position 3} (h : Bounded n p) : Bounded n (rotQ p) := by
  intro i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> simp [rotQ, pos] <;> omega

theorem bounded_rotQn {n : ℕ} (j : ℕ) {p : Position 3} (h : Bounded n p) :
    Bounded n (rotQn j p) := by
  unfold rotQn
  induction j % 4 generalizing p with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (bounded_rotQ h)

theorem scale_eq_two_half (n : ℕ) :
    Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) =
      (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  unfold Tile.Construction.Model.Repr.halfScale
  rw [hs, hc]
  omega

/-- The integer value of a coordinate of `blockOff`. -/
theorem blockOff_coe (n : ℕ) (p : Position 3) (i : Fin 3) :
    (((Tile.Construction.Model.Repr.blockOff n p i : Fin _) : ℕ) : ℤ) =
      (Tile.Construction.Model.Repr.halfScale n + p i) %
          Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) := by
  unfold Tile.Construction.Model.Repr.blockOff
  rw [Blocks.offset_coe, Blocks.offsetInt_apply]
  congr 1
  fin_cases i <;> rfl

theorem blockOff_coe_of_bounded {n : ℕ} {p : Position 3} (h : Bounded n p) (i : Fin 3) :
    (((Tile.Construction.Model.Repr.blockOff n p i : Fin _) : ℕ) : ℤ) =
        Tile.Construction.Model.Repr.halfScale n + p i := by
  rw [blockOff_coe, scale_eq_two_half]
  have := h i
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- `blockOff` is injective on bounded cells. -/
theorem blockOff_injOn {n : ℕ} {p q : Position 3} (hp : Bounded n p) (hq : Bounded n q)
    (h : Tile.Construction.Model.Repr.blockOff n p = Tile.Construction.Model.Repr.blockOff n q) :
        p = q := by
  funext i
  have := congrArg (fun o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n) =>
    (((o i : Fin _) : ℕ) : ℤ)) h
  rw [blockOff_coe_of_bounded hp, blockOff_coe_of_bounded hq] at this
  omega

/-- **Every native commit cell is strictly inside the block**, for every `n`: its `x` is
between `-(32L + 17)` and `-657`, its `y` is `-a + 17`, its `z` is `0`, and
`c/2 = a + 113 > 32L + 17`. -/
theorem commitNative_bounded (n k : ℕ) (hk : k < siteCount n) :
    Bounded n (commitNative n k) := by
  have hle := siteBit_add_le_wordLength n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 k hk
  have hrad := (Tile.Construction.Model.Scale.radius_bounds n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2).1
  have hcl := Tile.Construction.Model.Scale.scaleR5_closed_form n
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  have ha : Tile.Construction.Model.Scale.radiusR5 n =
      Tile.Construction.Model.Scale.radius n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 :=
    rfl
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL] at hle
  rw [← hL, ← ha] at hrad
  intro i
  fin_cases i <;>
    simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos, hhalf] <;> omega

theorem station_bounded (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Bounded n (rotQn d (commitNative n k)) :=
  bounded_rotQn _ (commitNative_bounded n k hk)

/-! ## 4. Separation -/

theorem commitNative_injOn (n : ℕ) {j k : ℕ} (hjk : j < k) :
    commitNative n j ≠ commitNative n k := by
  intro h
  have h0 := congrFun h 0
  have hs := siteBit_strictMono n (Tile.Construction.Model.Scale.widths n).1 hjk
  simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos] at h0
  omega

/-- Distinct in-range sites of one side are distinct cells. -/
theorem station_ne_station (n : ℕ) (d : Fin 4) {j k : ℕ} (hjk : j < k) (hk : k < siteCount n) :
    station n d j ≠ station n d k := by
  intro h
  exact commitNative_injOn n hjk (rotQn_injective d
    (blockOff_injOn (station_bounded n d j (by omega)) (station_bounded n d k hk) h))

/-- A commit cell is never the race centre: its `z` is `0`, the centre's is `-14`. -/
theorem station_ne_center (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    station n d k ≠ Tile.Construction.Model.Repr.centerOff n := by
  intro h
  have hz := congrArg (fun o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n) =>
    (((o 2 : Fin _) : ℕ) : ℤ)) h
  unfold station Tile.Construction.Model.Repr.centerOff at hz
  rw [blockOff_coe_of_bounded (station_bounded n d k hk), rotQn_z] at hz
  have hc := Tile.Construction.Model.Repr.centerOff_shift_inBounds n 2
  rw [blockOff_coe, scale_eq_two_half] at hz
  have hcz : (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) 2 =
      -14 := rfl
  have hhalf : (0 : ℤ) ≤ Tile.Construction.Model.Repr.halfScale n := by
      unfold Tile.Construction.Model.Repr.halfScale; omega
  have h14 := Tile.Construction.Model.Repr.shift_inBounds n (z := -14) (by norm_num)
  rw [hcz, Int.emod_eq_of_lt (by omega) (by rw [← scale_eq_two_half]; omega)] at hz
  simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos] at hz

/-! ## 5. The positional R5 layout -/

variable {T : Type*} {code : CanonicalTargetCode 2}

/-- The candidate of site `k`: tile `k % n` of the code, for in-range sites. -/
def cand (code : CanonicalTargetCode 2) (n : ℕ) (_d : Fin 4) (k : ℕ) :
    Option (TileType 2 (GluePort code.Label)) :=
  if k < siteCount n then (code.tiles[k % n]?).map code.decodeTile else none

theorem cand_mem (hcode : code.Valid) (n : ℕ) (d : Fin 4) (k : ℕ)
    {t : TileType 2 (GluePort code.Label)} (h : cand code n d k = some t) :
    t ∈ (code.system hcode).tileSet := by
  unfold cand at h
  split_ifs at h
  obtain ⟨tc, htc, rfl⟩ := Option.map_eq_some_iff.mp h
  show code.decodeTile tc ∈ code.tileFinset
  unfold CanonicalTargetCode.tileFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨tc, List.mem_of_getElem? htc, rfl⟩)

/-- **The positional R5 §7 layout**: centre `Tile.Construction.Model.Repr.centerOff n`, the SELECT
commit cells `station n`, `4n²` sites per side, entry `cand`.  Seed table, side gate and the
take/pass classifiers are parameters. -/
def layout (code : CanonicalTargetCode 2) (n : ℕ)
    (seedOf : T → Option (TileType 2 (GluePort code.Label))) (sideOf : T → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → T → Prop) (take_not_pass : ∀ d k τ,
        IsTake d k τ → ¬ IsPass d k τ) :
    CommitLayout (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) T (Fin 4)
      (TileType 2 (GluePort code.Label)) :=
  Tile.Construction.Native.CommitLegal.positionalLayout (Tile.Construction.Model.Repr.centerOff n)
      seedOf sideOf (fun _ => siteCount n)
    (station n) IsTake IsPass take_not_pass (cand code n)

/-- **P15 layout separation for the positional R5 layout, for every `n`.** -/
theorem layoutSeparated {SL : Type} [DecidableEq SL] (code : CanonicalTargetCode 2) (n : ℕ)
    (seedOf : TileType 3 (GluePort SL) → Option (TileType 2 (GluePort code.Label)))
    (sideOf : TileType 3 (GluePort SL) → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → TileType 3 (GluePort SL) → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ) :
    Tile.Construction.Native.CommitLegal.Separated (layout code n seedOf sideOf IsTake IsPass
        take_not_pass) :=
  ⟨fun d k hk => station_ne_center n d k hk,
   fun d _ _ hjk hk => station_ne_station n d hjk hk⟩

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites
#print axioms siteBit_strictMono
#print axioms siteBit_add_le_wordLength
#print axioms commitNative_bounded
#print axioms station_ne_station
#print axioms station_ne_center
#print axioms cand_mem
#print axioms layoutSeparated
end Tile.Construction.Select.Sites
