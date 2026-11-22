/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4LabCensus
import all Tile.Construction.Passes.Fup.G4LabCensus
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
# G4: the arithmetic codec of the FUP labels

G4 numbers the FUP labels by an arithmetic codec, not by a rank of spellings
  (`docs/refactor/FUP-STRUCTURAL.md`,
G4 design).  On the pass-`0` typed labels (`FLab`), `enc0` is a fixed offset per label family
  plus the field
index, with the census holes skipped; `dec0` is its inverse.  The layout follows the
  construction, per parity
(even at `0`, odd at `433`):

* reader block (`rdr`): `lo false n` (even `n < 4`; odd `n ∈ {0, 3}`), then `ln 0, ln 1, bi, cp,
  branch _,
  q _, d _, sa _, guide entrance, guide fork, reset`, then `guide (edge i)`, `i < 62`;
* station `0`'s private block, then station `1`'s (`prv`, bit `b`): `store _`, `northPath n` (`n
  ≤ northTop b`
  without the shear index), the terminal (`evenJog`/`evenDrop` or `oddRepair`), `returnPath n`
    (`n < N`
  without the bridge and shear holes, G4-a), `bridge k o`, `shear (northPath _) k`, `shear
    (returnPath _) k`;
* route block (`rtL`): `tailEdge`, `westEdge`, `lowerEdge true/false` (without the shear
  crossings `10`, `35`),
  `headEdge` (without `11`), their shear labels, `lowerStart _`, `tailFork`, `upperStart`,
    `westArrive`, `westIn`.

The route's `launch` has no code of its own: in pass `j` it is pass `j+1`'s LU input (`passLab`,
  `nextLab`).
So the 876 non-launch pass-`0` labels get the codes `0..875`, each once (Python mirror
`~/tmp/tile-tools/uis/g4/codec.py`, checked on `scripts/data/fup-pass0-typed.tsv`).

**How the codec is proved (no list is decided).**  The census
  (`Tile.Construction.Passes.Fup.G4LabCensus.templates0_census`) says which
labels occur: `flabsP p`, written family by family from the piece definitions.  Here:

1. *Arithmetic* (`omega`): `rank1`/`unrank1` (one hole) and `rank2`/`unrank2` (two holes) are
  inverse on an
   interval with holes, with their range bounds.
2. *Block round trips*: `rdrIdx p (rdrOf p r) = r`, `prvIdx p b (prvOf p b r) = r`, `routeIdx
  (routeOf r) = r`
   on each block, by the block's `if` chain.  Hence `enc0 (dec0 n) = n` for `n < 876` (`enc0_dec0`).
3. *Every code is used*: `dec0 n ∈ flabsP p` (`decP_mem`), block by block, with the witness from
  the census
   sublist of its family (`rdr_mem`, `prv_mem`, `route_mem`).
4. *Left inverse on the census labels*: `dec0 (enc0 x) = x` and `enc0 x < 876` for `x ∈ flabsP
  p`, not a
   launch (`good_flabsP`), family by family; injectivity (`enc0_inj`) follows.

Fixed station and route labels use constructor-specific index and decoder lemmas. Index families
(`northPath`, `returnPath`, guide edges, route edges, shear labels) are symbolic.

On `FupLab`, `enc (pass j l) = 876 j + enc0 l`, `enc (fan p) = 7884 + p` and `enc (fanLn p) =
  7886 + p`
(G4-b: FAN's `ln 0`, the two FAN-only codes).  Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)
open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)
open Tile.Construction.Passes.Lift.Lft1Control (step)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole
  returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)
open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)
open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs
    routeLabs)
open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP templates0_census mem_flabsP_A
    mem_flabsP_B
  mem_flabsP_C)

/-! ## Ranks in an interval with holes -/

def bit : Bool → ℕ
  | true => 1
  | false => 0

/-- Rank of `n` among the naturals without the hole `h`. -/
def rank1 (n h : ℕ) : ℕ := if h < n then n - 1 else n
/-- The `r`-th natural without the hole `h`. -/
def unrank1 (r h : ℕ) : ℕ := if h ≤ r then r + 1 else r
/-- Rank of `n` among the naturals without the holes `h1 < h2`. -/
def rank2 (n h1 h2 : ℕ) : ℕ := rank1 (rank1 n h2) h1
/-- The `r`-th natural without the holes `h1 < h2`. -/
def unrank2 (r h1 h2 : ℕ) : ℕ := unrank1 (unrank1 r h1) h2

def fin2 (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem unrank1_rank1 (n h : ℕ) (hn : n ≠ h) : unrank1 (rank1 n h) h = n := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem unrank1_ne (r h : ℕ) : unrank1 r h ≠ h := by
  unfold unrank1
  split_ifs <;> omega

theorem unrank1_le (r h t : ℕ) (hr : r < t) (ht : h ≤ t) : unrank1 r h ≤ t := by
  clear ht
  unfold unrank1
  split_ifs <;> omega

theorem rank1_lt (n h t : ℕ) (hn : n ≤ t) (hne : n ≠ h) (ht : h ≤ t) : rank1 n h < t := by
  unfold rank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem unrank2_rank2 (n h1 h2 : ℕ) (hn1 : n ≠ h1) (hn2 : n ≠ h2) (h12 : h1 < h2) :
    unrank2 (rank2 n h1 h2) h1 h2 = n := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem unrank2_ne1 (r h1 h2 : ℕ) (h12 : h1 < h2) : unrank2 r h1 h2 ≠ h1 := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem unrank2_ne2 (r h1 h2 : ℕ) : unrank2 r h1 h2 ≠ h2 := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem unrank2_lt (r t h1 h2 : ℕ) (hr : r < t - 2) : unrank2 r h1 h2 < t := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem rank2_lt (n t h1 h2 : ℕ) (hn : n < t) (hne1 : n ≠ h1) (hne2 : n ≠ h2) (h12 : h1 < h2)
    (h2t : h2 < t) : rank2 n h1 h2 < t - 2 := by
  unfold rank2 rank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

/-! ## Block sizes -/

def baseP : Parity → ℕ
  | .even => 0
  | .odd => 433

def sizeP : Parity → ℕ
  | .even => 433
  | .odd => 443

def lo0 : Parity → ℕ
  | .even => 4
  | .odd => 2

def rdrSize (p : Parity) : ℕ := lo0 p + 15 + 62

def nStore : Parity → ℕ
  | .even => 2
  | .odd => 3

def nTerm : Parity → ℕ
  | .even => 4
  | .odd => 5

/-- Labels of a station's private block before its bridges. -/
def preBridge (p : Parity) (b : Bool) : ℕ := nStore p + northTop b + nTerm p + (returnCount p b - 2)

def prvSize (p : Parity) (b : Bool) : ℕ := preBridge p b + 4 + 16

/-- Offset of station `b`'s private block in the parity block. -/
def prvOff (p : Parity) : Bool → ℕ
  | false => rdrSize p
  | true => rdrSize p + prvSize p false

/-- Offset of the route block in the parity block. -/
def routeOff (p : Parity) : ℕ := rdrSize p + prvSize p false + prvSize p true

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

theorem base_size (p : Parity) : baseP p + sizeP p ≤ 876 := by
  cases p <;> decide

theorem rdr_le_route (p : Parity) : rdrSize p ≤ routeOff p := by
  change rdrSize p ≤ rdrSize p + prvSize p false + prvSize p true
  omega

theorem prvOff_add (p : Parity) (b : Bool) : prvOff p b + prvSize p b ≤ routeOff p := by
  cases b
  · change rdrSize p + prvSize p false ≤ rdrSize p + prvSize p false + prvSize p true
    omega
  · change rdrSize p + prvSize p false + prvSize p true ≤ rdrSize p + prvSize p false + prvSize
      p true
    omega

/-- The two return holes lie inside the return range, the bridge hole first. -/
theorem holes_lt (p : Parity) (b : Bool) :
    returnBridgeHole p b < returnShearHole p b ∧ returnShearHole p b < returnCount p b ∧
      2 ≤ returnCount p b := by
  cases p <;> cases b <;> decide

theorem northShear_le (b : Bool) : northShear b ≤ northTop b := by
  cases b <;> decide

/-! ## Reader block -/

/-- Index of `lo _ n` in the reader block: even `n < 4`; odd `n ∈ {0, 3}`. -/
def loIdx : Parity → ℕ → ℕ
  | .even, n => n
  | .odd, n => n / 3

/-- The `lo` index of reader slot `r < lo0 p`. -/
def loOf : Parity → ℕ → ℕ
  | .even, r => r
  | .odd, r => 3 * r

def rdrIdx (p : Parity) : LL → ℕ
  | .lo _ n => loIdx p n
  | .ln e => lo0 p + e.val
  | .bi => lo0 p + 2
  | .cp => lo0 p + 3
  | .branch false => lo0 p + 4
  | .branch true => lo0 p + 5
  | .q false => lo0 p + 6
  | .q true => lo0 p + 7
  | .d false => lo0 p + 8
  | .d true => lo0 p + 9
  | .sa false => lo0 p + 10
  | .sa true => lo0 p + 11
  | .guide .entrance => lo0 p + 12
  | .guide .fork => lo0 p + 13
  | .reset => lo0 p + 14
  | .guide (.edge i) => lo0 p + 15 + i.val
  | _ => 0

def fixOf : ℕ → LL
  | 0 => .ln 0
  | 1 => .ln 1
  | 2 => .bi
  | 3 => .cp
  | 4 => .branch false
  | 5 => .branch true
  | 6 => .q false
  | 7 => .q true
  | 8 => .d false
  | 9 => .d true
  | 10 => .sa false
  | 11 => .sa true
  | 12 => .guide .entrance
  | 13 => .guide .fork
  | _ => .reset

def rdrOf (p : Parity) (r : ℕ) : LL :=
  if r < lo0 p then .lo false (loOf p r)
  else if r - lo0 p < 15 then fixOf (r - lo0 p)
  else .guide (.edge ⟨(r - lo0 p - 15) % 62, Nat.mod_lt _ (by decide)⟩)

/-! ## A station's private block -/

def storeIdx : Parity → StoreEdge → ℕ
  | .even, .saSb => 0
  | .even, .sbSc => 1
  | .even, .saSa2 => 0
  | .odd, .saSa2 => 0
  | .odd, .saSb => 1
  | .odd, .sbSc => 2

def storeOf : Parity → ℕ → StoreEdge
  | .even, 0 => .saSb
  | .even, _ => .sbSc
  | .odd, 0 => .saSa2
  | .odd, 1 => .saSb
  | .odd, _ => .sbSc

def prvIdx (p : Parity) (b : Bool) : LL → ℕ
  | .store e => storeIdx p e
  | .northPath n => nStore p + rank1 n (northShear b)
  | .evenJog e => nStore p + northTop b + e.val
  | .evenDrop e => nStore p + northTop b + 2 + e.val
  | .oddRepair n => nStore p + northTop b + n
  | .returnPath n =>
      nStore p + northTop b + nTerm p + rank2 n (returnBridgeHole p b) (returnShearHole p b)
  | .bridge k o => preBridge p b + 2 * k.val + bit o
  | .shear (.northPath _) k => preBridge p b + 4 + k
  | .shear (.returnPath _) k => preBridge p b + 12 + k
  | _ => 0

def termOf : Parity → ℕ → LL
  | .even, r => if r < 2 then .evenJog (fin2 r) else .evenDrop (fin2 (r - 2))
  | .odd, r => .oddRepair r

def prvOf (p : Parity) (b : Bool) (r : ℕ) : LL :=
  if r < nStore p then .store (storeOf p r)
  else if r - nStore p < northTop b then .northPath (unrank1 (r - nStore p) (northShear b))
  else if r - nStore p - northTop b < nTerm p then termOf p (r - nStore p - northTop b)
  else if r < preBridge p b then
    .returnPath (unrank2 (r - nStore p - northTop b - nTerm p) (returnBridgeHole p b)
      (returnShearHole p b))
  else if r - preBridge p b < 4 then
    .bridge (fin2 ((r - preBridge p b) / 2)) (decide ((r - preBridge p b) % 2 = 1))
  else if r - preBridge p b - 4 < 8 then .shear (.northPath (northShear b)) (r - preBridge p b - 4)
  else .shear (.returnPath (returnShearHole p b)) (r - preBridge p b - 12)

/-! ## Route block -/

def routeIdx : LR → ℕ
  | .tailEdge i => i
  | .westEdge i => 12 + i
  | .lowerEdge true i => 41 + rank2 i 10 35
  | .lowerEdge false i => 85 + rank2 i 10 35
  | .headEdge i => 129 + rank1 i 11
  | .shear (.lowerEdge true 10) k => 178 + k
  | .shear (.lowerEdge true _) k => 186 + k
  | .shear (.lowerEdge false 10) k => 194 + k
  | .shear (.lowerEdge false _) k => 202 + k
  | .shear (.headEdge _) k => 210 + k
  | .lowerStart true => 218
  | .lowerStart false => 219
  | .tailFork => 220
  | .upperStart => 221
  | .westArrive => 222
  | .westIn => 223
  | _ => 0

def routeOf (r : ℕ) : LR :=
  if r < 12 then .tailEdge r
  else if r < 41 then .westEdge (r - 12)
  else if r < 85 then .lowerEdge true (unrank2 (r - 41) 10 35)
  else if r < 129 then .lowerEdge false (unrank2 (r - 85) 10 35)
  else if r < 178 then .headEdge (unrank1 (r - 129) 11)
  else if r < 186 then .shear (.lowerEdge true 10) (r - 178)
  else if r < 194 then .shear (.lowerEdge true 35) (r - 186)
  else if r < 202 then .shear (.lowerEdge false 10) (r - 194)
  else if r < 210 then .shear (.lowerEdge false 35) (r - 202)
  else if r < 218 then .shear (.headEdge 11) (r - 210)
  else if r = 218 then .lowerStart true
  else if r = 219 then .lowerStart false
  else if r = 220 then .tailFork
  else if r = 221 then .upperStart
  else if r = 222 then .westArrive
  else .westIn

/-! ### `routeOf` by branch

`routeOf` is one `if` chain of sixteen branches.  It is characterized once, one lemma per
  branch, each proved by
rewriting the guards before it with `if_neg` and its own guard with `if_pos` (no `split_ifs`, no
  `simp` over the
chain); `route_cases` splits `r` into the sixteen blocks.  Every later proof about `routeOf`
  cases on
`route_cases` and rewrites with the branch lemma. -/

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

/-! ## The codec on pass-`0` labels -/

/-- **The code of a pass-`0` label.** -/
def enc0 : FLab → ℕ
  | .inl (.rdr p _ l) => baseP p + rdrIdx p l
  | .inl (.prv p _ b l) => baseP p + (prvOff p b + prvIdx p b l)
  | .inr (p, _, l) => baseP p + (routeOff p + routeIdx l)

/-- The label of slot `r` of parity block `p`. -/
def decP (p : Parity) (r : ℕ) : FLab :=
  if r < rdrSize p then .inl (.rdr p idS (rdrOf p r))
  else if r < prvOff p true then .inl (.prv p idS false (prvOf p false (r - prvOff p false)))
  else if r < routeOff p then .inl (.prv p idS true (prvOf p true (r - prvOff p true)))
  else .inr (p, .D, routeOf (r - routeOff p))

/-- **The pass-`0` label of a code.** -/
def dec0 (c : ℕ) : FLab := if c < 433 then decP .even c else decP .odd (c - 433)

/-- The route's launch (it has no code of its own). -/
def isLaunch : FLab → Bool
  | .inr (_, _, .launch) => true
  | _ => false

/-! ## Step 2: block round trips, `enc0 ∘ dec0 = id` below `876` -/

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

/-! ## `dec0` on each block -/

theorem dec0_base (p : Parity) (r : ℕ) (hr : r < sizeP p) : dec0 (baseP p + r) = decP p r := by
  cases p
  · have h : 0 + r < 433 := by
      have h' : r < 433 := hr
      omega
    change (if 0 + r < 433 then decP .even (0 + r) else decP .odd (0 + r - 433)) = decP .even r
    rw [if_pos h, Nat.zero_add]
  · have h : ¬ (433 + r < 433) := by omega
    change (if 433 + r < 433 then decP .even (433 + r) else decP .odd (433 + r - 433)) = decP .odd r
    rw [if_neg h, Nat.add_sub_cancel_left]

theorem decP_rdr (p : Parity) (r : ℕ) (hr : r < rdrSize p) :
    decP p r = .inl (.rdr p idS (rdrOf p r)) := by
  unfold decP
  rw [if_pos hr]

theorem decP_prv (p : Parity) (b : Bool) (i : ℕ) (hi : i < prvSize p b) :
    decP p (prvOff p b + i) = .inl (.prv p idS b (prvOf p b i)) := by
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  cases b
  · have e1 : prvOff p false = rdrSize p := rfl
    unfold decP
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
  · unfold decP
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem decP_route (p : Parity) (i : ℕ) : decP p (routeOff p + i) = .inr (p, .D, routeOf i) := by
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  unfold decP
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

/-! ## Step 4: the left inverse on the census labels, family by family -/

/-- `x` has a code below `876`, and the code decodes to `x`. -/
abbrev Good (x : FLab) : Prop := enc0 x < 876 ∧ dec0 (enc0 x) = x

theorem good_of_decP (p : Parity) (x : FLab) (i : ℕ) (hi : i < sizeP p) (he : enc0 x = baseP p + i)
    (hd : decP p i = x) : Good x := by
  refine ⟨?_, ?_⟩
  · rw [he]
    have := base_size p
    omega
  · rw [he, dec0_base p i hi, hd]

theorem good_rdr (p : Parity) (l : LL) (h1 : rdrIdx p l < rdrSize p) (h2 : rdrOf p (rdrIdx p l)
  = l) :
    Good (.inl (.rdr p idS l)) := by
  have hs := sizeP_eq p
  have hr := rdr_le_route p
  refine good_of_decP p _ (rdrIdx p l) (by omega) rfl ?_
  rw [decP_rdr p _ h1, h2]

theorem good_prv (p : Parity) (b : Bool) (l : LL) (h1 : prvIdx p b l < prvSize p b)
    (h2 : prvOf p b (prvIdx p b l) = l) : Good (.inl (.prv p idS b l)) := by
  have hs := sizeP_eq p
  have ho := prvOff_add p b
  refine good_of_decP p _ (prvOff p b + prvIdx p b l) (by omega) rfl ?_
  rw [decP_prv p b _ h1, h2]

theorem good_route (p : Parity) (l : LR) (h1 : routeIdx l < 224) (h2 : routeOf (routeIdx l) = l) :
    Good (.inr (p, .D, l)) := by
  have hs := sizeP_eq p
  refine good_of_decP p _ (routeOff p + routeIdx l) (by omega) rfl ?_
  rw [decP_route p _, h2]

/-! ### Tags of the station labels (`step idS b = idS`) -/

theorem step_idS (b : Bool) : step idS b = idS := by
  exact Tile.Construction.Passes.Lift.CopyFamily.identity_step b

theorem stL_eq (p : Parity) (b : Bool) (l : LL) : stL p b l = .inl (tag' p idS b idS l) := by
  change Sum.inl (tag' p idS b (step idS b) l) = _
  rw [step_idS]

theorem rtL_ne (p : Parity) (l : LR) (h : l ≠ .resetStart) : rtL p l = .inr (tagR p .D l) := by
  unfold rtL
  rw [if_neg h]

/-! ### The private block of a station, by sub-block -/

theorem prvOf_north (p : Parity) (b : Bool) (k : ℕ) (hk : k < northTop b) :
    prvOf p b (nStore p + k) = .northPath (unrank1 k (northShear b)) := by
  unfold prvOf
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem prvOf_return (p : Parity) (b : Bool) (k : ℕ) (hk : k < returnCount p b - 2) :
    prvOf p b (nStore p + northTop b + nTerm p + k) =
      .returnPath (unrank2 k (returnBridgeHole p b) (returnShearHole p b)) := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show nStore p + northTop b + nTerm p + k - nStore p - northTop b - nTerm p = k by omega]

theorem prvOf_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    prvOf p b (preBridge p b + 4 + k) = .shear (.northPath (northShear b)) k := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show preBridge p b + 4 + k - preBridge p b - 4 = k by omega]

theorem prvOf_shearR (p : Parity) (b : Bool) (k : ℕ) :
    prvOf p b (preBridge p b + 12 + k) = .shear (.returnPath (returnShearHole p b)) k := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show preBridge p b + 12 + k - preBridge p b - 12 = k by omega]

theorem good_north (p : Parity) (b : Bool) (n : ℕ) (hn : n < northTop b + 1) (hne : n ≠
  northShear b) :
    Good (stL p b (.northPath n)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.northPath n)))
  have hs := northShear_le b
  have hr : rank1 n (northShear b) < northTop b := rank1_lt n _ _ (by omega) hne hs
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change nStore p + rank1 n (northShear b) < prvSize p b
    omega
  · change prvOf p b (nStore p + rank1 n (northShear b)) = _
    rw [prvOf_north p b _ hr, unrank1_rank1 n _ hne]

theorem good_returnPath (p : Parity) (b : Bool) (n : ℕ) (hn : n < returnCount p b)
    (h1 : n ≠ returnBridgeHole p b) (h2 : n ≠ returnShearHole p b) : Good (stL p b (.returnPath
      n)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.returnPath n)))
  obtain ⟨hh1, hh2, -⟩ := holes_lt p b
  have hk := rank2_lt n (returnCount p b) _ _ hn h1 h2 hh1 hh2
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change nStore p + northTop b + nTerm p + rank2 n (returnBridgeHole p b) (returnShearHole p b) <
      prvSize p b
    omega
  · change prvOf p b (nStore p + northTop b + nTerm p +
      rank2 n (returnBridgeHole p b) (returnShearHole p b)) = _
    rw [prvOf_return p b _ hk, unrank2_rank2 n _ _ h1 h2 hh1]

theorem good_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    Good (stL p b (.shear (.northPath (northShear b)) k)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.shear (.northPath (northShear b)) k)))
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change preBridge p b + 4 + k < prvSize p b
    omega
  · change prvOf p b (preBridge p b + 4 + k) = _
    exact prvOf_shearN p b k hk

theorem good_shearR (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    Good (stL p b (.shear (.returnPath (returnShearHole p b)) k)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.shear (.returnPath (returnShearHole p b)) k)))
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change preBridge p b + 12 + k < prvSize p b
    omega
  · change prvOf p b (preBridge p b + 12 + k) = _
    exact prvOf_shearR p b k

theorem good_guideEdge (p : Parity) (b : Bool) (i : Fin 62) : Good (stL p b (.guide (.edge i)))
  := by
  rw [stL_eq]
  change Good (.inl (.rdr p idS (.guide (.edge i))))
  have hi := i.isLt
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  refine good_rdr p _ ?_ ?_
  · change lo0 p + 15 + i.val < rdrSize p
    omega
  · change rdrOf p (lo0 p + 15 + i.val) = _
    unfold rdrOf
    split_ifs with h1 h2
    · omega
    · omega
    · have hv : (lo0 p + 15 + i.val - lo0 p - 15) % 62 = i.val := by omega
      exact congrArg (fun j => LL.guide (GuidePort.edge j)) (Fin.ext hv)

/-! ### Round trips for the fixed constructor families -/

/-- A station reader is coded by its reader index. -/
private theorem good_reader_roundtrip
    (p : Parity) (b : Bool) (l t : LL)
    (ht : tag' p idS b idS l = .rdr p idS t)
    (hi : rdrIdx p t < rdrSize p)
    (hr : rdrOf p (rdrIdx p t) = t) :
    Good (stL p b l) := by
  rw [stL_eq, ht]
  exact good_rdr p t hi hr

/-- A station-private label is coded by its private index. -/
private theorem good_private_roundtrip
    (p : Parity) (b : Bool) (l : LL)
    (ht : tag' p idS b idS l = .prv p idS b l)
    (hi : prvIdx p b l < prvSize p b)
    (hr : prvOf p b (prvIdx p b l) = l) :
    Good (stL p b l) := by
  rw [stL_eq, ht]
  exact good_prv p b l hi hr

/-- The decoder reads either station-facing low label at its canonical slot. -/
private theorem good_low_index (p : Parity) (b next : Bool) (n : ℕ)
    (hi : loIdx p n < lo0 p)
    (hr : loOf p (loIdx p n) = n) :
    Good (stL p b (.lo next n)) := by
  refine good_reader_roundtrip p b _ (.lo false n) ?_ ?_ ?_
  · cases next <;> rfl
  · change loIdx p n < rdrSize p
    simp only [rdrSize]
    omega
  · change rdrOf p (loIdx p n) = .lo false n
    simp [rdrOf, hi, hr]

private theorem good_low_zero (p : Parity) (b next : Bool) :
    Good (stL p b (.lo next 0)) := by
  exact good_low_index p b next 0
    (by cases p <;> decide) (by cases p <;> rfl)

private theorem good_low_three (p : Parity) (b next : Bool) :
    Good (stL p b (.lo next 3)) := by
  exact good_low_index p b next 3
    (by cases p <;> decide) (by cases p <;> rfl)

private theorem good_low_even (b next : Bool) (n : ℕ) (hn : n < 4) :
    Good (stL .even b (.lo next n)) := by
  exact good_low_index .even b next n
    (by simpa [loIdx, lo0] using hn) (by rfl)

/-- Every fixed reader constructor round-trips through its generated slot. -/
private theorem good_fixedReader (p : Parity) (b : Bool) (i : Fin 15) :
    Good (stL p b (fixOf i.val)) := by
  have ht : tag' p idS b idS (fixOf i.val) = .rdr p idS (fixOf i.val) := by
    fin_cases i <;> rfl
  have hi : rdrIdx p (fixOf i.val) = lo0 p + i.val := by
    fin_cases i <;> rfl
  refine good_reader_roundtrip p b _ _ ht ?_ ?_
  · rw [hi]
    have h := i.isLt
    unfold rdrSize
    omega
  · rw [hi]
    have hn : ¬ (lo0 p + i.val < lo0 p) := by omega
    have hm := i.isLt
    simp only [rdrOf, if_neg hn, Nat.add_sub_cancel_left, if_pos hm]

/-- Only the odd parity has the additional store edge. -/
private theorem store_index_roundtrip (p : Parity) (e : StoreEdge)
    (he : p = .odd ∨ e ≠ .saSa2) :
    storeIdx p e < nStore p ∧
      storeOf p (storeIdx p e) = e := by
  cases p <;> cases e <;> simp_all [storeIdx, storeOf, nStore]

private theorem good_store_edge (p : Parity) (b : Bool)
    (e : StoreEdge) (he : p = .odd ∨ e ≠ .saSa2) :
    Good (stL p b (.store e)) := by
  obtain ⟨hi, hr⟩ := store_index_roundtrip p e he
  refine good_private_roundtrip p b (.store e) rfl ?_ ?_
  · change storeIdx p e < prvSize p b
    have hs : prvSize p b =
      nStore p + northTop b + nTerm p +
        (returnCount p b - 2) + 4 + 16 := rfl
    rw [hs]
    omega
  · change prvOf p b (storeIdx p e) = .store e
    simp [prvOf, hi, hr]

/-- The terminal labels occupy the block following the north path. -/
private theorem prvOf_term (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    prvOf p b (nStore p + northTop b + k) = termOf p k := by
  have h₁ : ¬ (nStore p + northTop b + k < nStore p) := by omega
  have h₂ : ¬ (nStore p + northTop b + k - nStore p < northTop b) := by omega
  have heq : nStore p + northTop b + k - nStore p -
      northTop b = k := by omega
  simp only [prvOf, if_neg h₁, if_neg h₂, heq, if_pos hk]

private theorem term_index (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p <;> cases b
  all_goals
    simp only [nTerm] at hk
    interval_cases k <;> rfl

private theorem good_term_slot (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    Good (stL p b (termOf p k)) := by
  have hi := term_index p b k hk
  have ht : tag' p idS b idS (termOf p k) =
      .prv p idS b (termOf p k) := by
    cases p with
    | even =>
        by_cases h : k < 2 <;> simp [termOf, h, tag']
    | odd => rfl
  refine good_private_roundtrip p b (termOf p k) ht ?_ ?_
  · rw [hi]
    have hs : prvSize p b =
      nStore p + northTop b + nTerm p +
        (returnCount p b - 2) + 4 + 16 := rfl
    rw [hs]
    omega
  · rw [hi]
    exact prvOf_term p b k hk

/-- The four bridge labels are the two slot indices and two bits. -/
private theorem good_bridge (p : Parity) (b : Bool)
    (k : Fin 2) (o : Bool) :
    Good (stL p b (.bridge k o)) := by
  refine good_private_roundtrip p b (.bridge k o) rfl ?_ ?_
  · change preBridge p b + 2 * k.val + bit o < prvSize p b
    have hk := k.isLt
    have ho : bit o ≤ 1 := by cases o <;> decide
    change preBridge p b + 2 * k.val + bit o <
      preBridge p b + 4 + 16
    omega
  · fin_cases k <;> cases o <;> cases p <;> cases b <;> rfl

private theorem good_return_zero (p : Parity) (b : Bool) :
    Good (stL p b (.returnPath 0)) := by
  obtain ⟨h₁, h₂, -⟩ := holes_lt p b
  have hpos : 0 < returnBridgeHole p b := by
    cases p <;> cases b <;> decide
  have hn : 0 < returnCount p b := by omega
  have hb : (0 : ℕ) ≠ returnBridgeHole p b := by omega
  have hs : (0 : ℕ) ≠ returnShearHole p b := by omega
  exact good_returnPath p b 0 hn hb hs

theorem good_reader (p : Parity) (b : Bool) :
    ∀ l ∈ readerLabs b, Good (stL p b l) := by
  intro l hl
  simp only [readerLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_low_three p b false
  · exact good_fixedReader p b 0
  · exact good_fixedReader p b 1
  · exact good_fixedReader p b 2
  · exact good_fixedReader p b 3
  · exact good_fixedReader p b 4
  · exact good_fixedReader p b 5
  · cases b
    · exact good_fixedReader p false 6
    · exact good_fixedReader p true 7
  · cases b
    · exact good_fixedReader p false 8
    · exact good_fixedReader p true 9
  · cases b
    · exact good_fixedReader p false 10
    · exact good_fixedReader p true 11

theorem good_storeAB (p : Parity) (b : Bool) :
    ∀ l ∈ ([.store .saSb, .store .sbSc] ++
      (if p = .odd then [.store .saSa2] else []) : List LL),
      Good (stL p b l) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact good_store_edge p b .saSb (Or.inr (by decide))
    · exact good_store_edge p b .sbSc (Or.inr (by decide))
  · cases p with
    | even => simp at h
    | odd =>
        have he : l = LL.store .saSa2 := by simpa using h
        subst l
        exact good_store_edge .odd b .saSa2 (Or.inl rfl)

theorem good_term (p : Parity) (b : Bool) :
    ∀ l ∈ ((if p = .odd then
      (List.range 5).map (fun n => LL.oddRepair n)
      else [.evenJog 0, .evenJog 1, .evenDrop 0, .evenDrop 1]) : List LL),
      Good (stL p b l) := by
  cases p with
  | even =>
      intro l hl
      change l ∈ ([.evenJog 0, .evenJog 1,
        .evenDrop 0, .evenDrop 1] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · simpa [termOf, fin2] using good_term_slot .even b 0 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 1 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 2 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 3 (by decide)
  | odd =>
      intro l hl
      change l ∈ (List.range 5).map (fun n => LL.oddRepair n) at hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hk' : k < nTerm .odd := by
        simpa [nTerm] using (List.mem_range.mp hk)
      simpa [termOf] using good_term_slot .odd b k hk'

theorem good_storeC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.returnPath 0, .bridge 0 false,
      .bridge 0 true] : List LL), Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_return_zero p b
  · exact good_bridge p b 0 false
  · exact good_bridge p b 0 true

theorem good_returnC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.bridge 1 false, .bridge 1 true,
      .lo true 0] : List LL), Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_bridge p b 1 false
  · exact good_bridge p b 1 true
  · exact good_low_zero p b true

theorem good_lo (p : Parity) (b : Bool) :
    ∀ l ∈ loLabs p, Good (stL p b l) := by
  cases p with
  | even =>
      intro l hl
      change l ∈ ([.lo true 0, .lo true 1, .lo true 2,
        .guide .entrance] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact good_low_zero .even b true
      · exact good_low_even b true 1 (by decide)
      · exact good_low_even b true 2 (by decide)
      · exact good_fixedReader .even b 12
  | odd =>
      intro l hl
      change l ∈ ([.lo true 0, .guide .entrance] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact good_low_zero .odd b true
      · exact good_fixedReader .odd b 12

theorem good_guideC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.guide .entrance, .guide .fork] : List LL),
      Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact good_fixedReader p b 12
  · exact good_fixedReader p b 13

theorem good_fork (p : Parity) (b : Bool) :
    ∀ l ∈ forkLabs, Good (stL p b l) := by
  intro l hl
  simp only [forkLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_fixedReader p b 13
  · exact good_low_three p b true
  · exact good_fixedReader p b 14

/-! ### Every station label -/

theorem good_store (p : Parity) (b : Bool) (l : LL) (hl : l ∈ storeLabs p b) : Good (stL p b l)
  := by
  unfold storeLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact good_storeAB p b l hl
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hn1, hn2⟩ := List.mem_filter.mp hn
        have hb : (n != northShear b) = true := hn2
        exact good_north p b n (List.mem_range.mp hn1) (bne_iff_ne.mp hb)
    · exact good_term p b l hl
  · exact good_storeC p b l hl

theorem good_return (p : Parity) (b : Bool) (l : LL) (hl : l ∈ returnLabs p b) : Good (stL p b
  l) := by
  unfold returnLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hn1, hn2⟩ := List.mem_filter.mp hn
    have hb : (n != returnBridgeHole p b && n != returnShearHole p b) = true := hn2
    rw [Bool.and_eq_true] at hb
    exact good_returnPath p b n (List.mem_range.mp hn1) (bne_iff_ne.mp hb.1) (bne_iff_ne.mp hb.2)
  · exact good_returnC p b l hl

theorem good_guide (p : Parity) (b : Bool) (l : LL) (hl : l ∈ guideLabs) : Good (stL p b l) := by
  unfold guideLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_guideC p b l hl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    exact good_guideEdge p b i

theorem mem_shearOfL {g l : LL} (h : l ∈ Tile.Construction.Passes.Fup.G4CensusShear.shearOf g) :
    ∃ k, k < 8 ∧ l = LL.shear g k := by
  unfold Tile.Construction.Passes.Fup.G4CensusShear.shearOf at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, List.mem_range.mp hk, rfl⟩

theorem good_shear (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationShearLabs p b) :
    Good (stL p b l) := by
  unfold stationShearLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfL hl
    exact good_shearN p b k hk
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfL hl
    exact good_shearR p b k hk

/-- **Every label of station `(p, b)` has its code, and the code decodes to it.** -/
theorem good_station (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationAllLabs p b) :
    Good (stL p b l) := by
  unfold stationAllLabs stationLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · rcases List.mem_append.mp hl with hl | hl
            · exact good_reader p b l hl
            · exact good_store p b l hl
          · exact good_return p b l hl
        · exact good_lo p b l hl
      · exact good_guide p b l hl
    · exact good_fork p b l hl
  · exact good_shear p b l hl

/-! ### Every route label -/

theorem not_mem_one {i a : ℕ} (h : i ∉ [a]) : i ≠ a := by
  intro e
  apply h
  rw [e]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem not_mem_two {i a b : ℕ} (h : i ∉ [a, b]) : i ≠ a ∧ i ≠ b := by
  refine ⟨fun e => h ?_, fun e => h ?_⟩
  · rw [e]
    exact List.mem_cons.mpr (Or.inl rfl)
  · rw [e]
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

theorem mem_not_one {i a : ℕ} (h : i ≠ a) : i ∉ [a] := by
  intro hm
  rcases List.mem_cons.mp hm with e | hm
  · exact h e
  · exact absurd hm (by simp)

theorem mem_not_two {i a b : ℕ} (h1 : i ≠ a) (h2 : i ≠ b) : i ∉ [a, b] := by
  intro hm
  rcases List.mem_cons.mp hm with e | hm
  · exact h1 e
  · exact mem_not_one h2 hm

theorem of_rangeBut {n : ℕ} {holes : List ℕ} {i : ℕ} (h : i ∈ rangeBut n holes) :
    i < n ∧ i ∉ holes := by
  unfold rangeBut at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  refine ⟨List.mem_range.mp h1, fun hm => ?_⟩
  have h3 : holes.contains i = true := by simpa using hm
  have h4 : (!holes.contains i) = true := h2
  rw [h3] at h4
  exact absurd h4 (by decide)

theorem rangeBut_mem {n : ℕ} {holes : List ℕ} {i : ℕ} (hi : i < n) (hh : i ∉ holes) :
    i ∈ rangeBut n holes := by
  unfold rangeBut
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
  show (!holes.contains i) = true
  cases hc : holes.contains i
  · rfl
  · exact absurd (by simpa using hc) hh

theorem mem_shearOfR {g l : LR} (h : l ∈ Tile.Construction.Passes.Fup.G4CensusRoute.shearOf g) :
    ∃ k, k < 8 ∧ l = LR.shear g k := by
  unfold Tile.Construction.Passes.Fup.G4CensusRoute.shearOf at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, List.mem_range.mp hk, rfl⟩

/-- A route label other than the reset start: its code is `routeIdx`, decoded by `routeOf`. -/
theorem good_rt (p : Parity) (l : LR) (hne : l ≠ .resetStart) (i : ℕ) (hi : routeIdx l = i)
    (h1 : i < 224) (h2 : routeOf i = l) : Good (rtL p l) := by
  rw [rtL_ne p l hne]
  subst hi
  exact good_route p l h1 h2

theorem good_tailEdge (p : Parity) (i : ℕ) (hi : i < 12) : Good (rtL p (.tailEdge i)) :=
  good_rt p (.tailEdge i) (by intro h; cases h) i rfl (by omega)
    (routeOf_tail i hi)

theorem good_westEdge (p : Parity) (i : ℕ) (hi : i < 29) : Good (rtL p (.westEdge i)) :=
  good_rt p (.westEdge i) (by intro h; cases h) (12 + i) rfl (by omega)
    (by rw [routeOf_west (12 + i) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_lowerEdge (p : Parity) (f : Bool) (i : ℕ) (hi : i < 46) (h10 : i ≠ 10) (h35 : i ≠ 35) :
    Good (rtL p (.lowerEdge f i)) := by
  have hb := rank2_lt i 46 10 35 hi h10 h35 (by decide) (by decide)
  have hu := unrank2_rank2 i 10 35 h10 h35 (by decide)
  cases f
  · exact good_rt p (.lowerEdge false i) (by intro h; cases h) (85 + rank2 i 10 35) rfl (by omega)
      (by rw [routeOf_lowerF (85 + rank2 i 10 35) (by omega) (by omega),
        Nat.add_sub_cancel_left, hu])
  · exact good_rt p (.lowerEdge true i) (by intro h; cases h) (41 + rank2 i 10 35) rfl (by omega)
      (by rw [routeOf_lowerT (41 + rank2 i 10 35) (by omega) (by omega),
        Nat.add_sub_cancel_left, hu])

theorem good_headEdge (p : Parity) (i : ℕ) (hi : i < 50) (h11 : i ≠ 11) : Good (rtL p (.headEdge
  i)) := by
  have hb := rank1_lt i 11 49 (by omega) h11 (by decide)
  have hu := unrank1_rank1 i 11 h11
  exact good_rt p (.headEdge i) (by intro h; cases h) (129 + rank1 i 11) rfl (by omega)
    (by rw [routeOf_head (129 + rank1 i 11) (by omega) (by omega), Nat.add_sub_cancel_left, hu])

theorem good_shearLower (p : Parity) (f : Bool) (h : ℕ) (hh : h = 10 ∨ h = 35) (k : ℕ) (hk : k <
  8) :
    Good (rtL p (.shear (.lowerEdge f h) k)) := by
  rcases hh with rfl | rfl <;> cases f
  · exact good_rt p (.shear (.lowerEdge false 10) k) (by intro h; cases h) (194 + k) rfl (by omega)
      (by rw [routeOf_shLF10 (194 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge true 10) k) (by intro h; cases h) (178 + k) rfl (by omega)
      (by rw [routeOf_shLT10 (178 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge false 35) k) (by intro h; cases h) (202 + k) rfl (by omega)
      (by rw [routeOf_shLF35 (202 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge true 35) k) (by intro h; cases h) (186 + k) rfl (by omega)
      (by rw [routeOf_shLT35 (186 + k) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_shearHead (p : Parity) (k : ℕ) (hk : k < 8) : Good (rtL p (.shear (.headEdge 11) k)) :=
  good_rt p (.shear (.headEdge 11) k) (by intro h; cases h) (210 + k) rfl (by omega)
    (by rw [routeOf_shH (210 + k) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_tailC (p : Parity) :
    ∀ l ∈ ([.resetStart, .tailFork, .lowerStart true, .upperStart] : List LR), Good (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · change Good (stL p false (fixOf 14))
    exact good_fixedReader p false 14
  · exact good_rt p .tailFork (by intro h; cases h) 220 rfl (by omega) (routeOf_220 220 rfl)
  · exact good_rt p (.lowerStart true) (by intro h; cases h) 218 rfl (by omega) (routeOf_218 218
    rfl)
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)

theorem good_lowerC (p : Parity) (f : Bool) : ∀ l ∈ ([.lowerStart f, .westIn] : List LR), Good
  (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · cases f
    · exact good_rt p (.lowerStart false) (by intro h; cases h) 219 rfl (by omega) (routeOf_219
      219 rfl)
    · exact good_rt p (.lowerStart true) (by intro h; cases h) 218 rfl (by omega) (routeOf_218
      218 rfl)
  · exact good_rt p .westIn (by intro h; cases h) 223 rfl (by omega) (routeOf_westIn 223 (by omega))

theorem good_westC (p : Parity) :
    ∀ l ∈ ([.westIn, .westArrive, .lowerStart false, .upperStart] : List LR), Good (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact good_rt p .westIn (by intro h; cases h) 223 rfl (by omega) (routeOf_westIn 223 (by omega))
  · exact good_rt p .westArrive (by intro h; cases h) 222 rfl (by omega) (routeOf_222 222 rfl)
  · exact good_rt p (.lowerStart false) (by intro h; cases h) 219 rfl (by omega) (routeOf_219
    219 rfl)
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)

theorem good_headC (p : Parity) :
    ∀ l ∈ ([.upperStart, .launch] : List LR), l ≠ .launch → Good (rtL p l) := by
  intro l hl hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)
  · exact False.elim (hne rfl)

theorem good_tail (p : Parity) (l : LR) (hl : l ∈ tailLabs) : Good (rtL p l) := by
  unfold tailLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_tailC p l hl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact good_tailEdge p i (List.mem_range.mp hi)

theorem good_lower (p : Parity) (f : Bool) (l : LR) (hl : l ∈ lowerLabs f) : Good (rtL p l) := by
  unfold lowerLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact good_lowerC p f l hl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hi1, hi2⟩ := of_rangeBut hi
        obtain ⟨h10, h35⟩ := not_mem_two hi2
        exact good_lowerEdge p f i hi1 h10 h35
    · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
      exact good_shearLower p f 10 (Or.inl rfl) k hk
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
    exact good_shearLower p f 35 (Or.inr rfl) k hk

theorem good_west (p : Parity) (l : LR) (hl : l ∈ westLabs) : Good (rtL p l) := by
  unfold westLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_westC p l hl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact good_westEdge p i (List.mem_range.mp hi)

theorem good_head (p : Parity) (l : LR) (hl : l ∈ headLabs) (hn : l ≠ .launch) : Good (rtL p l)
  := by
  unfold headLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact good_headC p l hl hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hi1, hi2⟩ := of_rangeBut hi
      exact good_headEdge p i hi1 (not_mem_one hi2)
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
    exact good_shearHead p k hk

/-- **Every route label but the launch has its code, and the code decodes to it.** -/
theorem good_routeAll (p : Parity) (l : LR) (hl : l ∈ routeLabs) (hn : l ≠ .launch) :
    Good (rtL p l) := by
  unfold routeLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact good_tail p l hl
        · exact good_lower p true l hl
      · exact good_west p l hl
    · exact good_lower p false l hl
  · exact good_head p l hl hn

/-- **The left inverse on the census labels of parity `p`.** -/
theorem good_flabsP (p : Parity) (x : FLab) (hx : x ∈ flabsP p) (hlx : isLaunch x = false) :
  Good x := by
  unfold flabsP at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact good_station p false l hl
    · obtain ⟨hx, -⟩ := List.mem_filter.mp hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact good_station p true l hl
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    refine good_routeAll p l hl ?_
    rintro rfl
    cases p <;> exact absurd hlx (by decide)

/-! ## Step 3: every code is used, with the witness from the census sublists -/

/-! ### Paths into the census lists -/

theorem mem_sAll_reader (p : Parity) (b : Bool) {l : LL} (h : l ∈ readerLabs b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))))

theorem mem_sAll_store (p : Parity) (b : Bool) {l : LL} (h : l ∈ storeLabs p b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))))

theorem mem_sAll_return (p : Parity) (b : Bool) {l : LL} (h : l ∈ returnLabs p b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_right _ h))))

theorem mem_sAll_lo (p : Parity) (b : Bool) {l : LL} (h : l ∈ loLabs p) : l ∈ stationAllLabs p b
  := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

theorem mem_sAll_guide (p : Parity) (b : Bool) {l : LL} (h : l ∈ guideLabs) : l ∈ stationAllLabs
  p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_sAll_fork (p : Parity) (b : Bool) {l : LL} (h : l ∈ forkLabs) : l ∈ stationAllLabs p
  b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    LL.shear (.northPath (northShear b)) k ∈ stationAllLabs p b := by
  unfold stationAllLabs stationShearLabs Tile.Construction.Passes.Fup.G4CensusShear.shearOf
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr
    hk, rfl⟩))

theorem mem_shearR (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    LL.shear (.returnPath (returnShearHole p b)) k ∈ stationAllLabs p b := by
  unfold stationAllLabs stationShearLabs Tile.Construction.Passes.Fup.G4CensusShear.shearOf
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,
    List.mem_range.mpr hk, rfl⟩))

theorem mem_guideEdge (p : Parity) (b : Bool) (i : Fin 62) : LL.guide (.edge i) ∈ stationAllLabs
  p b := by
  apply mem_sAll_guide
  unfold guideLabs
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem mem_rL_tail {l : LR} (h : l ∈ tailLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

theorem mem_rL_lower (f : Bool) {l : LR} (h : l ∈ lowerLabs f) : l ∈ routeLabs := by
  unfold routeLabs
  cases f
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

theorem mem_rL_west {l : LR} (h : l ∈ westLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_rL_head {l : LR} (h : l ∈ headLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_right _ h

/-! ### Witnesses -/

/-- A reader-type label of the block: station `0`'s local label `l` tags to it. -/
theorem rdr_in (p : Parity) (l l' : LL) (hl : l ∈ stationAllLabs p false)
    (ht : tag' p idS false idS l = .rdr p idS l') : (.inl (.rdr p idS l') : FLab) ∈ flabsP p := by
  have h := mem_flabsP_A p l hl
  rw [stL_eq, ht] at h
  exact h

/-- A bit-dependent reader label: station `1`'s local label `l` tags to it. -/
theorem rdr_in1 (p : Parity) (l l' : LL) (hl : l ∈ stationAllLabs p true)
    (ht : tag' p idS true idS l = .rdr p idS l') (hb : bitDep (.inl (.rdr p idS l') : FLab) =
      true) :
    (.inl (.rdr p idS l') : FLab) ∈ flabsP p := by
  have hb' : bitDep (stL p true l) = true := by
    rw [stL_eq, ht]
    exact hb
  have h := mem_flabsP_B p l hl hb'
  rw [stL_eq, ht] at h
  exact h

/-- A private label of station `b`. -/
theorem prv_in (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationAllLabs p b)
    (ht : tag' p idS b idS l = .prv p idS b l) : (.inl (.prv p idS b l) : FLab) ∈ flabsP p := by
  cases b
  · have h := mem_flabsP_A p l hl
    rw [stL_eq, ht] at h
    exact h
  · have hb : bitDep (stL p true l) = true := by
      rw [stL_eq, ht]
      try rfl
    have h := mem_flabsP_B p l hl hb
    rw [stL_eq, ht] at h
    exact h

/-- A route label other than the reset start. -/
theorem rt_in (p : Parity) (l : LR) (hl : l ∈ routeLabs) (hne : l ≠ .resetStart) :
    (.inr (p, .D, l) : FLab) ∈ flabsP p := by
  have h := mem_flabsP_C p l hl
  rw [rtL_ne p l hne] at h
  exact h

/-! ### The reader block -/

theorem lo_mem (p : Parity) (r : ℕ) (h : r < lo0 p) :
    (.inl (.rdr p idS (.lo false (loOf p r))) : FLab) ∈ flabsP p := by
  cases p
  · have h' : r < 4 := h
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · exact rdr_in .even (.lo true 0) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 1) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 2) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 3) _ (mem_sAll_fork .even false (by decide)) rfl
  · have h' : r < 2 := h
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact rdr_in .odd (.lo true 0) _ (mem_sAll_lo .odd false (by decide)) rfl
    · exact rdr_in .odd (.lo true 3) _ (mem_sAll_fork .odd false (by decide)) rfl

theorem fix_mem (p : Parity) : ∀ k, k < 15 → (.inl (.rdr p idS (fixOf k)) : FLab) ∈ flabsP p
  | 0, _ => rdr_in p (.ln 0) _ (mem_sAll_reader p false (by decide)) rfl
  | 1, _ => rdr_in p (.ln 1) _ (mem_sAll_reader p false (by decide)) rfl
  | 2, _ => rdr_in p .bi _ (mem_sAll_reader p false (by decide)) rfl
  | 3, _ => rdr_in p .cp _ (mem_sAll_reader p false (by decide)) rfl
  | 4, _ => rdr_in p (.branch false) _ (mem_sAll_reader p false (by decide)) rfl
  | 5, _ => rdr_in p (.branch true) _ (mem_sAll_reader p false (by decide)) rfl
  | 6, _ => rdr_in p (.q false) _ (mem_sAll_reader p false (by decide)) rfl
  | 7, _ => rdr_in1 p (.q true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 8, _ => rdr_in p (.d false) _ (mem_sAll_reader p false (by decide)) rfl
  | 9, _ => rdr_in1 p (.d true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 10, _ => rdr_in p (.sa false) _ (mem_sAll_reader p false (by decide)) rfl
  | 11, _ => rdr_in1 p (.sa true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 12, _ => rdr_in p (.guide .entrance) _
      (mem_sAll_guide p false (by unfold guideLabs; exact List.mem_append_left _ (by decide))) rfl
  | 13, _ => rdr_in p (.guide .fork) _ (mem_sAll_fork p false (by decide)) rfl
  | 14, _ => rdr_in p .reset _ (mem_sAll_fork p false (by decide)) rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_mem (p : Parity) (r : ℕ) (hr : r < rdrSize p) :
    (.inl (.rdr p idS (rdrOf p r)) : FLab) ∈ flabsP p := by
  clear hr
  unfold rdrOf
  split_ifs with h1 h2
  · exact lo_mem p r h1
  · exact fix_mem p (r - lo0 p) h2
  · exact rdr_in p (.guide (.edge ⟨(r - lo0 p - 15) % 62, Nat.mod_lt _ (by decide)⟩)) _
      (mem_guideEdge p false _) rfl

/-! ### The private block of a station -/

theorem store_mem (p : Parity) (b : Bool) (r : ℕ) (hr : r < nStore p) :
    LL.store (storeOf p r) ∈ storeLabs p b := by
  unfold storeLabs
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))

theorem north_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < northTop b) :
    LL.northPath (unrank1 k (northShear b)) ∈ storeLabs p b := by
  have h1 := unrank1_le k (northShear b) (northTop b) hk (northShear_le b)
  have h2 := unrank1_ne k (northShear b)
  unfold storeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨unrank1 k (northShear b),
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), bne_iff_ne.mpr h2⟩, rfl⟩)))

theorem term_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) : termOf p k ∈ storeLabs p b
  := by
  unfold storeLabs
  cases p
  · have h : k < 4 := hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))
  · have h : k < 5 := hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl |
      rfl <;>
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))

theorem term_tag (p : Parity) (b : Bool) (k : ℕ) :
    tag' p idS b idS (termOf p k) = .prv p idS b (termOf p k) := by
  cases p
  · change tag' .even idS b idS (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k -
    2))) =
      .prv .even idS b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2)))
    split_ifs <;> rfl
  · rfl

theorem return_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < returnCount p b - 2) :
    LL.returnPath (unrank2 k (returnBridgeHole p b) (returnShearHole p b)) ∈ returnLabs p b := by
  obtain ⟨hh1, -, -⟩ := holes_lt p b
  have h1 := unrank2_lt k (returnCount p b) (returnBridgeHole p b) (returnShearHole p b) hk
  have h2 := unrank2_ne1 k (returnBridgeHole p b) (returnShearHole p b) hh1
  have h3 := unrank2_ne2 k (returnBridgeHole p b) (returnShearHole p b)
  unfold returnLabs
  refine List.mem_append_left _ (List.mem_map.mpr ⟨unrank2 k (returnBridgeHole p b)
    (returnShearHole p b),
    List.mem_filter.mpr ⟨List.mem_range.mpr h1, ?_⟩, rfl⟩)
  show (unrank2 k (returnBridgeHole p b) (returnShearHole p b) != returnBridgeHole p b &&
    unrank2 k (returnBridgeHole p b) (returnShearHole p b) != returnShearHole p b) = true
  rw [bne_iff_ne.mpr h2, bne_iff_ne.mpr h3]
  try rfl

theorem bridge_mem (p : Parity) (b : Bool) (x : ℕ) (hx : x < 4) :
    LL.bridge (fin2 (x / 2)) (decide (x % 2 = 1)) ∈ stationAllLabs p b := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
  · exact mem_sAll_store p b (by unfold storeLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_store p b (by unfold storeLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_return p b (by unfold returnLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_return p b (by unfold returnLabs; exact List.mem_append_right _ (by decide))

theorem prv_mem (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    (.inl (.prv p idS b (prvOf p b r)) : FLab) ∈ flabsP p := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact prv_in p b _ (mem_sAll_store p b (store_mem p b r h1)) rfl
  · exact prv_in p b _ (mem_sAll_store p b (north_mem p b _ h2)) rfl
  · exact prv_in p b _ (mem_sAll_store p b (term_mem p b _ h3)) (term_tag p b _)
  · exact prv_in p b _ (mem_sAll_return p b (return_mem p b _ (by omega))) rfl
  · exact prv_in p b _ (bridge_mem p b _ h5) rfl
  · exact prv_in p b _ (mem_shearN p b _ h6) rfl
  · exact prv_in p b _ (mem_shearR p b _ (by omega)) rfl

/-! ### The route block -/

theorem mem_tailFix {l : LR} (h : l ∈ ([.resetStart, .tailFork, .lowerStart true, .upperStart] :
  List LR)) :
    l ∈ routeLabs :=
  mem_rL_tail (by unfold tailLabs; exact List.mem_append_left _ h)

theorem mem_westFix {l : LR} (h : l ∈ ([.westIn, .westArrive, .lowerStart false, .upperStart] :
  List LR)) :
    l ∈ routeLabs :=
  mem_rL_west (by unfold westLabs; exact List.mem_append_left _ h)

theorem mem_tailEdge (i : ℕ) (hi : i < 12) : LR.tailEdge i ∈ routeLabs :=
  mem_rL_tail (by
    unfold tailLabs
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_westEdge (i : ℕ) (hi : i < 29) : LR.westEdge i ∈ routeLabs :=
  mem_rL_west (by
    unfold westLabs
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_lowerEdge (f : Bool) (i : ℕ) (hi : i < 46) (h10 : i ≠ 10) (h35 : i ≠ 35) :
    LR.lowerEdge f i ∈ routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, rangeBut_mem hi (mem_not_two h10 h35), rfl⟩))))

theorem mem_headEdge (i : ℕ) (hi : i < 50) (h11 : i ≠ 11) : LR.headEdge i ∈ routeLabs :=
  mem_rL_head (by
    unfold headLabs
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, rangeBut_mem hi (mem_not_one h11), rfl⟩)))

theorem mem_shearLower10 (f : Bool) (k : ℕ) (hk : k < 8) : LR.shear (.lowerEdge f 10) k ∈
  routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem mem_shearLower35 (f : Bool) (k : ℕ) (hk : k < 8) : LR.shear (.lowerEdge f 35) k ∈
  routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem mem_shearHead (k : ℕ) (hk : k < 8) : LR.shear (.headEdge 11) k ∈ routeLabs :=
  mem_rL_head (by
    unfold headLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem route_mem (p : Parity) (r : ℕ) (hr : r < 224) : (.inr (p, .D, routeOf r) : FLab) ∈
  flabsP p := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    exact rt_in p _ (mem_tailEdge r (by omega)) (by intro h; cases h)
  · rw [routeOf_west r h1 h2]
    exact rt_in p _ (mem_westEdge (r - 12) (by omega)) (by intro h; cases h)
  · rw [routeOf_lowerT r h1 h2]
    exact rt_in p _ (mem_lowerEdge true _ (unrank2_lt (r - 41) 46 10 35 (by omega))
      (unrank2_ne1 _ 10 35 (by decide)) (unrank2_ne2 _ 10 35)) (by intro h; cases h)
  · rw [routeOf_lowerF r h1 h2]
    exact rt_in p _ (mem_lowerEdge false _ (unrank2_lt (r - 85) 46 10 35 (by omega))
      (unrank2_ne1 _ 10 35 (by decide)) (unrank2_ne2 _ 10 35)) (by intro h; cases h)
  · rw [routeOf_head r h1 h2]
    exact rt_in p _ (mem_headEdge _ (Nat.lt_succ_of_le (unrank1_le (r - 129) 11 49 (by omega)
      (by decide)))
      (unrank1_ne _ 11)) (by intro h; cases h)
  · rw [routeOf_shLT10 r h1 h2]
    exact rt_in p _ (mem_shearLower10 true _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLT35 r h1 h2]
    exact rt_in p _ (mem_shearLower35 true _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLF10 r h1 h2]
    exact rt_in p _ (mem_shearLower10 false _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLF35 r h1 h2]
    exact rt_in p _ (mem_shearLower35 false _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shH r h1 h2]
    exact rt_in p _ (mem_shearHead _ (by omega)) (by intro h; cases h)
  · rw [routeOf_218 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_219 r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)
  · rw [routeOf_220 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_221 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_222 r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)
  · rw [routeOf_westIn r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)

theorem routeOf_ne_launch (r : ℕ) : routeOf r ≠ .launch := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    intro he
    cases he
  · rw [routeOf_west r h1 h2]
    intro he
    cases he
  · rw [routeOf_lowerT r h1 h2]
    intro he
    cases he
  · rw [routeOf_lowerF r h1 h2]
    intro he
    cases he
  · rw [routeOf_head r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLT10 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLT35 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLF10 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLF35 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shH r h1 h2]
    intro he
    cases he
  · rw [routeOf_218 r h]
    intro he
    cases he
  · rw [routeOf_219 r h]
    intro he
    cases he
  · rw [routeOf_220 r h]
    intro he
    cases he
  · rw [routeOf_221 r h]
    intro he
    cases he
  · rw [routeOf_222 r h]
    intro he
    cases he
  · rw [routeOf_westIn r h]
    intro he
    cases he

theorem isLaunch_inr (p : Parity) (k : RouteKey) (l : LR) (h : l ≠ .launch) :
    isLaunch (.inr (p, k, l)) = false := by
  cases l <;> first | rfl | exact absurd rfl h

/-- **Every slot of a parity block is a census label, not a launch.** -/
theorem decP_mem (p : Parity) (r : ℕ) (hr : r < sizeP p) :
    decP p r ∈ flabsP p ∧ isLaunch (decP p r) = false := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · exact ⟨rdr_mem p r h1, rfl⟩
  · exact ⟨prv_mem p false _ (by omega), rfl⟩
  · exact ⟨prv_mem p true _ (by omega), rfl⟩
  · exact ⟨route_mem p _ (by omega), isLaunch_inr p .D _ (routeOf_ne_launch _)⟩

/-! ## The codec theorems -/

/-- **The codec is injective on the pass-`0` labels**, with codes below `876`. -/
theorem enc0_spec (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    enc0 x < 876 ∧ dec0 (enc0 x) = x := by
  rcases List.mem_append.mp ((templates0_census x).mp hx) with h | h
  · exact good_flabsP .even x h hl
  · exact good_flabsP .odd x h hl

/-- **Every `n < 876` is the code of a pass-`0` label.** -/
theorem dec0_spec (n : ℕ) (hn : n < 876) :
    OccF (dec0 n) templates0 ∧ isLaunch (dec0 n) = false ∧ enc0 (dec0 n) = n := by
  have hm : dec0 n ∈ flabsP .even ++ flabsP .odd ∧ isLaunch (dec0 n) = false := by
    unfold dec0
    split_ifs with h
    · obtain ⟨h1, h2⟩ := decP_mem .even n h
      exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := decP_mem .odd (n - 433) (by change n - 433 < 443; omega)
      exact ⟨List.mem_append_right _ h1, h2⟩
  exact ⟨(templates0_census _).mpr hm.1, hm.2, enc0_dec0 n hn⟩

/-! ## The codec on `FupLab` -/

def parityBit : Parity → ℕ
  | .even => 0
  | .odd => 1

/-- **The code of a FUP label**: pass `j`'s labels at `876 j`, FAN's launches at `7884 + p`,
FAN's `ln 0`
(G4-b) at `7886 + p`. -/
def enc : FupLab → ℕ
  | .pass j l => 876 * j.val + enc0 l
  | .fan p => 7884 + parityBit p
  | .fanLn p => 7886 + parityBit p

/-- **The FUP label of a code.** -/
def dec (c : ℕ) : FupLab :=
  if h : c < 7884 then .pass ⟨c / 876, by omega⟩ (dec0 (c % 876))
  else if c < 7886 then .fan (if c = 7884 then .even else .odd)
  else .fanLn (if c = 7886 then .even else .odd)

theorem enc_pass_lt (j : Fin 9) (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    enc (.pass j x) < 7884 := by
  have he := (enc0_spec x hx hl).1
  have hj := j.isLt
  change 876 * j.val + enc0 x < 7884
  omega

theorem dec_enc_pass (j : Fin 9) (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    dec (enc (.pass j x)) = .pass j x := by
  have he := (enc0_spec x hx hl).1
  have hj := j.isLt
  have hlt : 876 * j.val + enc0 x < 7884 := by omega
  have h1 : (876 * j.val + enc0 x) / 876 = j.val := by omega
  have h2 : (876 * j.val + enc0 x) % 876 = enc0 x := by omega
  change dec (876 * j.val + enc0 x) = _
  unfold dec
  rw [dif_pos hlt]
  congr 1
  · exact Fin.ext h1
  · rw [h2]
    exact (enc0_spec x hx hl).2

theorem dec_enc_fan (p : Parity) : dec (enc (.fan p)) = .fan p := by
  cases p <;> decide

/-- **G4-b: the codes of FAN's launch tile** (the literal rows `7884`/`7885` read `⟨0, 4537, 0,
0, 4575, 0⟩`
and `⟨0, 4556, 0, 0, 4612, 0⟩` in the old numbering). -/
theorem fanRowT_enc (p : Parity) :
    (fanRowT p).map (Option.map enc) =
      [none, some (7886 + parityBit p), none, none, some (7884 + parityBit p), none] :=
  rfl

/-- The four FAN codes are distinct and above the pass codes. -/
theorem enc_fan_lt (p : Parity) : 7884 ≤ enc (.fan p) ∧ enc (.fan p) < 7886 ∧
    7886 ≤ enc (.fanLn p) ∧ enc (.fanLn p) < 7888 := by
  cases p <;> decide

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

/-! ## Diagnostics (the LU inputs, the labels a launch hands over to) -/


end Tile.Construction.Passes.Fup.G4Codec
