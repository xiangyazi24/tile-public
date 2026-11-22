/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Rows
public import Tile.Construction.Passes.Fup.IdentityTiles
import all Tile.Construction.Passes.Fup.G4Rows
import all Tile.Construction.Passes.Fup.IdentityTiles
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
# G4 step 2: where launches and LU inputs sit, and the row shift in the consumers' form

`Tile.Construction.Passes.Fup.G4Rows.bucketG_shift` shifts a bucket along the passes unless a
pass-`0` launch face hands the code over. The two designed exceptions of
`PassDriverFupRowShift.rowShift_census` come from where the two special labels sit in the templates:

* a **launch** label sits only on the `zp` face (face `5`) of the head's last tile, templates `432`
  (even) and `875` (odd) (`launch_face`);
* an **LU input** (`luLab q`, `rdr q idS (lo false 3)`) sits on a `zm` face (face `4`) only at the
  LU tile, templates `0` and `433` (`lu_face`).

Both are read from the pieces, one parameter-free piece at a time: `checkIdx Q k piece` checks every
tile of the piece with its template index `k + m` (`ck_*`, six pieces: station `0`, station `1`'s
bit-dependent tiles and the route, per parity), and `checkIdx_append` joins them by the piece
lengths (`Tile.Construction.Passes.Fup.G4Length`), so `templates0` is never evaluated as a whole.

`rowShiftG_census` is `PassDriverFupRowShift.rowShift_census` on the encoded stock (face index `i`,
receivers `recvG`): for `j ≤ 7`, or `j ≤ 8` off the head's last tile, every face of a pass-`0` row
keeps its receivers shifted by `876 j`, except the LU tile's `zm` face (`launchZmB`).  Plain file,
not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Parity)
open Tile.Construction.Passes.Fup.TemplateTables (FLab)
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)
open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)
open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even
    stationL_length_odd
  stationBitDep_length_even stationBitDep_length_odd routeTiles_length)
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base
    bucketG
  bucketG_shift getD_of_lt tlab_occ enc0_lu_lt dec0_lu)

/-! ## The template tiles, piece by piece -/

/-- The tiles of the pass-`0` templates of parity `p`, in template order. -/
def tilesP (p : Parity) : List (PhysicalTile 3 FLab) :=
  (stationTiles p false ++ (stationTiles p true).filter tileBitDep) ++ routeTiles p

/-- All template tiles: parity `e`, then `o`. -/
def allT : List (PhysicalTile 3 FLab) := tilesP .even ++ tilesP .odd

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

/-! ## A check with template indices -/

/-- `P (k + m) t` for the `m`-th tile `t` of a piece starting at template index `k`. -/
def checkIdx (P : ℕ → PhysicalTile 3 FLab → Bool) : ℕ → List (PhysicalTile 3 FLab) → Bool
  | _, [] => true
  | k, t :: ts => P k t && checkIdx P (k + 1) ts

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

/-! ## The face check -/

/-- An LU input label (either parity). -/
def isLU (x : FLab) : Bool := decide (x = luLab .even) || decide (x = luLab .odd)

theorem isLU_lu (q : Parity) : isLU (luLab q) = true := by
  cases q <;> decide +kernel

/-- A launch label only on face `5` of template `432` or `875`. -/
def okL (k i : ℕ) (x : FLab) : Bool := !isLaunch x || (i == 5 && (k == 432 || k == 875))

/-- An LU input on face `4` only at template `0` or `433`. -/
def okU (k i : ℕ) (x : FLab) : Bool := !(i == 4 && isLU x) || (k == 0 || k == 433)

def okFace (k i : ℕ) : Option FLab → Bool
  | none => true
  | some x => okL k i x && okU k i x

/-- The face check of template `k`'s tile `t`. -/
def Q (k : ℕ) (t : PhysicalTile 3 FLab) : Bool :=
  (List.range 6).all fun i => okFace k i ((faces t).getD i none)

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem okU_spec {k : ℕ} {x : FLab} (h : okU k 4 x = true) (hx : isLU x = true) : k = 0 ∨ k =
    433 := by
  unfold okU at h
  rw [hx] at h
  simpa using h

/-! One decide per parameter-free piece (offsets `0, 142, 208 | 433, 579, 651`), each on the piece
labelled at the identity transition (`Tile.Construction.Passes.Fup.IdentityTiles`, no transition
table read), then transported to the installed piece by `stationTiles_eq` / `routeTiles_eq`. -/

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel
theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel
theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel
theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel
theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel
theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0
theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1
theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR
theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0
theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1
theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **An LU input sits on a `zm` face only at the LU tile** (templates `0`, `433`). -/
theorem lu_face (r : ℕ) (hr : r < 876) (q : Parity) (ht : tlab r 4 = some (luLab q)) : r = 0 ∨ r =
    433 := by
  have h := okFace_at r 4 hr (by decide)
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okU_spec h.2 (isLU_lu q)

/-! ## The row shift in the consumers' form -/

/-- The opposite face index (`Tile.Construction.Passes.Fup.Check.oppIdx`). -/
def oppI (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- The receivers of stock row `s` on face `i`: the rows carrying its code on the opposite face. -/
def recvG (s i : ℕ) : List ℕ := if codeG s i = 0 then [] else bucketG (oppI i) (codeG s i)

/-- `Tile.Construction.Passes.Fup.RouteShiftBase.RowShiftDir` on the encoded stock. -/
def RowShiftG (n r i : ℕ) : Prop := recvG (r + n) i = (recvG r i).map (· + n)

/-- A pass-`0` launch face hands code `c + 876` over only for the LU tile's `zm` face. -/
theorem handover (r r' i : ℕ) (hr : r < 876) (hr' : r' < 876) (hu : c0 r i ≠ 0)
    (heq : c0 r' (oppI i) = c0 r i + 876) : i = 4 ∧ (r = 0 ∨ r = 433) := by
  rcases c0_cases r' (oppI i) hr' with ⟨-, h0⟩ | ⟨x', -, -, h0, hlt⟩ | ⟨p, k, ht', h0⟩
  · omega
  · omega
  · have hf := launch_face r' (oppI i) hr' _ ht' rfl
    have hi4 : i = 4 := by
      have h5 := hf.1
      unfold oppI at h5
      split_ifs at h5 with hpar <;> omega
    refine ⟨hi4, ?_⟩
    subst hi4
    rcases c0_cases r 4 hr with ⟨-, h1⟩ | ⟨x, ht, hl, h1, hlt⟩ | ⟨q, k', -, h1⟩
    · omega
    · have he : enc0 x = enc0 (luLab p.flip) := by omega
      have hs := (enc0_spec x (tlab_occ r 4 hr x ht) hl).2
      have hx : x = luLab p.flip := by
        calc x = dec0 (enc0 x) := hs.symm
          _ = dec0 (enc0 (luLab p.flip)) := by rw [he]
          _ = luLab p.flip := dec0_lu p.flip
      rw [hx] at ht
      exact lu_face r hr p.flip ht
    · have := enc0_lu_lt q.flip
      have := enc0_lu_lt p.flip
      omega

/-- **The row condition of every pass-`0` face** (`PassDriverFupRowShift.rowShift_census` on the
encoded stock): the LU tile's `zm` face is the designed exception; the head's last `zp` face keeps
its receivers before the last pass. -/
theorem rowShiftG_census (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (i : ℕ) :
    (i = 4 ∧ (r = 0 ∨ r = 433)) ∨ RowShiftG (876 * j) r i := by
  by_cases hex : i = 4 ∧ (r = 0 ∨ r = 433)
  · exact Or.inl hex
  right
  have hj9 : j < 9 := by omega
  unfold RowShiftG recvG
  rw [Nat.add_comm r (876 * j)]
  by_cases h0 : c0 r i = 0
  · have h1 : codeG (876 * j + r) i = 0 := by
      rw [codeG_shift j hj9 r i hr (Or.inr (by omega)), if_pos h0]
    have h2 : codeG r i = 0 := by rw [codeG_base r i hr, h0]
    rw [h1, h2]
    simp
  · have hju : j < 8 ∨ c0 r i ≤ 876 := by
      by_cases hl : 877 ≤ c0 r i
      · left
        rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, ht, -⟩
        · omega
        · omega
        · have := (launch_face r i hr _ ht rfl).2
          omega
      · right
        omega
    have hexc : ∀ r', r' < 876 → c0 r' (oppI i) ≠ c0 r i + 876 :=
      fun r' hr' heq => hex (handover r r' i hr hr' h0 heq)
    have hw : codeG (876 * j + r) i = c0 r i + 876 * j := by
      rw [codeG_shift j hj9 r i hr hju, if_neg h0]
    have hv := codeG_base r i hr
    rw [hw, hv, if_neg (show c0 r i + 876 * j ≠ 0 by omega), if_neg h0]
    exact bucketG_shift j r i (oppI i) hj9 hr h0 hju hexc

end Tile.Construction.Passes.Fup.G4Faces
