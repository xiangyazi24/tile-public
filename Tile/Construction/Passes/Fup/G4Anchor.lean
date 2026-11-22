/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Faces
public import Tile.Construction.Passes.Fup.RestrictCodeCore
public import Tile.Construction.Passes.Fup.IdentityTiles
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.RestrictCodeCore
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
# G4 step 2: distinct row anchors on the encoded stock (AnchorGen restated)

`Tile.Construction.Passes.Fup.RestrictCodeCore.anchorCode` of a row is `7889 · rank + code` on its
first nonblank face in the order `ym, yp, zm, zp, xm, xp` (`anchorCode_eq`).  On the encoded stock:

* **Across passes** (arithmetic): row `876 j + r` has the zero pattern of template `r`
  (`codeG_zero_iff`), so the same anchor face, and there the code `c0 r + 876 j` (the anchor label
  is never a launch); its anchor is `key0 r + 876 j` (`anchorG_pass`).  FAN's rows have anchor `2 ·
  7889 + 7885 + p` (`anchorG_fan`).  Since an anchor code of pass `0` lies in `1 … 876`, the anchor
  determines the face, the pass and the pass-`0` key.
* **Pass `0`** (`key0_inj`): the keys of the 876 templates are distinct.  Each parity's three pieces
  (station `0`, station `1`'s bit-dependent tiles, route) are checked two at a time (`pairOK`: every
  tile's anchor code lies in its parity's range, and the keys of the two pieces together have no
  repetition; six decides, each reading two parameter-free pieces labelled at the identity
  transition, `Tile.Construction.Passes.Fup.IdentityTiles`, and transported to the installed pieces
  by `stationTiles_eq` / `routeTiles_eq`); the parities are separated by the code range (even `1 …
  433`, odd `434 … 876`).  No decide reads a parity's whole template list or `templates0`.

`generatedG_anchor_nodup` is `PassDriverFupAnchorGen.generated_anchor_nodup'` on `tileRowsG`.
Checked on the data first (Python, codec mirror, 2026-11-12).  Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Anchor

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Parity)
open Tile.Construction.Passes.Fup.TemplateTables (FLab)
open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles tileBitDep faces passLab)
open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles idRouteTiles stationTiles_eq
  routeTiles_eq)
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG
    tileRowsG_length
  tileRowsG_get? stockRowsT_fan codeG_shift codeG_last_launch)
open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)
open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)
open Tile.Construction.Passes.Fup.RestrictCodeCore (anchorCode)

/-! ## The anchor as face and code -/

/-- The anchor face of six codes: the first nonblank in `ym, yp, zm, zp, xm, xp` (indices `2, 3, 4,
5, 0, 1`). -/
def afdC (c : ℕ → ℕ) : ℕ :=
  if c 2 ≠ 0 then 2 else if c 3 ≠ 0 then 3 else if c 4 ≠ 0 then 4 else if c 5 ≠ 0 then 5
  else if c 0 ≠ 0 then 0 else 1

/-- The rank of a face in the anchor order. -/
def rk (i : ℕ) : ℕ :=
  if i = 2 then
      0 else if i = 3 then 1 else if i = 4 then 2 else if i = 5 then 3 else if i = 0 then 4 else 5

theorem rk_le (i : ℕ) : rk i ≤ 5 := by
  unfold rk
  split_ifs <;> omega

theorem anchorCode_eq (c : ℕ → ℕ) :
    anchorCode ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩ = 7889 * rk (afdC c) + c (afdC c) := by
  unfold anchorCode afdC
  simp only [bne_iff_ne, ne_eq]
  split_ifs <;> simp [rk] <;> omega

theorem afdC_congr (c c' : ℕ → ℕ) (h : ∀ i, c i = 0 ↔ c' i = 0) : afdC c = afdC c' := by
  unfold afdC
  simp only [ne_eq, h]

/-- The anchor of stock row `s`. -/
def anchorG (s : ℕ) : ℕ := anchorCode ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4,
    codeG s 5⟩

theorem tileRowsG_getElem (s : ℕ) (h : s < tileRowsG.length) :
    tileRowsG[s] = ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h1 := tileRowsG_get? s (by rw [tileRowsG_length] at h; exact h)
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

/-! ## Template keys, piece by piece -/

/-- The pass-`0` code of a template tile on face `i`. -/
def codeT (t : PhysicalTile 3 FLab) (i : ℕ) : ℕ :=
    portCode (((faces t).getD i none).map (passLab 0))

/-- The anchor key of a template tile. -/
def keyT (t : PhysicalTile 3 FLab) : ℕ := 7889 * rk (afdC (codeT t)) + codeT t (afdC (codeT t))

def loA : Parity → ℕ
  | .even => 1
  | .odd => 434

def hiA : Parity → ℕ
  | .even => 433
  | .odd => 876

/-- The anchor code of a tile of parity `p` lies in `p`'s code range (nonblank, not a launch). -/
def anchorOK (p : Parity) (t : PhysicalTile 3 FLab) : Bool :=
  decide (loA p ≤ codeT t (afdC (codeT t)) ∧ codeT t (afdC (codeT t)) ≤ hiA p)

/-- Two pieces of parity `p`: anchor codes in range, keys without repetition. -/
def pairOK (p : Parity) (A B : List (PhysicalTile 3 FLab)) : Bool :=
  (A ++ B).all (anchorOK p) && decide (((A ++ B).map keyT).Nodup)

theorem pairOK_spec {p : Parity} {A B : List (PhysicalTile 3 FLab)} (h : pairOK p A B = true) :
    (∀ t ∈ A ++ B, anchorOK p t = true) ∧ ((A ++ B).map keyT).Nodup := by
  unfold pairOK at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem idAn_e01 : pairOK .even (idStationTiles .even false)
    ((idStationTiles .even true).filter tileBitDep) = true := by
  decide +kernel
theorem idAn_e0R : pairOK .even (idStationTiles .even false) (idRouteTiles .even) = true := by
  decide +kernel
theorem idAn_e1R : pairOK .even ((idStationTiles .even true).filter tileBitDep)
    (idRouteTiles .even) = true := by
  decide +kernel
theorem idAn_o01 : pairOK .odd (idStationTiles .odd false)
    ((idStationTiles .odd true).filter tileBitDep) = true := by
  decide +kernel
theorem idAn_o0R : pairOK .odd (idStationTiles .odd false) (idRouteTiles .odd) = true := by
  decide +kernel
theorem idAn_o1R : pairOK .odd ((idStationTiles .odd true).filter tileBitDep)
    (idRouteTiles .odd) = true := by
  decide +kernel

theorem an_e01 : pairOK .even (stationTiles .even false)
    ((stationTiles .even true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_e01
theorem an_e0R : pairOK .even (stationTiles .even false) (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e0R
theorem an_e1R : pairOK .even ((stationTiles .even true).filter tileBitDep)
    (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e1R
theorem an_o01 : pairOK .odd (stationTiles .odd false)
    ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_o01
theorem an_o0R : pairOK .odd (stationTiles .odd false) (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o0R
theorem an_o1R : pairOK .odd ((stationTiles .odd true).filter tileBitDep)
    (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o1R

theorem pieces_anchorOK {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) : ∀ t ∈ (S0 ++ S1) ++ R, anchorOK p t = true := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (pairOK_spec h01).1 t h
  · exact (pairOK_spec h0R).1 t (List.mem_append_right _ h)

theorem pieces_nodup {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) (h1R : pairOK p S1 R = true) :
        (((S0 ++ S1) ++ R).map keyT).Nodup := by
  have n01 := (pairOK_spec h01).2
  have n0R := (pairOK_spec h0R).2
  have n1R := (pairOK_spec h1R).2
  rw [List.map_append] at n0R n1R ⊢
  refine List.nodup_append.mpr ⟨n01, (List.nodup_append.mp n0R).2.1, ?_⟩
  intro a ha b hb
  rw [List.map_append, List.mem_append] at ha
  rcases ha with ha | ha
  · exact (List.nodup_append.mp n0R).2.2 a ha b hb
  · exact (List.nodup_append.mp n1R).2.2 a ha b hb

theorem even_anchorOK : ∀ t ∈ tilesP .even, anchorOK .even t = true := pieces_anchorOK an_e01 an_e0R
theorem odd_anchorOK : ∀ t ∈ tilesP .odd, anchorOK .odd t = true := pieces_anchorOK an_o01 an_o0R

theorem allT_nodup : (allT.map keyT).Nodup := by
  have he : ((tilesP .even).map keyT).Nodup := pieces_nodup an_e01 an_e0R an_e1R
  have ho : ((tilesP .odd).map keyT).Nodup := pieces_nodup an_o01 an_o0R an_o1R
  unfold allT
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨he, ho, ?_⟩
  intro a ha b hb hab
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hb
  have h1 := even_anchorOK t ht
  have h2 := odd_anchorOK t' ht'
  unfold anchorOK at h1 h2
  rw [decide_eq_true_eq] at h1 h2
  simp only [loA, hiA] at h1 h2
  have r1 := rk_le (afdC (codeT t))
  have r2 := rk_le (afdC (codeT t'))
  unfold keyT at hab
  omega

/-! ## Pass-`0` keys -/

/-- The anchor key of template `r`. -/
def key0 (r : ℕ) : ℕ := 7889 * rk (afdC (c0 r)) + c0 r (afdC (c0 r))

theorem c0_fun (r : ℕ) (hl : r < allT.length) : c0 r = codeT allT[r] := by
  funext i
  unfold c0 codeT
  rw [tlab_eq r i hl]

theorem key0_eq (r : ℕ) (hl : r < allT.length) : key0 r = keyT allT[r] := by
  unfold key0 keyT
  rw [c0_fun r hl]

theorem anchor_range (r : ℕ) (hr : r < 876) : 1 ≤ c0 r (afdC (c0 r)) ∧ c0 r (afdC (c0 r)) ≤
    876 := by
  have hl : r < allT.length := by rw [allT_length]; exact hr
  rw [c0_fun r hl]
  have hmem : allT[r] ∈ tilesP .even ++ tilesP .odd := List.getElem_mem hl
  rcases List.mem_append.mp hmem with h | h
  · have h1 := even_anchorOK _ h
    unfold anchorOK at h1
    rw [decide_eq_true_eq] at h1
    simp only [loA, hiA] at h1
    omega
  · have h1 := odd_anchorOK _ h
    unfold anchorOK at h1
    rw [decide_eq_true_eq] at h1
    simp only [loA, hiA] at h1
    omega

/-- **The 876 pass-`0` keys are distinct.** -/
theorem key0_inj (r r' : ℕ) (hr : r < 876) (hr' : r' < 876) (h : key0 r = key0 r') : r = r' := by
  have hl : r < allT.length := by rw [allT_length]; exact hr
  have hl' : r' < allT.length := by rw [allT_length]; exact hr'
  rw [key0_eq r hl, key0_eq r' hl'] at h
  have hinj := List.nodup_iff_injective_get.mp allT_nodup
  have hfin := @hinj ⟨r, by rw [List.length_map]; exact hl⟩ ⟨r', by rw [List.length_map]; exact hl'⟩
    (by simp only [List.get_eq_getElem, List.getElem_map]; exact h)
  exact congrArg Fin.val hfin

/-! ## Anchors of the stock rows -/

/-- A pass row has the zero pattern of its template. -/
theorem codeG_zero_iff (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    codeG (876 * j + r) i = 0 ↔ c0 r i = 0 := by
  by_cases hc : j < 8 ∨ c0 r i ≤ 876
  · rw [codeG_shift j hj r i hr hc]
    split_ifs with h0 <;> constructor <;> intro _ <;> omega
  · have h8 : j = 8 := by omega
    subst h8
    have := codeG_last_launch r i hr (by omega)
    constructor <;> intro _ <;> omega

theorem anchorG_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    anchorG (876 * j + r) = key0 r + 876 * j := by
  have hz : ∀ i, codeG (876 * j + r) i = 0 ↔ c0 r i = 0 := fun i => codeG_zero_iff j hj r i hr
  have ha := anchor_range r hr
  unfold anchorG
  rw [anchorCode_eq (codeG (876 * j + r)), afdC_congr _ _ hz,
    codeG_shift j hj r _ hr (Or.inr ha.2), if_neg (show c0 r (afdC (c0 r)) ≠ 0 by omega)]
  unfold key0
  omega

theorem anchorG_fan (k : ℕ) (hk : k < 2) : anchorG (7884 + k) = 2 * 7889 + 7885 + k := by
  unfold anchorG codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- **The anchors of the encoded stock rows are pairwise distinct.** -/
theorem anchorG_inj (s t : ℕ) (hs : s < 7886) (ht : t < 7886) (h : anchorG s = anchorG t) : s =
    t := by
  have pass : ∀ u, u < 7884 → anchorG u = key0 (u % 876) + 876 * (u / 876) ∧
      7889 * rk (afdC (c0 (u % 876))) + 1 ≤ key0 (u % 876) ∧
      key0 (u % 876) ≤ 7889 * rk (afdC (c0 (u % 876))) + 876 ∧ rk (afdC (c0 (u % 876))) ≤ 5 := by
    intro u hu
    have hr : u % 876 < 876 := Nat.mod_lt _ (by decide)
    have ha := anchor_range (u % 876) hr
    have hdm : 876 * (u / 876) + u % 876 = u := Nat.div_add_mod u 876
    refine ⟨?_, ?_, ?_, rk_le _⟩
    · have h1 := anchorG_pass (u / 876) (by omega) (u % 876) hr
      rwa [hdm] at h1
    · unfold key0
      omega
    · unfold key0
      omega
  by_cases hs' : s < 7884 <;> by_cases ht' : t < 7884
  · obtain ⟨h1, h2, h3, h4⟩ := pass s hs'
    obtain ⟨h5, h6, h7, h8⟩ := pass t ht'
    have ha : s / 876 ≤ 8 := by omega
    have hb : t / 876 ≤ 8 := by omega
    -- equal anchors have equal ranks: the windows `[7889 R + 1, 7889 R + 7884]` of different ranks
    -- are apart
    have hR : rk (afdC (c0 (s % 876))) = rk (afdC (c0 (t % 876))) := by
      rcases Nat.lt_trichotomy (rk (afdC (c0 (s % 876)))) (rk (afdC (c0 (t % 876)))) with
          hlt | heq | hgt
      · exfalso
        have h9 : 7889 * rk (afdC (c0 (s % 876))) + 7889 ≤ 7889 * rk (afdC (c0 (t % 876))) := by
            omega
        omega
      · exact heq
      · exfalso
        have h9 : 7889 * rk (afdC (c0 (t % 876))) + 7889 ≤ 7889 * rk (afdC (c0 (s % 876))) := by
            omega
        omega
    rw [hR] at h2 h3
    have hq : s / 876 = t / 876 := by omega
    have hk : key0 (s % 876) = key0 (t % 876) ∧ s / 876 = t / 876 := ⟨by omega, hq⟩
    have hr := key0_inj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hk.1
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := pass s hs'
    have h5 := anchorG_fan (t - 7884) (by omega)
    rw [show 7884 + (t - 7884) = t by omega] at h5
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := pass t ht'
    have h5 := anchorG_fan (s - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h5
    omega
  · have h5 := anchorG_fan (s - 7884) (by omega)
    have h6 := anchorG_fan (t - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h5
    rw [show 7884 + (t - 7884) = t by omega] at h6
    omega

/-- **`PassDriverFupAnchorGen.generated_anchor_nodup'` on the encoded stock.** -/
theorem generatedG_anchor_nodup : (tileRowsG.map anchorCode).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b h
  simp only [List.get_eq_getElem, List.getElem_map] at h
  have ha : a.val < tileRowsG.length := by simpa using a.isLt
  have hb : b.val < tileRowsG.length := by simpa using b.isLt
  rw [tileRowsG_getElem a.val ha, tileRowsG_getElem b.val hb] at h
  rw [tileRowsG_length] at ha hb
  exact Fin.ext (anchorG_inj a.val b.val ha hb h)

end Tile.Construction.Passes.Fup.G4Anchor
